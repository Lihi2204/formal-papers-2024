# Formalization of *The Negative Energy $N$-Body Problem Has Finite Diameter* (`arXiv:2406.05563v1`)

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source (`DiameterL.tex`, `arXiv:2406.05563v1`) during formalization, together with their formal counterexamples and repairs in `Papers/arxiv_2406_05563/Errata.lean` and `Papers/arxiv_2406_05563/SubspaceEscape.lean`.

### 1. Explicit Lower Bound in Theorem 2.1 (Section 2)

- **Compiled statement**: Theorem 2.1 states that if $\Delta$ is the union of a finite collection of proper linear subspaces of a Euclidean vector space, then the global escape rate from $\Delta$ is positive and at least $1 / \mathrm{dist}(0, \partial N_1(\Delta))$, realized by line segments.
- **Mathematical issue**: While the positivity of the global escape rate (realized by unit-speed line segments) is true and proved in `SubspaceEscape.lean`, the explicit lower bound $1 / \mathrm{dist}(0, \partial N_1(\Delta))$ fails in dimension $\ge 3$ when $\Delta$ is a union of subspaces of codimension $\ge 2$. Taking $\Delta \subset \mathbb{R}^3$ to be the union of the $x$-axis and $y$-axis (`twoLines3D`), every standing hypothesis of Section 2 holds: both lines are proper linear subspaces (`axisLineX_ne_top`, `axisLineY_ne_top`) and neither is contained in the other (`not_axisLineX_le_axisLineY`, `not_axisLineY_le_axisLineX`). Because $(0, 0, 1) \in \partial N_1(\Delta)$ and every point in $\partial N_1(\Delta)$ has Euclidean norm at least $1$, one has $\mathrm{dist}(0, \partial N_1(\Delta)) = 1$ (`infDist_zero_frontier_distNeighborhood_twoLines3D_one`), so $1 / \mathrm{dist}(0, \partial N_1(\Delta)) = 1$. However, starting at $p_0 = (9/10, 9/10, 0) \in N_1(\Delta)$, any $1$-Lipschitz curve (and in particular any unit-speed line segment) takes Euclidean time at least $1/8$ to reach $\partial N_1(\Delta)$ while increasing $\mathrm{dist}(\cdot, \Delta)$ from $9/10$ to $1$, yielding an escape rate of at most $(1 - 9/10) / (1/8) = 4/5 < 1$.
- **Formal verification**:
  - Counterexample (`Papers/arxiv_2406_05563/Errata.lean`): `twoLines3D`, `counterexampleBasepoint`, `curveEscaper_twoLines3D_rate_le`, `unitSpeedEscaperFrom_twoLines3D_rate_le`, `hasGlobalEscapeRateAtLeast_twoLines3D_le`, and `not_hasGlobalEscapeRateAtLeast_twoLines3D_inv_infDist`.
  - Adjusted formulation (`Papers/arxiv_2406_05563/SubspaceEscape.lean`): `exists_subspaceArrangement_escape` proves that every finite arrangement of proper linear subspaces has a strictly positive global escape rate $c > 0$ realized by unit-speed line segments, which suffices for all downstream applications in Section 3 and Theorems 0.1–0.2.

### 2. Substitution Factor and Integral Bound in Section 3 (Proof of Theorem 0.2)

- **Compiled statement**: Along a unit-speed escaper $q(t)$ satisfying $U(q(t)) \le 1/(kt)$, Section 3 writes
  $$\ell(q) \le \int_0^{1/k} \sqrt{\frac{1}{kt} - 1}\,dt = k \int_0^1 \sqrt{\frac{1}{u} - 1}\,du$$
  and states that *"This last integral is finite and less that $1/2 = \int_0^1 \sqrt{\frac{1}{u}}\,du$ so that the JM arclength to escape is less than $\frac{k}{2}$"*, concluding $\mathrm{dist}(q, \partial M) \le c/2$.
- **Mathematical issue**:
  1. Under the substitution $u = kt$ ($dt = k^{-1}\,du$), the prefactor on the transformed integral is $1/k$, not $k$:
     $$\int_0^{1/k} \sqrt{\frac{1}{kt} - 1}\,dt = \frac{1}{k} \int_0^1 \sqrt{\frac{1}{u} - 1}\,du.$$
  2. The comparison integral is $\int_0^1 \sqrt{1/u}\,du = \int_0^1 u^{-1/2}\,du = [2 u^{1/2}]_0^1 = 2$, not $1/2$. Moreover, $\int_0^1 \sqrt{1/u - 1}\,du = \pi/2 \approx 1.5708 > 1/2$ (while $\pi/2 < 2$). Consequently, the uniform Jacobi–Maupertuis arclength bound to the Hill boundary at $E = -1$ is $\frac{1}{k} \int_0^1 \sqrt{1/u - 1}\,du = \frac{\pi}{2k} \le \frac{2}{k}$ (and $\frac{2}{k |E|^{1/2}}$ for general $E < 0$).
- **Formal verification**:
  - Integral verification (`Papers/arxiv_2406_05563/Errata.lean`): `integral_rpow_neg_half_zero_one` ($\int_0^1 u^{-1/2}\,du = 2$) and `one_half_lt_integral_sqrt_inv_sub_one` ($1/2 < \int_0^1 \sqrt{1/u - 1}\,du$).
  - Corrected Section 3 bound (`Papers/arxiv_2406_05563/MainTheorem.lean`): `exists_unitEnergy_jmPath_to_hillBoundary` establishes the uniform bound $\ell_{J,-1}(\gamma) \le 2\sqrt{2}/k$, and `exists_jmPath_to_hillBoundary_of_neg` / `dist_hillBoundaryPoint_le_of_neg` derive the resulting finite boundary radius for all $E < 0$.

## Source & Attribution

- **Title**: *The negative energy N-body problem has finite diameter*
- **Author(s)**: Richard Montgomery
- **Copyright**: Copyright © 2024 Richard Montgomery (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05563 (`arXiv:2406.05563v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Richard Montgomery's paper *The negative energy N-body problem has finite diameter* (`arXiv:2406.05563v1`, `DiameterL.tex`). All declarations live inside `namespace Papers.arxiv_2406_05563` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

The main result (**Theorem 0.1**) proves that for $N \ge 2$ positive point masses in a finite-dimensional Euclidean vector space $E$ with $\dim E \ge 2$ and Newtonian coupling $G > 0$, the metric completion $(M_E, d_E)$ of the Hill region $\{q \in \mathcal{E} : U(q) + E \ge 0\}$ equipped with the Jacobi–Maupertuis pseudometric (whose collapsed boundary $\{U + E = 0\}$ forms a single metric point $\partial M_E$) has finite diameter for every negative energy $E < 0$, and consequently admits no metric rays (**Corollary 0.1**).

## Module Map

- [`Papers/arxiv_2406_05563.lean`](Papers/arxiv_2406_05563/): root umbrella exporting all seven modules.
- [`NBodyCollision.lean`](Papers/arxiv_2406_05563/NBodyCollision.lean): mass-weighted inner product space, Newtonian potential $U$, kinetic/total energy, binary collision subspaces $\Delta_{ab}$, orthogonal projections $\Pi_{ab}$, and bilipschitz bounds relating $1/U(q)$ and $\mathrm{dist}_M(q, \Delta)$ (Section 1 & Section 5 / Appendix A).
- [`JacobiMaupertuis.lean`](Papers/arxiv_2406_05563/JacobiMaupertuis.lean): Jacobi–Maupertuis conformal factor $\sqrt{2(U+E)}$, Newton-to-JM geodesic reparametrization (Theorem 1.1), ODE scaling symmetry, Hill region $R_E$ and boundary $\partial R_E$, piecewise-$C^1$ path length, separation quotient, and completion $(M_E, d_E)$ with collapsed boundary point $\partial M_E$ (Introduction & Section 1).
- [`PolyhedralEscape.lean`](Papers/arxiv_2406_05563/PolyhedralEscape.lean): uniform distance neighborhoods $N_t(S)$, unit-speed escapers, global and cone escape rates, and sharp escape rate characterization for polyhedral cones (Sections 2 & 4.4–4.5, Theorem 4.1).
- [`SubspaceEscape.lean`](Papers/arxiv_2406_05563/SubspaceEscape.lean): positive global escape rates for hyperplane arrangements (Proposition 4.1) and general finite linear subspace arrangements (Theorem 2.1 repaired), specialized to the $N$-body collision locus (Sections 2 & 4).
- [`ExamplesAndCone.lean`](Papers/arxiv_2406_05563/ExamplesAndCone.lean): Section 4.1 worked examples (single subspace, planar coordinate axes, acute planar sector, coordinate hyperplanes) and Section 6 (Appendix B) rectangular cone equidistant hypersurface non-scaling and aspect-ratio asymptotics.
- [`Errata.lean`](Papers/arxiv_2406_05563/Errata.lean): formal counterexample to the explicit lower bound $1/\mathrm{dist}(0, \partial N_1(\Delta))$ in Theorem 2.1 and verification of the Section 3 integral constants (see `## Formalization Notes`).
- [`MainTheorem.lean`](Papers/arxiv_2406_05563/MainTheorem.lean): uniform Jacobi–Maupertuis length bound to $\partial R_{-1}$ (Section 3), energy scaling, Theorem 0.2 (finite boundary radius), Theorem 0.1 (finite diameter of $(M_E, d_E)$ for $E < 0$), Corollary 0.1 (no metric rays), and Conjecture 1.

## Paper-to-Lean Correspondence

| Paper Location | Paper Statement / Object | Lean Declaration | Module | Match | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |
| Intro. & Sec. 1 | Hill region $R_E = \{U + E \ge 0\}$, boundary $\partial R_E = \{U + E = 0\}$, JM pseudometric $d_E$, completion $(M_E, d_E)$ & collapsed boundary $\partial M_E$ | `hillRegion`, `hillBoundary`, `jmPseudoDist`, `JMQuotient`, `JMSpace`, `hillBoundaryPoint` | `JacobiMaupertuis.lean` | Exact | Constructed via piecewise-$C^1$ JM paths, `SeparationQuotient`, and `UniformSpace.Completion` |
| Intro., Theorem 0.1 | For $E < 0$, $(M_E, d_E)$ has finite diameter | `exists_dist_bound_jmSpace_of_neg`, `isBounded_jmSpace_of_neg`, `exists_diam_le_jmSpace_of_neg` | `MainTheorem.lean` | Exact | Proved via triangle inequality through `hillBoundaryPoint` |
| Intro., Theorem 0.2 | For $E < 0$, $\sup_{x \in M_E} d_E(\partial M_E, x) < \infty$ | `dist_hillBoundaryPoint_le_of_neg`, `bddAbove_range_dist_hillBoundaryPoint_of_neg` | `MainTheorem.lean` | Exact | Explicit bound $2\sqrt{2}/(k\sqrt{|E|})$ extended to completion by density |
| Sec. 0.1, Corollary 0.1 | Metric rays $\gamma : [0, \infty) \to M_E$ and nonexistence of metric rays for $E < 0$ | `Metric.IsMetricRay`, `not_exists_isMetricRay_of_isBounded`, `not_exists_isMetricRay_jmSpace_of_neg` | `MainTheorem.lean` | Exact | Reuses `Metric.IsMetricRay` from `PaperLib.Geometry.Metric.ThinSpace.Projection` |
| Sec. 0.2, Conjecture 1 | Maximum distance from $\partial M_E$ is attained at total collision $q = 0$ | `MaximumBoundaryDistanceAtTotalCollisionConjecture` | `MainTheorem.lean` | Exact | Open conjecture formalized as a `Prop` definition |
| Sec. 1 & Sec. 1.1, Theorem 1.1 | Mass inner product, potential $U$, kinetic/total energy, and Newton–JM geodesic correspondence | `massInnerProductSpace`, `gravPotential`, `kineticEnergy`, `totalEnergy`, `newton_to_jm_geodesic`, `jm_geodesic_to_newton` | `NBodyCollision.lean`, `JacobiMaupertuis.lean` | Exact | Reparametrization between Newtonian trajectories and JM geodesics |
| Sec. 1.2 | Scaling symmetry $q_\lambda(t) = \lambda q(\lambda^{-3/2} t)$ and JM length scaling | `nbody_ode_scaling`, `nbodyJMIntegrand_smul`, `JMPath.scale`, `jmPathLength_scale` | `JacobiMaupertuis.lean`, `MainTheorem.lean` | Exact | Reduces general $E < 0$ to $E = -1$ |
| Sec. 1.3–1.4 (Lemma 1.1, Eq. (5)) & Sec. 5 (Appendix A, Eq. (6)) | Binary collision subspaces $\Delta_{ab}$, projection $\Pi_{ab}$, $\mathrm{dist}_M(q, \Delta_{ab})$, and $c_1 \mathrm{dist}_M(q, \Delta) \le 1/U(q) \le c_2 \mathrm{dist}_M(q, \Delta)$ | `collisionSubspace`, `pairProj`, `massInfDist_collisionSubspace`, `massInfDist_collisionLocus_le_sumPairWeight`, `inv_sumPairWeight_mul_le_inv_gravPotential`, `inv_gravPotential_le_inv_minPairWeight_mul` | `NBodyCollision.lean` | Exact | Sharp constants $\Lambda^{-1}$ and $\lambda_*^{-1}$ |
| Sec. 2, Defs. 2.1–2.3 | Uniform neighborhoods $N_t(S)$, $t$-escapers, and global escape rate | `distNeighborhood`, `IsUnitSpeedEscaperFrom`, `IsCurveEscaper`, `HasGlobalEscapeRateAtLeast` | `PolyhedralEscape.lean` | Exact | Formalized on arbitrary metric/Euclidean spaces |
| Sec. 2, Theorem 2.1 | Finite arrangement of proper linear subspaces has positive global escape rate realized by line segments | `exists_subspaceArrangement_escape`, `exists_collisionLocus_massEscape` | `SubspaceEscape.lean` | Repaired | Explicit lower bound $1/\mathrm{dist}(0, \partial N_1(\Delta))$ refuted in `Errata.lean`; positive escape rate proved in full generality |
| Sec. 3 | Proof of Theorem 0.2 from Theorem 2.1 via linear escaper JM arclength bound | `exists_unitEnergy_jmPath_to_hillBoundary`, `exists_jmPath_to_hillBoundary_of_neg` | `MainTheorem.lean` | Repaired | Corrects substitution factor $1/k$ and integral comparison constant (see `## Formalization Notes`) |
| Sec. 4.1, Examples 1–4 | Escape rates for a single subspace ($1$), planar axes ($1/\sqrt{2}$), acute planar sector ($\sin(\theta/2)$), and coordinate hyperplanes ($1/\sqrt{n}$) | `exists_unit_ray_escape_submodule`, `submodule_escape_rate_le_one`, `axesLocus2`, `acuteSector`, `coordHyperplanes` | `ExamplesAndCone.lean` | Exact | Upper and lower bounds verified for all four examples |
| Sec. 4.3–4.5, Proposition 4.1 & Theorem 4.1 | Polyhedral cone optimal escape rate (Theorem 4.1) and hyperplane arrangement escape (Proposition 4.1) | `isGreatest_coneEscapeRate_polyhedralCone`, `exists_hyperplaneArrangement_escape` | `PolyhedralEscape.lean`, `SubspaceEscape.lean` | Exact | Exact escape rate $\mathrm{dist}(0, \partial N_1(C))^{-1}$ for polyhedral cones |
| Sec. 4.3–4.5 | Reduction of subspace arrangements to hyperplane arrangements and polyhedral cones (proof of Theorem 2.1) | `exists_subspaceArrangement_hyperplane_bound`, `exists_subspaceArrangement_escape` | `SubspaceEscape.lean` | Exact | Separates subspaces by hyperplanes and reduces to polyhedral cones |
| Sec. 6 (Appendix B) | Rectangular cone $C \subset \mathbb{R}^3$: $\partial N_1(C)$ is not a cone or translate of $C$, and aspect-ratio limit | `rectCone`, `rectConeEquidistant`, `not_smul_closed_rectConeEquidistant`, `rectConeEquidistant_not_translate_cone`, `tendsto_rectConeEquidistantAspectRatio` | `ExamplesAndCone.lean` | Exact | Full non-homogeneity and asymptotic aspect-ratio proof |
