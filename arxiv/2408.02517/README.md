# Cobordism of Domes Over Curves (`arXiv:2408.02517`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Robert Miranda, *Cobordism of Domes Over Curves* (`arXiv:2408.02517`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Cobordism of domes over curves*
- **Author(s)**: Robert Miranda
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.02517 (`arXiv:2408.02517v2`); DOI: https://doi.org/10.1090/proc/17333; Proceedings of the American Mathematical Society
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, and theorems in `dome-cobordism.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In Lemma 4.2, the rank inequality $\frac{3}{2}m < 2m$ ($m = 2n - 6$) requires $n \ge 4$ (formalized in `lemma_two_one_unitPolygon_measure_zero` and `lemma_two_one_measure_zero`, with $n = 3$ counterexample `lemma_two_one_counterexample_three` documented in [Formalization Notes](#formalization-notes)); all downstream applications (Theorem 4.3 and Theorem 1.2) use $n = 4$ and hold unconditionally. For Theorem 1.3, non-empty boundary cycles require $n \ge 1$ (`IntegralCurve 1` is empty via `isEmpty_integralCurve_one`, formalized for `1 ≤ n` in `integralCurve_isOrientablyCobordantToRhombi_of_one_le`), `n = 2` gives $k = 0 = 2^2 + 2\cdot 2 - 12$ in truncated `ℕ` arithmetic (`integralCurve_isOrientablyCobordantToRhombi`), and all `n ≥ 3` achieve exact rhombus count $k = n^2 + 2n - 12$ (`integralCurve_isOrientablyCobordantToRhombi_exact`).

## Module Map

- [`Papers/arxiv_2408_02517.lean`](Papers/arxiv_2408_02517/): Top-level umbrella importing all modules of `Papers.arxiv_2408_02517`.
- [`Defs.lean`](Papers/arxiv_2408_02517/Defs.lean): Euclidean 3-space $\mathbb{E}^3$, $\mathrm{SO}(3)$ action, integral curves $\mathcal{M}_n$, unit rhombi $\mathcal{M}_4$, sample polygons, polygon schemes $\mathbb{E}^P/\mathcal{E}$ and moduli spaces $\mathbb{E}^P/\mathrm{Isom}^+\mathbb{E}$, oriented genus-$m$ graph surfaces, sample polyhedra, polyhedron schemes $\mathbb{E}^S/\mathcal{E}$ and moduli spaces $\mathbb{E}^S/\mathrm{Isom}^+\mathbb{E}$, orientable dome cobordisms, orientable rhombus equivalence, and `OrientableGlazyrinPakConjecture`.
- [`SurfaceGluing.lean`](Papers/arxiv_2408_02517/SurfaceGluing.lean): Degenerate flat unit-rhombus dome, rhombus-count padding, cylindrical reflexivity, and boundary-collar gluing of oriented graph surfaces.
- [`CobordismGluing.lean`](Papers/arxiv_2408_02517/CobordismGluing.lean): Equilateral collar gluing of orientable domes (`HasOrientableDome.glue`) and transitivity of orientable rhombus equivalence (`IsOrientablyRhombusEquiv.trans`).
- [`PlanarReduction.lean`](Papers/arxiv_2408_02517/PlanarReduction.lean): Single rhombus flips and height-descent planar reduction using at most $\binom{n}{2}$ rhombi (`exists_planar_isOrientablyRhombusEquiv`, Lemma 2.1).
- [`PlanarPacking.lean`](Papers/arxiv_2408_02517/PlanarPacking.lean): Adjacent-transposition decomposition of permutations (`exists_adjSwapProd_eq`) and the two-dimensional Steinitz rearrangement theorem (`steinitz_rearrangement_twoD`) with strict bound $2$.
- [`PentagonCobordism.lean`](Papers/arxiv_2408_02517/PentagonCobordism.lean): Planar $2$-packing reduction (`exists_isPacking_two_of_isPlanar`, Lemma 2.2), small-length base cases ($n = 2, 3, 4$), and the pentagon cobordism into at most $3$ unit rhombi (`pentagon_isOrientablyCobordantToRhombi`).
- [`FiniteCobordism.lean`](Papers/arxiv_2408_02517/FiniteCobordism.lean): Inductive pentagon splitting, emptiness of `IntegralCurve 1` (`isEmpty_integralCurve_one`), and the finite rhombus cobordism theorem with explicit bound $k = n^2 + 2n - 12$ (`integralCurve_isOrientablyCobordantToRhombi`, `integralCurve_isOrientablyCobordantToRhombi_of_one_le`, `integralCurve_isOrientablyCobordantToRhombi_exact`, Theorem 1.3).
- [`PolygonScheme.lean`](Papers/arxiv_2408_02517/PolygonScheme.lean): Polygon scheme tangent spaces, singular-point tangent dimensions (`finrank_multiPolygonTangentSpace_singular`, Lemma 3.1), differentiable $\mathrm{SO}(3)^n$-orbit curves and Lie-algebra tangent spaces (`mem_multiSO3OrbitTangentSpace_iff_exists_orbitCurve`, `multiSO3OrbitTangentSpace_eq`, Lemma 3.3), and the symplectic form $\omega_{\mathbf{p}}$ kernel characterization (`ker_multiPolygonSymplecticForm_eq_so3Orbit`, Lemma 3.4).
- [`PolyhedronIsotropy.lean`](Papers/arxiv_2408_02517/PolyhedronIsotropy.lean): Polyhedron tangent spaces, infinitesimal rigidity of nondegenerate triangles, descended moduli symplectic form (`multiPolygonModuliSymplecticForm`), isotropy of the boundary map (`polyhedronBoundaryDeriv_isotropic`, `multiPolygonModuliSymplecticForm_boundaryDeriv_eq_zero`, `finrank_quotient_polyhedronBoundaryDeriv_le`, Theorem 4.1), and the unit triangular prism witness (`unitPrismPolyhedron`).
- [`TriangleCollapse.lean`](Papers/arxiv_2408_02517/TriangleCollapse.lean): Combinatorial triangle collapse of oriented genus-$m$ graph surfaces (`orientedGraphSurfaceCollapse`) and sample polyhedra (`samplePolyhedronCollapse`), edge inclusion (`collapseEdgeIncl`), and scheme/tangent restriction (`collapse_restrict_polyhedronScheme`, `collapse_restrict_polyhedronTangentSpace`, Lemma 3.2).
- [`RhombusChart.lean`](Papers/arxiv_2408_02517/RhombusChart.lean): Smooth two-parameter chart $(\theta, \varphi) \mapsto p(\theta, \varphi)$ bijectively parametrizing the generic smooth locus of unit rhombi on $(0, \pi) \times (-\pi, \pi]$ (`rhombusModuliChart_bijOn`, `rhombusPairModuliChart_bijOn`), the two-chart smooth atlas covering all smooth unit rhombi (`smooth_rhombus_mem_two_chart_atlas`), and $\mathrm{SO}(3)$-invariant polynomial coordinates with non-vanishing Jacobian on the open dense locus `rhombusPairInvRegularDomain` giving null-set pullback on $((0, \pi) \times (-\pi, \pi])^2$.
- [`MeasureZero.lean`](Papers/arxiv_2408_02517/MeasureZero.lean): Analytic CAD stratification, Sard's theorem on the smooth stratum, measure-zero boundary projection for $n \ge 4$ (`lemma_two_one_measure_zero`, `lemma_two_one_unitPolygon_measure_zero`, `lemma_two_one_rhombus_measure_zero`, Lemma 4.2), and the $n = 3$ regular-tetrahedron counterexample (`surjective_proj_polyhedronModuliBoundaryMap_three`, `lemma_two_one_counterexample_three`).
- [`BridgeGluing.lean`](Papers/arxiv_2408_02517/BridgeGluing.lean): Explicit two-triangle bridge graph surface gluing a pair of unit rhombi to a regular planar pentagon (`glueTwoRhombiPentagon`, `hasOrientableDome_bridge`, `glue_cobordism_with_bridge`).
- [`TwoRhombusObstruction.lean`](Papers/arxiv_2408_02517/TwoRhombusObstruction.lean): Countability of combinatorial genus-3 graph surfaces, full-domain measure-zero obstruction for pairs of unit rhombi on $((0, \pi) \times (-\pi, \pi])^2$ and across all four $2 \times 2$ smooth-atlas charts (`two_rhombi_moduli_cobordant_to_one_measure_zero`, `two_rhombi_cobordant_to_one_measure_zero`, `two_rhombi_moduli_cobordant_to_one_measure_zero_atlas`, Theorem 4.3), acutely folded regular-tetrahedron non-vacuity witness (`exists_mem_rhombusPairChartDomain_acute_cobordantToOne`), and construction of a length-5 integral curve refuting the orientable Glazyrin–Pak conjecture (`exists_integralCurve_five_not_orientablyCobordant_rhombus`, `not_orientableGlazyrinPakConjecture`, Theorem 1.2).

## Main Results

| Paper Statement | Lean Declaration | Module |
| :--- | :--- | :--- |
| Conjecture 1.1 (Glazyrin–Pak Conjecture 5.14) | `OrientableGlazyrinPakConjecture`, `not_orientableGlazyrinPakConjecture` | `Defs.lean`, `TwoRhombusObstruction.lean` |
| Theorem 1.2 | `exists_integralCurve_five_not_orientablyCobordant_rhombus` | `TwoRhombusObstruction.lean` |
| Theorem 1.3 | `isEmpty_integralCurve_one`, `integralCurve_isOrientablyCobordantToRhombi`, `integralCurve_isOrientablyCobordantToRhombi_of_one_le`, `integralCurve_isOrientablyCobordantToRhombi_exact` | `FiniteCobordism.lean` |
| Lemma 2.1 | `exists_planar_isOrientablyRhombusEquiv` | `PlanarReduction.lean` |
| Lemma 2.2 | `exists_isPacking_two_of_isPlanar` | `PentagonCobordism.lean` |
| Lemma 3.1 | `finrank_multiPolygonTangentSpace_singular` | `PolygonScheme.lean` |
| Lemma 3.2 | `collapse_restrict_polyhedronScheme`, `collapse_restrict_polyhedronTangentSpace` | `TriangleCollapse.lean` |
| Lemma 3.3 | `mem_multiSO3OrbitTangentSpace_iff_exists_orbitCurve`, `multiSO3OrbitTangentSpace_eq` | `PolygonScheme.lean` |
| Lemma 3.4 | `ker_multiPolygonSymplecticForm_eq_so3Orbit` | `PolygonScheme.lean` |
| Theorem 4.1 | `polyhedronBoundaryDeriv_isotropic`, `multiPolygonModuliSymplecticForm_boundaryDeriv_eq_zero`, `finrank_quotient_polyhedronBoundaryDeriv_le` | `PolyhedronIsotropy.lean` |
| Lemma 4.2 | `lemma_two_one_measure_zero`, `lemma_two_one_unitPolygon_measure_zero`, `lemma_two_one_rhombus_measure_zero`, `lemma_two_one_counterexample_three` | `MeasureZero.lean` |
| Theorem 4.3 | `two_rhombi_moduli_cobordant_to_one_measure_zero`, `two_rhombi_cobordant_to_one_measure_zero`, `two_rhombi_moduli_cobordant_to_one_measure_zero_atlas` | `TwoRhombusObstruction.lean` |

## Formalization Notes

All definitions, lemmas, and theorems in Robert Miranda, *Cobordism of Domes Over Curves* (`arXiv:2408.02517`, DOI `10.1090/proc/17333`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). One minor boundary-dimension condition in an intermediate lemma is noted below; all main theorems in the paper hold as stated.

### 1. Lemma 4.2 (Section 4) — Requirement $n \ge 4$

- **Source statement** (`dome-cobordism.tex`, lines 308–315, `arXiv:2408.02517`): Let $S \subset \widehat{S}$ be a sample polyhedron with $\widehat{S}$ closed orientable and boundary polygons $P_1, P_2, P_3 \in \mathcal{M}_n$. Then $(\pi \circ \delta)(\mathbb{E}^S / \mathrm{Isom}^+\mathbb{E}) \subset \mathbb{E}^{P_1, P_2} / \mathrm{Isom}^+\mathbb{E}$ has measure $0$.
- **Statement discrepancy**: In the proof (`dome-cobordism.tex`, line 314), setting $m = \dim(\mathbb{E}^{P_i} / \mathrm{Isom}^+\mathbb{E}) = 2n - 6$, the strict rank inequality $\frac{3}{2}m < 2m$ requires $m > 0$, i.e., $n \ge 4$. When $n = 3$, unit equilateral triangles satisfy the sample-polygon inequality $2\ell_e < \sum \ell$ (`dome-cobordism.tex`, line 193), so $P_1, P_2, P_3 \in \mathcal{M}_3$ are valid sample polygons with $m = 0$. Taking $S \subset S^2$ to be a regular unit tetrahedron with one triangular face retained and three open faces as boundary components (`Papers.arxiv_2408_02517.tetrahedronThreeBdryPolyhedron`), the realization space is nonempty (`Papers.arxiv_2408_02517.tetrahedronThreeBdryScheme`), the moduli projection $\pi \circ \delta$ surjects onto the singleton space $\mathbb{E}^{P_1, P_2} / \mathrm{Isom}^+\mathbb{E}$ (`Papers.arxiv_2408_02517.surjective_proj_polyhedronModuliBoundaryMap_three`), and the induced chart image in $\mathbb{R}^{(2\cdot 3 - 6) + (2\cdot 3 - 6)} = \mathbb{R}^0$ has Lebesgue volume $1 \ne 0$ (`Papers.arxiv_2408_02517.lemma_two_one_counterexample_three`).
- **Repaired statement and downstream impact**: Imposing $n \ge 4$ (`Papers.arxiv_2408_02517.lemma_two_one_unitPolygon_measure_zero`, generalized to unequal boundary sizes with $4 \le n_i$ and $n_3 + 3 < n_1 + n_2$ in `Papers.arxiv_2408_02517.lemma_two_one_measure_zero`, with non-vacuity witness `Papers.arxiv_2408_02517.nonempty_polyhedronScheme_unitPrism`) makes $m = 2n - 6 \ge 2 > 0$, so the CAD stratification and Sard argument go through verbatim. Every downstream use of Lemma 4.2 in the paper (Theorem 4.3 and Theorem 1.2) specializes to unit rhombi ($n = 4$, `Papers.arxiv_2408_02517.lemma_two_one_rhombus_measure_zero`) and is completely unaffected.
