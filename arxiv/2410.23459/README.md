# Remarks on Fixed Point Assertions in Digital Topology, 9 (`arXiv:2410.23459v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Laurence Boxer, *"Remarks on Fixed Point Assertions in Digital Topology, 9"*
(`arXiv:2410.23459v1`).

## Formalization Notes

Statement discrepancy identified during the Lean 4 formalization of Laurence Boxer, *"Remarks on
Fixed Point Assertions in Digital Topology, 9"* (`arXiv:2410.23459v1`,
`10-30-24.tex`).

### 1. Exponent Bound $p \ge 1$ for the $\ell_p$ Metric on $\mathbb{Z}^n$

- **Source location**: Subsection 2.2, first bullet,
  `10-30-24.tex`, lines 261–268 (`arXiv:2410.23459v1`).
- **Note**: Subsection 2.2 defines a digital metric space $(X, d, \kappa)$ as a digital image
  $(X, \kappa)$ equipped with a metric $d$ on $X$ (lines 253–254), and states that for
  $x, y \in \mathbb{Z}^n$ and $p > 0$,
  $$d(x, y) = \left(\sum_{i=1}^n |x_i - y_i|^p\right)^{1/p}$$
  defines the $\ell_p$ metric. For $0 < p < 1$ and $n \ge 2$, Minkowski's inequality reverses and
  this expression does not satisfy the triangle inequality on integer-lattice digital images: for
  $x = (0, 0)$, $z = (1, 0)$, and $y = (1, 1)$ in $\mathbb{Z}^2$, one has $d(x, z) = 1$,
  $d(z, y) = 1$, and $d(x, y) = 2^{1/p} > 2 = d(x, z) + d(z, y)$.
- **Compiled Lean counterexample**:
  `Papers.arxiv_2410_23459.not_lpDist_triangle_of_lt_one` in
  `Papers/arxiv-2410.23459/Preliminaries.lean` proves that for every real $p$ satisfying
  $0 < p < 1$, the triangle inequality fails on the finite $c_1$-connected three-point digital image
  `Papers.arxiv_2410_23459.lpTriangleCounterexampleSet`
  $= \{(0, 0), (1, 0), (1, 1)\} \subseteq \mathbb{Z}^2$
  (`Papers.arxiv_2410_23459.finite_lpTriangleCounterexampleSet`,
  `Papers.arxiv_2410_23459.isDigitalConnected_lpTriangleCounterexampleSet`).
- **Formalized statement**: `Papers.arxiv_2410_23459.lpMetricSpace`
  (`Papers/arxiv-2410.23459/Preliminaries.lean`) equips any $X \subseteq \mathrm{Fin}\, n \to \mathbb{Z}$
  with a genuine `MetricSpace` structure for $1 \le p$ (`[Fact (1 ≤ p)]`, via Mathlib's `PiLp`),
  while properties depending only on the coordinatewise expression
  `Papers.arxiv_2410_23459.lpDist p` — including unit separation on distinct lattice points
  (`Papers.arxiv_2410_23459.one_le_lpDist_of_ne`), unit distance on $c_1$-adjacent pairs
  (`Papers.arxiv_2410_23459.lpDist_eq_one_of_digitalGridGraph_one`), constancy of
  $c_1$-connected contractions (`Papers.arxiv_2410_23459.eq_of_lpDist_contraction_digitalGridGraph_one`),
  and the $L = M$ collapse in Section 7.3
  (`Papers.arxiv_2410_23459.eq_and_const_of_digitalGridGraph_one_lpDist`) — are established both
  for `lpMetricSpace` ($p \ge 1$) and directly for `lpDist p` across all $p > 0$.

## Source & Attribution

- **Title**: *Remarks on Fixed Point Assertions in Digital Topology, 9*
- **Author**: Laurence Boxer (Department of Computer and Information Sciences, Niagara University;
  Department of Computer Science and Engineering, State University of New York at Buffalo)
- **Copyright**: Copyright © 2024 Laurence Boxer (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2410.23459> (formalized version: `arXiv:2410.23459v1`,
  `10-30-24.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2410.23459/`,
  `Papers/arxiv-2410.23459.lean`, and `README.md` are an AI-generated formalization
  adapted from `arXiv:2410.23459v1`, translating mathematical definitions, statements, proofs, and
  counterexample constructions into machine-checked Lean 4 code. No endorsement by or affiliation
  with the original author is implied.

## Mathematical Scope & Foundations

Every formalizable definition, theorem, lemma, proposition, remark, figure-based counterexample
(`7ptSCC.eps`, `ForHanRemark5.2.eps`), and non-integrality argument in Sections 2–8 of
`arXiv:2410.23459v1` is formalized and proved in Lean 4 under `namespace Papers.arxiv_2410_23459`
with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`s. No open
conjectures are assumed. Bibliographic citation tables and prose remarks critiquing ill-typed,
undefined, or unproved assertions in external papers (such as Section 3.2 on unused surface
definitions, Section 3.7 on finiteness remarks, Section 3.12 on undefined subset distances,
Sections 5.2, 7.1, and 8.1 on citation tables, Section 5.3 on $\Psi(u) \subset \phi(u)$, Section
7.5 on unproved dependent assertions, and Section 8.2 on undefined symbols) are documented in module
headers, while every concrete mathematical triviality, counterexample, or non-integrality argument
accompanying those critiques is formalized and proved.

Digital images $(X, \kappa)$ are modeled on integer lattices $\mathrm{Fin}\, n \to \mathbb{Z}$ and
`SimpleGraph` adjacencies using shared `PaperLib` definitions (`SimpleGraph.AdjOrEq`,
`SimpleGraph.digitalGridGraph`, `SimpleGraph.IsDigitalConnected`, `SimpleGraph.DigitalContinuous`,
`SimpleGraph.IsSimpleClosedCurve`, `SimpleGraph.digitalNeighborhood`) together with
`Papers.arxiv_2410_23459.IsDigitalIso`,
$\ell_p$ ($p \ge 1$) and Euclidean metrics via `PiLp` and `EuclideanSpace ℝ (Fin n)`,
shortest-path metrics via `SimpleGraph.Connected.metricSpace`, uniform discreteness via
`Metric.IsUniformlyDiscreteSpace`, Edelstein contractive maps via `IsEdelsteinContractive`, Kannan
and Ćirić–Reich–Rus contractions via `IsKannanContraction` and `IsCiricReichRusContraction`, and
Jungck weak compatibility via `Function.WeaklyCompatible`. See [Formalization Notes](#formalization-notes)
for the note on Subsection 2.2 ($p \ge 1$ vs. $p > 0$ for the $\ell_p$ triangle inequality on
$\mathbb{Z}^n$, $n \ge 2$).

## Section-to-Module Mapping

| Paper Section (`10-30-24.tex`) | Module | Key Formalized Results (`Papers.arxiv_2410_23459`) |
|:--- |:--- |:--- |
| Section 2: Preliminaries (lines 108–415) | `Papers/arxiv-2410.23459/Preliminaries.lean` | Lattice $c_u$-adjacencies (`digitalGridGraph_adj_iff_cuAdj`, `digitalGridGraph_one_adj_iff_sum_abs`), $\kappa$-paths (`IsDigitalPath`), connectedness and $\kappa$-components (`isDigitalConnected_induce_iff_exists_isDigitalPath`, `digitalComponent`), continuity (`IsDigitallyContinuousOn`, `digitalContinuous_induce_iff_adjOrEq`, `digitalContinuous_induce_iff_image_connected`), $\ell_p$ / Manhattan / Euclidean / shortest-path metrics (`lpMetricSpace`, `euclideanMetricSpace`, `shortestPathMetricSpace`), $c_u$ Euclidean bound (`exists_adj_digitalGridGraph_dist_eq_sqrt`), $p < 1$ triangle-inequality counterexample (`not_lpDist_triangle_of_lt_one`), neighborhoods (`mem_induce_digitalNeighborhood_iff_shortestPath_dist_le`), uniform discreteness, completeness & diameter (`isUniformlyDiscreteSpace_of_finite`, `isEventuallyConstant_of_cauchySeq`, `completeSpace_of_isUniformlyDiscreteSpace`, `exists_mem_dist_eq_diam_of_finite`). |
| Subsections 3.1–3.6: Contractions, Iterates & Complexity (lines 417–691) | `Papers/arxiv-2410.23459/HanContractions.lean` | Singleton characterization of FPP (`hasFixedPointProperty_iff_encard_eq_one`, `hasFixedPointProperty_iff_ncard_eq_one`), digital Banach principle (`IsDigitalContraction.existsUnique_fixedPt`, `existsUnique_fixedPt_euclidean_of_isDigitalContraction`), discontinuous 3-point Euclidean contraction in $\mathbb{Z}^5$ (`hanCounterexampleSet`, `not_isDigitallyContinuousMap_hanCounterexampleMap`), infinite powers-of-two halving counterexample (`powersOfTwoSet`, `range_iterate_halvingContractionMap`), finite strictly distance-decreasing iteration collapse (`existsUnique_fixedPt_and_iterate_image_eq_singleton_of_dist_lt`), complexity measure $C^\sharp(X, \kappa)$ (`contractionComplexity`, `contractionComplexity_eq_one_of_digitalGridGraph_one`, `contractionComplexity_hanCounterexampleSet`, `exists_isDigitalIso_contractionComplexity_ne`). |
| Subsections 3.8–3.12 & Section 4: Simple Closed Curves & Stability Collapse (lines 699–1123) | `Papers/arxiv-2410.23459/SimpleClosedCurves.lean` | Digital simple closed curves (`IsDigitalSimpleClosedCurve`, `isDigitalSimpleClosedCurve_of_isSimpleClosedCurve`, `unitSquareCurve`), constancy on $c_1$-connected $\ell_p$ spaces (`eq_of_isDigitalContraction_digitalGridGraph_one_lpMetricSpace`), exact 7-point $c_2$ simple closed curve from `7ptSCC.eps` (`sevenPointSCC`, `isSimpleClosedCurve_sevenPointSeq`, `not_even_ncard_sevenPointSCC`, `digitalNeighborhood_sevenPointSCC_x4`), amended bound $C^\sharp(X, c_u) \le 3$ (`contractionComplexity_le_three_of_isDigitalSimpleClosedCurve`), uniform $c_u$-connectedness (`IsUniformlyCuConnected`, `eq_of_isUniformlyCuConnected_of_isDigitalContraction`, `contractionComplexity_hanCounterexampleSet_ne_one`), 9-point `ForHanRemark5.2.eps` counterexample (`hanFig4cSet`, `hanFig4c_omitted_diagonals`, `not_isDigitalSimpleClosedCurve_hanFig4cSet`, `not_isSimpleClosedCurve_hanFig4cSet`), Han 5.3 critique (`han5_3_attempt_fails_on_sevenPointSCC`), midpoint-closed integer-lattice collapse (`IsAdditiveMap`, `eq_singleton_zero_of_midpoint_closed_intLattice`, `eq_singleton_zero_of_midpoint_closed_intSet`). |
| Section 5: Park et al. & Okwegye–Akyenyi's contractions (lines 1124–1525) | `Papers/arxiv-2410.23459/KannanReich.lean` | Discontinuous Euclidean Kannan contraction in $\mathbb{Z}^{17}$ (`kannanDiscontSet`, `isKannanContraction_kannanDiscontMap`, `not_isDigitallyContinuousMap_kannanDiscontMap`), Kannan fixed-point theorem (`existsUnique_fixedPt_of_isUniformlyDiscreteSpace_of_isKannanContraction`, `existsUnique_fixedPt_euclidean_of_isKannanContraction`), classical vs. universally quantified digital Reich contractions (`IsReichContraction`, `isReichContraction_of_isKannanContraction`, `isDigitalReichContraction_iff_const`, `isReichContraction_hanCounterexampleMap`, `not_isDigitalReichContraction_hanCounterexampleMap`), constancy under Okwegye–Akyenyi's inequalities (`IsOkAkMap1`, `IsOkAkMap2`, `eq_of_isOkAkMap1_or_isOkAkMap2`). |
| Sections 6–8: Weakly commutative / compatible maps & linear digital structure (lines 1526–2306) | `Papers/arxiv-2410.23459/CommonFixedPoints.lean` | Weakly commutative common fixed points (`IsWeaklyCommutative`, `existsUnique_commonFixedPt_of_isWeaklyCommutative`, `existsUnique_commonFixedPt_saluja_euclidean`, `salujaWitness_existsUnique_commonFixedPt`), all-quantified vs. Jungck weak compatibility and Abbas–Jungck refinement/counterexample (`IsWeaklyCompatibleAllQuantified`, `IsWeaklyCommutative.weaklyCompatible`, `exists_not_weaklyCompatible`, `unique_commonFixedPt_of_weaklyCompatible_of_unique_poc`, `exists_unique_poc_not_commonFixedPt_of_weaklyCompatibleAllQuantified`, `exists_weaklyCompatible_coincidence_ne_comp`), four-map common fixed points (`existsUnique_commonFixedPt_four_of_isUniformlyDiscreteSpace`, `fourMapWitness_existsUnique_commonFixedPt`), $L = M$ collapse (`eq_and_const_of_digitalGridGraph_one_lpMetricSpace`, `eq_and_const_of_digitalGridGraph_one_shortestPathMetricSpace`), non-integer and linear-digital-structure collapse (`nsmul_diamond_eq`, `exists_pos_nat_mul_notMem_Icc`, `exists_mem_Icc_add_notMem_Icc`, `eq_singleton_zero_of_diamond_icc`, `odd_div_two_add_three_notMem_range_intCast`). |
