# Mappings Contracting Triangles (`arXiv:2403.19488v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Ovidiu Popescu and Cristina Maria Păcurar, *"Mappings contracting triangles"* (`arXiv:2403.19488v1`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record factual discrepancies and typographical slips observed while formalizing `Mappings_contracting_triangles.tex` (`arXiv:2403.19488v1`).

### 1. Triangle Perimeter Calculation in Example 2.1 (lines 370–371)

- **Compiled source (`Mappings_contracting_triangles.tex`, lines 357–371)**:
  On $X = \{A, B, C, D, E\}$ with
  $$d(A,B) = d(A,D) = d(A,E) = d(B,C) = d(B,E) = 4, \quad d(C,E) = d(D,E) = 3, \quad d(A,C) = d(B,D) = d(C,D) = 2$$
  and $TA = C$, $TB = D$, $TC = TD = TE = E$, line 370 states:
  $$d(TA,TB) + d(TB,TC) + d(TA,TC) = 10 = d(A,B) + d(B,C) + d(A,C),$$
  and line 371 concludes that $T$ is not a mapping contracting perimeters of triangles.
- **Note**:
  Substituting $TA = C$, $TB = D$, and $TC = E$ into the specified metric gives
  $$d(TA,TB) + d(TB,TC) + d(TA,TC) = d(C,D) + d(D,E) + d(C,E) = 2 + 3 + 3 = 8 < 10.$$
  Evaluating all $\binom{5}{3} = 10$ triples of pairwise distinct vertices in $X$ shows that the image-to-domain perimeter ratio attains a maximum of $8 / 10 = 4 / 5 < 1$ (on $\{A, B, C\}$ and $\{A, B, D\}$), so $T$ in fact satisfies Petrov's triangle-perimeter contraction inequality with $\alpha = 4 / 5$. (The separation between Petrov's perimeter condition and Theorem 2.1 is still established cleanly by Example 2.2.)
- **Lean verification**:
  - `Papers.arxiv_2403_19488.trianglePerimeter_example1Map_ABC_eq_eight` (`Papers/arxiv_2403_19488/Examples.lean`) proves $p(TA, TB, TC) = 8$.
  - `Papers.arxiv_2403_19488.isTrianglePerimeterContractionWith_example1Map` (`Papers/arxiv_2403_19488/Examples.lean`) proves `IsTrianglePerimeterContractionWith (4 / 5) example1Map`.

### 2. Minor Typographical Notes in `Mappings_contracting_triangles.tex`

1. **Variable label in pairwise distinctness** (lines 103, 151, 338, 350): Definition 1.1, Definition 2.1, Corollary 2.1, and Corollary 2.2 print "pairwise distinct points $x,y,x \in X$" where $x, y, z \in X$ is intended.
2. **Proposition 2.1 proof at $\alpha = 0$** (line 177): The proof writes $\varphi(2\delta, 2\delta, 2\delta) < \varepsilon \frac{k}{\alpha}$; when $\alpha = 0$ the contraction bound gives $k \, d(Tx_0, Tx) \le 0$ directly, and the formalization handles $\alpha \in [0, 1)$ uniformly via $\max(\alpha, 1/2) \in (0, 1)$.
3. **Corollary 2.1 inequality** (line 336): The displayed right-hand side prints `\alpha \varphi\max\{d(x,y),d(y,z),d(x,z)\}` instead of `\alpha \max\{d(x,y),d(y,z),d(x,z)\}` (as confirmed by the proof on line 342 taking $\varphi(a,b,c) = \max\{a,b,c\}$).
4. **Corollary 2.2 inequality** (line 348): The displayed left-hand side contains a stray closing brace `d^2(Tz,Tx)\}`.
5. **Example 2.1 table** (lines 386 and 389): The line $M(TA, TD, TE) = 3 \text{ and } M(A, D, E) = 4$ appears twice in the displayed list.

## Source & Attribution

- **Title**: *Mappings contracting triangles*
- **Author(s)**: Ovidiu Popescu, Cristina Maria Păcurar
- **Copyright**: Copyright © 2024 Ovidiu Popescu, Cristina Maria Păcurar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19488 (`arXiv:2403.19488v1`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, propositions, theorems, remarks, corollaries, and finite separating examples in `Mappings_contracting_triangles.tex` (`arXiv:2403.19488v1`) are formalized in `namespace Papers.arxiv_2403_19488` on canonical `Mathlib` metric, periodic-point, and cardinality carriers (`PseudoMetricSpace`, `MetricSpace`, `CompleteSpace`, `Function.IsPeriodicPt`, `Function.minimalPeriod`, `Function.fixedPoints`, `ENat.card`) and shared triangle-perimeter fixed-point definitions (`PaperLib.Topology.FixedPoint.TrianglePerimeter`):

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_19488/Gauge.lean` | Section 2, class $\Phi$ ($\Phi 1$–$\Phi 5$, lines 122–132) & Remark 2.1 (lines 134–142) | `IsTriangleGauge`, `IsTriangleGauge.of_swap`, `perimeterGauge`, `maxSideGauge`, `lpSideGauge`, `sqrtSumSqGauge` |
| `Papers/arxiv_2403_19488/Contraction.lean` | Section 2, Definition 2.1 & Eq. (1), Proposition 2.1, & Theorem 2.1 orbit estimates (lines 145–278) | `IsTriangleContractionWith`, `IsTriangleContraction`, `IsTriangleContractionWith.continuous`, `IsTriangleContractionWith.cauchySeq_iterate_of_not_isFixedPt` |
| `Papers/arxiv_2403_19488/FixedPoint.lean` | Section 2, Definition 2.2, Theorem 2.1, Remarks 2.2–2.3 (recovering Section 1, Theorem 1.1), & Corollaries 2.1–2.2 (lines 183–354) | `IsPrimePeriodTwo`, `IsTriangleContraction.theorem_2_1`, `IsTriangleContraction.unique_isFixedPt_of_tendsto_iterate_subseq_ne`, `petrov_from_theorem_2_1`, `corollary_2_7`, `corollary_2_8` |
| `Papers/arxiv_2403_19488/Examples.lean` | Section 2, Examples 2.1 & 2.2 (lines 356–440) | `Example1Point`, `example1Map`, `isTriangleContractionWith_maxSideGauge_example1Map`, `Example2Point`, `example2Map`, `isTriangleContractionWith_sqrtSumSqGauge_example2Map` |
| `Papers/arxiv_2403_19488.lean` | Full paper export | Re-exports all four modules above |
