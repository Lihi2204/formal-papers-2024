# Quadrature Rules for Splines of High Smoothness on Uniformly Refined Triangles (`arXiv:2412.06678`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Salah Eddargani, Carla Manni, and Hendrik Speleers**, *"Quadrature rules for splines of high smoothness on uniformly refined triangles"*, 2024 arXiv preprint (`arXiv:2412.06678v1`), published in *Mathematics of Computation* **95** (2026), 321–338 (DOI: `https://doi.org/10.1090/mcom/4058`).

All mathematical definitions, equations, lemmas, propositions, theorems, examples, and sharpness counterexamples in the paper are formalized and proved from standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Title**: *Quadrature rules for splines of high smoothness on uniformly refined triangles*
- **Author(s)**: Salah Eddargani, Carla Manni, Hendrik Speleers
- **Source**: https://arxiv.org/abs/2412.06678 (`arXiv:2412.06678v1`, 2024 preprint); published in *Math. Comp.* **95** (2026), 321–338 (DOI: https://doi.org/10.1090/mcom/4058)
- **Divergences**: None. All eight theorem-like results (Propositions 3.1, 3.3, 4.1, 4.3; Lemmas 3.2, 4.2; Theorems 3.4, 4.4), together with Examples 3.5 and 4.5 and Remarks 3.6, 4.6, and 4.7, are formalized directly without mathematical divergences. In particular, the dimension formulas in Propositions 3.1 and 4.1 are proved from first principles via smoothing-cofactor syzygies rather than axiomatizing Lai–Schumaker Theorem 9.3.

## Source & Attribution

- **Title**: *Quadrature rules for splines of high smoothness on uniformly refined triangles*
- **Author(s)**: Salah Eddargani, Carla Manni, Hendrik Speleers
- **Copyright**: Copyright © 2024 Salah Eddargani, Carla Manni, Hendrik Speleers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.06678 (`arXiv:2412.06678v1`, 2024 preprint); published in *Math. Comp.* **95** (2026), 321–338 (DOI: https://doi.org/10.1090/mcom/4058)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Role |
|:--- |:--- |
| `PaperLib/NumericalAnalysis/Quadrature/TriangleSymmetry.lean` | Paper-independent $\mathfrak{S}_3$-symmetric quadrature rules on planar triangles, Lyness–Jespersen / Wandzurat–Xiao orbit types $[n_0, n_1, n_2]$ ($n = n_0 + 3 n_1 + 6 n_2$), and 3-node quadratic & 4-node cubic Hammer–Stroud rules (Section 2.2) |
| `Papers/arxiv_2412_06678/Defs.lean` | Area-normalized bivariate simplex splines (Eq. (2.1)), non-negativity, convex-hull support, directional derivatives, Micchelli recurrence, knot insertion, polynomiality off knot lines, Bernstein polynomials on a triangle, and $C^\rho$ spline spaces $\mathbb{S}^\rho_d(\Delta)$ (Sections 2.1 & 2.3) |
| `Papers/arxiv_2412_06678/Splits.lean` | Uniform Clough–Tocher ($\Delta_{\mathrm{CT}}$, 3 micro-triangles) and Powell–Sabin ($\Delta_{\mathrm{PS}}$, 6 micro-triangles) refinements, conformality, median lines, and $\mathfrak{S}_3$ equivariance (Section 2.3) |
| `Papers/arxiv_2412_06678/StarDimension.lean` | Interior-star smoothing cofactor syzygies and exact dimension formulas for $\mathbb{S}^\rho_d(\Delta_{\mathrm{CT}})$ (Proposition 3.1, Eq. (3.1), Eq. (3.2), and collapse to $\mathbb{P}_d(T)$ for $d \le 3r - 1$) |
| `Papers/arxiv_2412_06678/SubTriangleBernstein.lean` | Sub-triangle Bernstein identity for vertex-supported simplex splines, barycentric polynomial divisibility, and exact integrals over conformal splits |
| `Papers/arxiv_2412_06678/CloughTocherSplines.lean` | Clough–Tocher simplex splines (Eq. (3.3)), $C^\rho$ smoothness from knot-line multiplicities, Bernstein specialization (Eq. (3.4)), central refinement (Eq. (3.5)), $\mathfrak{S}_3$ equivariance, and exact integrals |
| `Papers/arxiv_2412_06678/CloughTocher.lean` | Normal derivative jump operator across interior micro-edges, Lemma 3.2 and Eq. (3.6), Proposition 3.3 and Eq. (3.7), Theorem 3.4, Example 3.5 and Eq. (3.8), and Remark 3.6 ($C^0$ sharpness) |
| `Papers/arxiv_2412_06678/PowellSabinDimension.lean` | Midpoint-ray / vertex-ray cofactor decomposition and exact dimension of $\mathbb{S}^\rho_d(\Delta_{\mathrm{PS}})$ for all $0 \le \rho < d$, maximal smoothness $(2r-1, 2r)$, and odd degrees $d = 2r + 1$ (Proposition 4.1 and Eq. (4.1)) |
| `Papers/arxiv_2412_06678/PowellSabinSplines.lean` | Powell–Sabin simplex splines (Eq. (4.2)), two-piece polynomial structure on median half-triangles, $C^\rho$ membership, Bernstein specialization, and edge refinement (Eq. (4.3)) |
| `Papers/arxiv_2412_06678/PowellSabinBasis.lean` | $\mathfrak{S}_3$ equivariance and exact integrals of Powell–Sabin edge splines, Lemma 4.2, and Proposition 4.3 and Eq. (4.4) |
| `Papers/arxiv_2412_06678/PowellSabin.lean` | Theorem 4.4, Example 4.5 and Eq. (4.5), Remark 4.6 ($C^0$ quadratic sharpness), and Remark 4.7 (odd-degree counterexample on $\mathbb{S}^2_3(\Delta_{\mathrm{PS}})$) |
| `Papers/arxiv_2412_06678.lean` | Top-level umbrella module exporting `Papers.arxiv_2412_06678` |

## 1:1 TeX-to-Lean Theorem Map (`EMS_MCOM_final.tex`)

| Paper Item (`EMS_MCOM_final.tex`) | Lean Declaration(s) |
|:--- |:--- |
| §2.1 Normalized volume & area simplex splines (Eq. (2.1), lines 198–232) | `Papers.arxiv_2412_06678.normVolSimplexSpline`, `integral_normVolSimplexSpline`, `normAreaSpline`, `integral_normAreaSpline` |
| §2.1 Non-negativity, convex-hull support, piecewise polynomiality & $C^{d-m+1}$ knot-line smoothness (lines 212–217) | `Papers.arxiv_2412_06678.normAreaSpline_nonneg`, `normAreaSpline_eq_zero_of_notMem_convexHull`, `normAreaSpline_eq_polyEval2_on_convex_off_knotlines`, `dvd_pow_of_normAreaSpline_across_line` |
| §2.1 Directional derivative, recurrence & knot insertion (lines 234–247) | `Papers.arxiv_2412_06678.hasDerivAt_normAreaSpline`, `normAreaSpline_recurrence`, `normAreaSpline_knotInsertion` |
| §2.2 Symmetric quadrature rules & orbit decomposition $n = n_0 + 3 n_1 + 6 n_2$ (lines 248–414) | `Quadrature.TriangleQuadRule`, `IsExactOn`, `IsSymmetric`, `SymOrbitQuadRule`, `SymOrbitQuadRule.card_nodes` |
| §2.3 Polynomial space $\mathbb{P}_d(T)$, Bernstein basis & spline space $\mathbb{S}^\rho_d(\Delta)$ (lines 415–450) | `Papers.arxiv_2412_06678.polyOnTriangle`, `finrank_polyOnTriangle`, `bernsteinOnTriangle`, `splineSpace` |
| §2.3 Uniform Clough–Tocher ($\Delta_{\mathrm{CT}}$) & Powell–Sabin ($\Delta_{\mathrm{PS}}$) splits (lines 451–479) | `Papers.arxiv_2412_06678.cloughTocherSplit`, `ctSplineSpace`, `powellSabinSplit`, `psSplineSpace` |
| **Proposition 3.1** and Eq. (3.1) (dimension of $\mathbb{S}^\rho_d(\Delta_{\mathrm{CT}})$, lines 486–494) | `Papers.arxiv_2412_06678.finrank_ctSplineSpace`, `finrank_ctSplineSpace_int` |
| §3 Polynomial collapse $\mathbb{S}^{2r}_{3r}(\Delta_{\mathrm{CT}}) = \mathbb{P}_{3r}(T)$ & Eq. (3.2) (lines 495–505) | `Papers.arxiv_2412_06678.ctSplineSpace_eq_polyOnTriangle_of_le`, `ctSplineSpace_eq_polyOnTriangle`, `finrank_ctSplineSpace_maxSmooth`, `finrank_ctSplineSpace_examples` |
| §3 Graphic Clough–Tocher spline $\mathcal{N}(i, j, k, \ell)$ (Eq. (3.3), lines 506–515) | `Papers.arxiv_2412_06678.ctSplineFun`, `ctSplineOnTriangle`, `ctSplineOnTriangle_mem_ctSplineSpace` |
| §3 Bernstein specialization (Eq. (3.4)) & central refinement (Eq. (3.5), lines 517–533) | `Papers.arxiv_2412_06678.ctSplineOnTriangle_bernstein`, `ctSplineOnTriangle_bernstein_central`, `setIntegral_ctCentralSplines` |
| **Lemma 3.2** and Eq. (3.6) (lines 535–567) | `Papers.arxiv_2412_06678.ctEdgeJump`, `ctEdgeJump_eq_zero_of_mem_ctSplineSpace`, `ctEdgeJump_ctCentralSplines_skew_and_ne_zero`, `ct_linear_comb_mem_polyOnTriangle_iff` |
| **Proposition 3.3** and Eq. (3.7) (lines 571–611) | `Papers.arxiv_2412_06678.ctBasisIndices`, `card_ctBasisIndices`, `linearIndependent_ctBasisOnTriangle`, `ctSplineBasis`, `ctBasisSet_isBasis` |
| **Theorem 3.4** (lines 614–631) | `Papers.arxiv_2412_06678.isExactOn_ctSplineFunSet_of_isSymmetric`, `symOrbitQuadRule_isExactOn_ctSplineFunSet` |
| **Example 3.5** and Eq. (3.8) (lines 633–639) | `Quadrature.hammerStroudCubic`, `Papers.arxiv_2412_06678.hammerStroudCubic_isExactOn_ctSplineFunSet` |
| **Remark 3.6** ($C^0$ cubic sharpness via $\mathcal{N}(3, 2, 0, 1)$, lines 641–646) | `Papers.arxiv_2412_06678.ctSharpnessSpline_properties`, `hammerStroudCubic_not_isExactOn_ctSplineFunSet_zero` |
| **Proposition 4.1** and Eq. (4.1) (dimension of $\mathbb{S}^\rho_d(\Delta_{\mathrm{PS}})$, lines 654–662) | `Papers.arxiv_2412_06678.finrank_psSplineSpace`, `finrank_psSplineSpace_int` |
| §4 Maximal smoothness $\dim \mathbb{S}^{2r-1}_{2r}(\Delta_{\mathrm{PS}}) = \dim \mathbb{P}_{2r}(T) + 3$ & odd degree $d = 2r + 1$ (lines 663–674) | `Papers.arxiv_2412_06678.finrank_psSplineSpace_maxSmooth`, `finrank_psSplineSpace_examples`, `finrank_psSplineSpace_odd` |
| §4 Graphic Powell–Sabin spline (Eq. (4.2)) & edge refinement (Eq. (4.3), lines 676–708) | `Papers.arxiv_2412_06678.psSplineFun`, `psSplineOnTriangle`, `psSplineOnTriangle_mem_psSplineSpace`, `psSplineOnTriangle_bernstein`, `psSplineOnTriangle_bernstein_edge` |
| **Lemma 4.2** (lines 710–721) | `Papers.arxiv_2412_06678.not_mem_polyOnTriangle_psEdgeSpline`, `ps_linear_comb_mem_polyOnTriangle_iff` |
| **Proposition 4.3** and Eq. (4.4) (lines 724–742) | `Papers.arxiv_2412_06678.psBasisIndices`, `card_psBasisIndices`, `linearIndependent_psBasisOnTriangle`, `psSplineBasis`, `psBasisSet_isBasis` |
| **Theorem 4.4** (lines 745–763) | `Papers.arxiv_2412_06678.isExactOn_psSplineFunSet_of_isSymmetric`, `symOrbitQuadRule_isExactOn_psSplineFunSet` |
| **Example 4.5** and Eq. (4.5) (lines 765–771) | `Quadrature.hammerStroudQuadratic`, `Papers.arxiv_2412_06678.hammerStroudQuadratic_isExactOn_psSplineFunSet` |
| **Remark 4.6** ($C^0$ quadratic sharpness via $\mathcal{N}_{\mathrm{PS}}(2, 0, 1, 2, 0, 0)$, lines 773–784) | `Papers.arxiv_2412_06678.psQuadraticSharpness_properties`, `hammerStroudQuadratic_not_isExactOn_psSplineFunSet_zero` |
| **Remark 4.7** (failure of odd-degree counterpart via $\mathcal{N}_{\mathrm{PS}}(4, 0, 1, 1, 0, 0) \in \mathbb{S}^2_3(\Delta_{\mathrm{PS}})$, lines 786–798) | `Papers.arxiv_2412_06678.psOddDegreeCounterexample_properties`, `hammerStroudCubic_not_isExactOn_psSplineFunSet_odd` |

## Scope & Source Notes

- Figures 1–5 in `EMS_MCOM_final.tex` illustrate geometric node orbits, macro-element splits, and graphic multiplicity conventions, whose underlying mathematical structures (`SymOrbitQuadRule`, `cloughTocherSplit`, `powellSabinSplit`, `ctSplineOnTriangle`, `psSplineOnTriangle`) are formalized directly in Lean.
- Section 5 (*Conclusion*, lines 801–836) is expository prose summarizing Sections 3–4 and discussing future extensions to non-uniform splits and multivariate settings without introducing additional formal statements.
- All theorem-like results, examples, and sharpness counterexamples are formalized directly without mathematical divergences (see [Formalization Notes](#formalization-notes)).
