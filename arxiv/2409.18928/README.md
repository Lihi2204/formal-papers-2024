# Formalization of `arxiv-2409.18928`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of:

> Gennadiy Averkov and Ivan Soprunov, *"An Algebraic-Combinatorial Proof of a Bézout-Type
> Inequality for Mixed Volumes of Three-Dimensional Zonoids"*, `arXiv:2409.18928v1`, DOI:
> `https://doi.org/10.1007/s00454-025-00745-2`, Discrete & Computational Geometry (2025)
> (`3_zonoids_dim_3.tex`).

## Formalization Notes

All numbered theorems, propositions, and lemmas in
`3_zonoids_dim_3.tex` (`arXiv:2409.18928v1`, Theorem 1
`\label{main:thm}`, Lemma 2 `\label{L:FMMZ}`, and Proposition 6 `\label{P:abstract}`) are
mathematically true verbatim as stated and are formalized without modification or extra hypotheses.

Two clerical typographical slips appear in background exposition formulas and are documented below:

### 1. Omitted scalar factor $\alpha_i$ on the right-hand side of property `(P2)`

1. **Exact source location**: `3_zonoids_dim_3.tex`, line 349
   (Section 2, property `(P2)`):
   $$\V\!\left(\sum_{i=1}^m \alpha_i A_i, B, C\right) = \sum_{i=1}^m \V(A_i, B, C)$$
   for $\alpha_i \ge 0$ and convex bodies $A_i, B, C \subset \mathbb{R}^3$.
2. **Mathematical counterexample**: The right-hand side omits the scalar factors $\alpha_i$. Taking
   $m = 1$, $\alpha_1 = 2 \ge 0$, and $A_1 = B = C = P$ for any convex body $P \subset \mathbb{R}^3$
   with $\mathrm{Vol}_3(P) > 0$ (for example, the square pyramid $P$ of volume $1/3$) gives
   $$\V(2 P, P, P) = 2\,\V(P, P, P) = \frac{2}{3} \ne \frac{1}{3} = \V(P, P, P).$$
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2409_18928.not_forall_mixedVolume3_sum_smul_unscaled` in
   `Papers/arxiv_2409_18928/BezoutZonoid.lean` provides a counterexample to the literal unscaled identity under all
   stated hypotheses ($1 \le m$ and $\forall i,\, 0 \le \alpha_i$).
4. **Sharp amended theorem**:
   `Papers.arxiv_2409_18928.mixedVolume3_finset_sum_smul_left` (together with `_mid` and `_right`)
   in `Papers/arxiv_2409_18928/BezoutZonoid.lean` proves exact nonnegative Minkowski linearity
   $$\V\!\left(\sum_{i \in s} \alpha_i A_i, B, C\right) = \sum_{i \in s} \alpha_i\,\V(A_i, B, C)$$
   whenever $\alpha_i \ge 0$ for all $i \in s$.

### 2. Clerical subscript slip $\lambda_{i_k}$ for $\lambda_{i_d}$ in the general volume polynomial

1. **Exact source location**: `3_zonoids_dim_3.tex`, line 285
   (Section 1, Introduction):
   $$f_{A_1,\ldots,A_k}(\lambda_1,\ldots,\lambda_k)
     = \sum_{1 \le i_1,\ldots,i_d \le k} \lambda_{i_1} \cdots \lambda_{i_k}\,\V(A_{i_1},\ldots,A_{i_d}).$$
2. **Explanation**: The summation binds the $d$ indices $i_1, \ldots, i_d \in \{1, \ldots, k\}$
   (so $i_k$ is unbound whenever $k > d$), and lines 271–272 explicitly state that
   $f_{A_1,\ldots,A_k}$ is homogeneous of degree $d$ (confirmed on lines 290–291 for $d = k = 3$).
   The final factor in the monomial product is intended to be $\lambda_{i_d}$ rather than
   $\lambda_{i_k}$.
3. **Formalization**: `Papers.arxiv_2409_18928.volumePolynomial` in
   `Papers/arxiv_2409_18928/GeneralConvexComparison.lean` uses the degree-$d$ monomial product
   $\prod_{r : \mathrm{Fin}\, d} X_{j(r)}$, proved homogeneous of degree $d$
   (`Papers.arxiv_2409_18928.isHomogeneous_volumePolynomial`) and matching
   $\mathrm{Vol}_d(\sum_{r=1}^k \lambda_r A_r)$ for all $\lambda_r \ge 0$
   (`Papers.arxiv_2409_18928.eval_volumePolynomial_eq_volume`).

## Source & Attribution

- **Title**: *An Algebraic-Combinatorial Proof of a Bézout-Type Inequality for Mixed Volumes of Three-Dimensional Zonoids*
- **Author(s)**: Gennadiy Averkov, Ivan Soprunov
- **Copyright**: Copyright © 2025 Gennadiy Averkov, Ivan Soprunov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.18928 (`arXiv:2409.18928v1`); DOI: https://doi.org/10.1007/s00454-025-00745-2; Discrete & Computational Geometry (Rank #104)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Summary

### Reusable Convex-Geometry Infrastructure (`PaperLib.Geometry.Convex.Zonoid`)

- `PaperLib/Geometry/Convex/Zonoid/Basic.lean`: origin-symmetric segments
  (`ConvexBody.originSegment`) and origin-symmetric zonoids (`ConvexBody.IsZonoid`).
- `PaperLib/Geometry/Convex/Zonoid/AffineZonoid.lean`: bundled segments
  (`ConvexBody.segment`) and origin-anchored zonotopes (`ConvexBody.zonotope`), general
  zonotope and affine zonoid predicates (`Convex.IsZonotope`, `ConvexBody.IsZonotope`,
  `Convex.IsAffineZonoid`, `ConvexBody.IsAffineZonoid`), Hausdorff closure characterization,
  continuity of linear maps on convex bodies, central symmetry, 1D characterization, and planar
  separation witnesses (`stdTriangleFinTwo`).
- `PaperLib/Geometry/Convex/Zonoid/MixedVolume.lean`: linear-map determinant equivariance
  (`ConvexBody.mixedVolume_map`), line-segment mixed-volume determinant formula
  (`ConvexBody.mixedVolume_segment_origin`), Cauchy–Shephard zonotope multilinearity expansion
  (`ConvexBody.mixedVolume_zonotope`), parallel-segment vanishing
  (`ConvexBody.mixedVolume_eq_zero_of_parallel_segments`), and the Shephard–McMullen zonotope
  volume formula (`ConvexBody.volume_zonotope_fin`, `ConvexBody.volume_zonotope_fin_three`) with
  planar and spatial evaluations.

### Paper Formalization (`Papers.arxiv_2409_18928`)

- `Papers/arxiv_2409_18928/PolyhedralBiconvex.lean`: Definitions 3–5, Figure 1, Proposition 6
  (`\label{P:abstract}`: `biconvex_le_mul_iff_on_generatingSet`), the `m!`-region weighted braid
  subdivision (`weightedBraidSubdivision`, Figure 2 `\label{F:braid}`), and the two-slope
  generating set (`twoSlopeGeneratingSet`, `sumAbsSlopeDet`).
- `Papers/arxiv_2409_18928/GeneralConvexComparison.lean`: multivariate volume polynomial
  (`volumePolynomial`), `10`-term cubic expansion (`volumePolynomial_fin_three_eq`), general
  convex-body Bézout inequality `\eqref{e:square}` with sharp constant `2`
  (`mixedVolume_cons_aa_mul_bc_le_two`, `general_convex_bezout_const_iff`), and the square-pyramid
  counterexample to `3 / 2` (`squarePyramid`, `not_zonoid_bezout_squarePyramid`).
- `Papers/arxiv_2409_18928/DeterminantInequality.lean`: Remark 7 four-part square identity
  `(s₁ s₄ - s₂ s₃)^2` (`bezout_four_part_sub_eq_sq`), Lemma 2 (`\label{L:FMMZ}`:
  `sumAbsDet3_mul_sum_abs_le`, `sum_abs_det3_coords_mul_le`), and Remark 9 Grassmannian Plücker
  cone formulation on `Abs(Gr(3, m + 2))` and `Abs(Gr(3, 6))` (`absGrassmannPlucker_bezout_ineq`,
  `forall_absGrassmannPlucker_bezout_iff`, `absGrassmannPlucker_four_imp_all`,
  `absGrassmannPlucker_six_bezout_ineq`).
- `Papers/arxiv_2409_18928/BezoutZonoid.lean`: mixed-volume properties `(P1)`–`(P8)`, Theorem 1
  (`\label{main:thm}`: `mixedVolume3_zonoid_bezout` and `mixedVolume_set_zonoid_bezout`),
  Theorem 1 ↔ Lemma 2 equivalence (`zonoid_bezout_iff_det3_ineq`), strict containment of 3D zonoid
  volume polynomials (`zonoidVolumePolynomials_ssubset_convexBodyVolumePolynomials`), Remark 8
  four-segment reduction (`zonoid_bezout_of_four_segments`), equality criterion `s₁ s₄ = s₂ s₃`
  (`mixedVolume3_fourSegmentZonotope_eq_iff`), full-dimensional non-vacuity witnesses, and
  optimality of `3 / 2` (`zonoid_bezout_const_iff`).
- `Papers/arxiv_2409_18928.lean`: top-level module exporting all `Papers.arxiv_2409_18928`
  submodules.
- `## Formalization Notes`: clerical source notes and disproof of unscaled `(P2)`.
