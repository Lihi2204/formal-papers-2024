# Formalization of *Canonical theorems in geometric Ramsey theory* (`arXiv:2404.11454`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Canonical theorems in geometric Ramsey theory*
- **Author(s)**: Panna Gehér, Arsenii Sagdeev, Géza Tóth
- **Copyright**: Copyright © 2025 Panna Gehér, Arsenii Sagdeev, Géza Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11454 (`arXiv:2404.11454v2`, updated 2026-02-03); DOI: https://doi.org/10.5070/C65465673; *Combinatorial Theory*, Vol. 5, No. 4, #7 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate claims, lemmas, propositions, theorems, and corollaries compiled in `geher_sagdeev_toth_canonical_theorems_in_geometric_ramsey_theory.tex` (`arXiv:2404.11454v2`) are formalized unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero conditional conjecture hypotheses.

Every declaration for this paper resides in `namespace Papers.arxiv_2404_11454` and is built on shared paper-independent definitions and theorems in `Mathlib` and `PaperLib/`. Open problems, historical commentary, and unproved quantitative remarks posed in Section 4 — such as the unproved upper bounds $\exp_2^{2m-1}(O(m))$, $\exp_2^4(O(m))$, $n(2) \le 1001$, and $O(b/a)$ for max-norm rectangles — are outside the theorem scope.

## Formalization Notes

None. All compiled mathematical definitions, intermediate claims, lemmas, propositions, theorems, and corollaries in Panna Gehér, Arsenii Sagdeev, and Géza Tóth, *Canonical theorems in geometric Ramsey theory* (`arXiv:2404.11454v2`, DOI `10.5070/C65465673`) hold as stated and are formalized without modification to the mathematical claims.

## Module Map

### Supporting `PaperLib/` Modules

- `PaperLib.Combinatorics.Ramsey.TrailingParamWord`: trailing parameter words and Graham–Rothschild trailing-parameter theorem (`TrailingParamWord`, `TrailingParamWord.exists_mono_in_high_dimension`).
- `PaperLib.Combinatorics.Ramsey.CanonicalHalesJewett`: multidimensional Hales–Jewett theorem, equivalence colorings (`equivColoring`), canonical combinatorial subspaces (`Subspace.IsCanonical`), and the Prömel–Voigt canonical Hales–Jewett theorem (`Subspace.exists_canonical_equivColoring_in_high_dimension`).
- `PaperLib.Geometry.Euclidean.GeometricRamsey`: metric and canonical Ramsey arrows (`Metric.IsIsometricCopy`, `Metric.IsMonoSet`, `Metric.IsRainbowSet`, `Metric.HasRamseyArrow`, `Metric.HasBoundedCanonicalRamsey`, `Metric.HasCanonicalRamseyArrow`, `Metric.HasCanonicalRamsey`), Euclidean hypercubes `I^m(a)` (`EuclideanSpace.hypercubeSet`) and regular simplices `S_m(a)` (`EuclideanSpace.simplexSet`), and two-color Ramsey theorems for equilateral, acute, and right triangles in $\mathbb{R}^3$.
- `PaperLib.Geometry.Euclidean.RotationTransitivity`: skew lines in $\mathbb{R}^3$ (`EuclideanGeometry.IsLine3D`, `EuclideanGeometry.AreSkewLines`), line rotation subgroups (`EuclideanGeometry.lineRotationSubgroup`), and the orbit dichotomy `EuclideanGeometry.eq_empty_or_univ_of_rotation_invariant_skew`.
- `PaperLib.Geometry.Euclidean.TriangleRamsey`: Theorem 8 of `[EGMRSS1]` (`EuclideanSpace.triangle_twoColorRamsey_finThree`, `EuclideanSpace.affineTriangle_twoColorRamsey_finThree`) proving $\mathbb{R}^3 \xrightarrow{2} T$ for every non-collinear triangle $T$.

### Paper Modules (`Papers/arxiv_2404_11454/`)

- `Papers/arxiv_2404_11454.lean`: root umbrella importing all five modules.
- [`Papers/arxiv_2404_11454/Triangles.lean`](Papers/arxiv_2404_11454/Triangles.lean): Section 2.1 — good pairs (`IsGoodPair`), simplex extensions (`IsExtension`), Claim 1 (`isGoodPair_of_isExtension`), Claim 2 (`exists_extension_of_isGoodPair`, `exists_extension_and_skew`), Lemma 1 (`skew_rotation_invariant_eq_empty_or_univ`), Theorem 6 (`[EGMRSS1]` Theorem 8), Theorem 2 (`acuteTriangle_canonical_ramsey_finThree`, `acuteTriangle_canonical_ramsey_finThree_of_dim`), and Cheng–Xu Theorem 1 Part 1 (`acuteTriangle_canonical_ramsey_exists_dim`).
- [`Papers/arxiv_2404_11454/RightTriangles.lean`](Papers/arxiv_2404_11454/RightTriangles.lean): Section 1 — Cheng–Xu Theorem 1 Part 2 (`rightTriangle_canonical_ramsey_finThree`, `rightTriangle_canonical_ramsey_finThree_of_inner`, `rightTriangle_canonical_ramsey_finThree_of_dim`, `rightTriangle_canonical_ramsey_finThree_of_dim_inner`, and the 3–4–5 right-triangle witness).
- [`Papers/arxiv_2404_11454/Hypercubes.lean`](Papers/arxiv_2404_11454/Hypercubes.lean): Section 2.2 — iterated Euclidean products (`iteratedProdDim`, `iteratedProdSet`), Proposition 3 (`simplexProd_ramseyArrow`, `hypercube_ramseyArrow_two`), Proposition 2 (`simplexPower_canonicalRamseyArrow_step`, `hypercube_canonicalRamseyArrow_base`), Proposition 1 (`hypercube_asymmetric_canonical_ramsey`), Theorem 4 (`hypercube_canonical_ramsey`, `hypercube_canonical_ramsey_scaled`), and Cheng–Xu Theorem 3 (`unitSquare_canonical_ramsey`).
- [`Papers/arxiv_2404_11454/MaxNorm.lean`](Papers/arxiv_2404_11454/MaxNorm.lean): Section 3 — Multidimensional Hales–Jewett (Theorem 7: `multidimensional_halesJewett`), Canonical Hales–Jewett (Theorem 8: `canonical_halesJewett`, `canonical_halesJewett_isCanonical`), refined grid gap construction in Equation (1) (`exists_denseGrid_with_gap`), and Theorem 5 (`maxNorm_canonical_ramsey`, `canonical_ramsey_piLp_top_univ`), plus the Figure 2 grid witness.
- [`Papers/arxiv_2404_11454/ConcludingRemarks.lean`](Papers/arxiv_2404_11454/ConcludingRemarks.lean): Section 4 — canonical Ramsey types 1–3 (`CanonicalRamseyType`, `canonicalRamseyType_trichotomy`), dimension/color monotonicity, Ramsey sets (`not_typeOne_of_ramseySet`), rational-aspect rectangles (`rationalAspectRectangle_canonical_ramsey`, `rationalAspectRectangle_typeTwo`), spherical 3-coloring obstruction for $l_4$ (`not_hasBoundedCanonicalRamsey_unitAPFour_three`, `unitAPFour_typeOne`), tightness of Theorem 2 (`not_equilateralTriangle_canonical_ramsey_finTwo`), and the Manhattan ($\ell_1$) canonical Ramsey theorem for finite rational sets (`manhattan_rational_canonical_ramsey`).

## Result Correspondence

| Source Reference | Lean Declaration (`Papers.arxiv_2404_11454`) |
| :--- | :--- |
| Theorem 1 (Cheng–Xu, acute triangles) | `acuteTriangle_canonical_ramsey_exists_dim` |
| Theorem 1 (Cheng–Xu, right triangles) | `rightTriangle_canonical_ramsey_finThree`, `rightTriangle_canonical_ramsey_finThree_of_dim` |
| Theorem 2 (acute triangles in $\mathbb{R}^3$) | `acuteTriangle_canonical_ramsey_finThree`, `acuteTriangle_canonical_ramsey_finThree_of_dim` |
| Theorem 3 (Cheng–Xu, unit square $I^2$) | `unitSquare_canonical_ramsey` |
| Theorem 4 (hypercubes $I^m$) | `hypercube_canonical_ramsey`, `hypercube_canonical_ramsey_scaled` |
| Theorem 5 (max-norm $\mathbb{R}_\infty^n$) | `maxNorm_canonical_ramsey`, `canonical_ramsey_piLp_top_univ` |
| Claim 1 (good-pair extension) | `isGoodPair_of_isExtension` |
| Claim 2 (existence of extension, Figure 1) | `exists_extension_of_isGoodPair`, `exists_extension_and_skew` |
| Lemma 1 (skew-line rotations) | `skew_rotation_invariant_eq_empty_or_univ` |
| Theorem 6 (Theorem 8 in `[EGMRSS1]`) | `egmrss_triangle_twoColorRamsey_finThree`, `egmrss_affineTriangle_twoColorRamsey_finThree` |
| Proposition 1 | `hypercube_asymmetric_canonical_ramsey` |
| Proposition 2 | `simplexPower_canonicalRamseyArrow_step`, `hypercube_canonicalRamseyArrow_base` |
| Proposition 3 | `simplexProd_ramseyArrow`, `hypercube_ramseyArrow_two` |
| Theorem 7 (Multidimensional Hales–Jewett) | `multidimensional_halesJewett` |
| Theorem 8 (Canonical Hales–Jewett) | `canonical_halesJewett`, `canonical_halesJewett_isCanonical` |
| Equation (1) & Figure 2 (refined grid gap construction) | `exists_denseGrid_with_gap`, `exists_eq_small_figure_witness` |
| Section 4 & Figure 3 (canonical types trichotomy & monotonicity) | `canonicalRamseyType_trichotomy`, `hasBoundedCanonicalRamsey_mono_succ_dim`, `hasBoundedCanonicalRamsey_mono_pred_colors`, `not_typeOne_of_ramseySet` |
| Section 4 (rational-aspect rectangles) | `rationalAspectRectangle_canonical_ramsey`, `rationalAspectRectangle_typeTwo` |
| Section 4 ($l_4$ is of type 1) | `not_hasBoundedCanonicalRamsey_unitAPFour_three`, `unitAPFour_typeOne` |
| Section 4 (Theorem 2 tightness in $\mathbb{R}^2$) | `not_hasBoundedCanonicalRamsey_equilateral_finTwo_two`, `not_equilateralTriangle_canonical_ramsey_finTwo` |
| Section 4 (Manhattan $\ell_1$ corollary) | `manhattan_rational_canonical_ramsey`, `manhattan_rational_canonical_ramsey_elim` |
