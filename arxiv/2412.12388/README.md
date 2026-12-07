# Spherical Quadrilateral with Three Right Angles and Its Application for Diameter of Extreme Points of a Convex Body

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Marek Lassak's paper `arXiv:2412.12388` (dated `2025-06-26`).

## Formalization Notes

1. **Section 2, Proposition Part III proof (`SphericalQuadrilateralJUNE25h++.TEX`, line 195; `arXiv:2412.12388`, dated `2025-06-26`)**:
   - *Source claim*: During the proof of Part III, after establishing that $|tl|$ increases as $l$ moves from $h$ to $t'$ along the closed arc $ht'$, the text writes *"Hence $|tl| > |th|$."* for $l \in ht'$.
   - *Statement discrepancy*: Because the arc $ht'$ includes its endpoint $l = h$, equality $|tl| = |th|$ holds when $l = h$ (and when $t = g$, $t' = h$ so $ht' = \{h\}$). The Part III conclusion $|tl| \ge 2\varphi(\delta)$ remains true, and follows from the non-strict monotonicity bound $|tl| \ge |th|$ combined with Part I ($|th| \ge 2\varphi(\delta)$).
   - *Formalization*: `Papers.arxiv_2412_12388.lune_prop_part_III_strict_gt_counterexample` (in `LuneProposition.lean`) constructs an explicit spherical lune of thickness $2\pi / 3 \in (\pi / 2, \pi)$ with $t \in rs$, $t \ne g$, $t' \ne h$, and $l = h \in ht'$ violating $|tl| > |th|$; `lune_prop_part_III` and `lune_prop_part_III_arc` prove the sharp non-strict inequality `Metric.sphericalDist t L.centerH_arc ≤ Metric.sphericalDist t l` and the intended bound `2 * phi L.thickness ≤ Metric.sphericalDist t l`.

## Source & Attribution

- **Title**: *Spherical quadrilateral with three right angles and its application for diameter of extreme points of a convex body*
- **Author(s)**: Marek Lassak
- **Copyright**: Copyright © 2025 Marek Lassak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.12388 (`arXiv:2412.12388v3`, dated `2025-06-26`); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalizable definitions, lemmas, propositions, claims, theorems, corollaries, and sharpness constructions from Sections 1–5 of `arXiv:2412.12388` (dated `2025-06-26`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Section 5's closing remark regarding an expected higher-dimensional generalization on $S^n$ is an unproved informal expectation rather than a theorem and is omitted.
- A proof-step strict-inequality discrepancy in Section 2 (`Proposition` Part III, line 195 of the compiled `.tex`) is documented with a counterexample and sharp non-strict repair in `## Formalization Notes`.
- Objects are modeled directly on the canonical Euclidean unit sphere $S^2 = \mathrm{Metric.sphere}\;(0 : \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;3))\;1$, using `Metric.sphericalDist`, `Metric.closedSphericalCap`, `Metric.closedHemisphere`, `Metric.openHemisphere`, `TauCeti.sphereEquator`, `Metric.slerp`, and `InnerProductGeometry.IsSphericalLambertQuad`.

## Source Correspondence

| Source (`arXiv:2412.12388`, `2025-06-26`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 (definitions & foundational properties) | `Defs.lean` | `S2`, `existsUnique_sphereEquator_of_ne_of_ne_neg`, `closedSphericalCap_cos_eq_sphericalDist`, `sphericalArc`, `sphericalOpenArc`, `IsSphericalConvex`, `IsSphericalConvexBody`, `sphericalExtremePoints`, `sphericalExtremePoints_nonempty_of_isSphericalConvexBody`, `sphericalDiam`, `SphericalLune`, `SphericalLune.symm`, `IsConvexSphericalQuad`, `isConvexSphericalQuad_iff_exists_inter_sphericalOpenArc`, `phi` |
| Section 2, Lemma 1 | `Lunes.lean` | `cos_eq_of_phi`, `cos_two_mul_phi`, `strictMonoOn_phi`, `injOn_phi`, `image_phi_Ioo` |
| Section 2, Lemma 2 | `Lunes.lean` | `sphericalDist_ge_min_of_mem_sphericalArc_lune`, `sphericalDist_ge_min_of_mem_sphericalArc_lune_symm` |
| Section 2, Proposition (Parts I–III) & Claim | `LuneProposition.lean` | `luneOrthProj`, `lune_prop_parts_I_II_and_claim`, `two_mul_phi_le_self`, `lune_prop_part_III`, `lune_prop_part_III_arc`, `lune_prop_part_III_strict_gt_counterexample` |
| Section 3, Theorem 1 | `LambertQuad.lean` | `convexSphericalQuad_rightAngles_sides_in_Ioo`, `sphericalLambertQuad_trig_relations`, `isConvexSphericalQuad_sphericalLambertModel`, `exists_convexSphericalQuad_rightAngles` |
| Section 4, Theorem 2 | `SupportingLune.lean`, `MainTheorem.lean` | `diam_attained_of_isSphericalConvexBody`, `sphericalDiam_mem_Ioo_of_isSphericalConvexBody`, `diam_pair_mem_frontier_of_isSphericalConvexBody`, `exists_supportingLune_of_diam_pair`, `diam_sphericalExtremePoints_ge` |
| Section 4, Sharpness of Theorem 2 | `TriangleBounds.lean`, `Sharpness.lean` | `sphericalEquilateralTriangle`, `isSphericalConvexBody_sphericalEquilateralTriangle`, `sphericalDiam_sphericalEquilateralTriangle`, `sphericalExtremePoints_sphericalEquilateralTriangle`, `sphericalDiam_extremePoints_sphericalEquilateralTriangle`, `theorem2_sharpness` |
| Section 5, Corollary & Sharpness | `Corollary.lean` | `phi_gt_div_three`, `corollary_diam_sphericalExtremePoints_gt`, `tendsto_diam_ratio_sphericalEquilateralTriangle`, `corollary_sharpness` |
