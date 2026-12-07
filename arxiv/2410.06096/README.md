# Stability of Reverse Isoperimetric Inequalities in the Plane: Area, Cheeger, and Inradius (`arXiv:2410.06096`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Kostiantyn Drach and Kateryna Tatarko,
> *Stability of reverse isoperimetric inequalities in the plane: Area, Cheeger, and inradius*,
> `arXiv:2410.06096v2` (https://arxiv.org/abs/2410.06096),
> *Bulletin of the London Mathematical Society*, DOI: https://doi.org/10.1112/blms.70292.

All main theorems, corollaries, propositions, lemmas, claims, remarks, and optimality bounds of the
paper are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with one minor Euclidean statement specialization ($C = 0$) in an auxiliary cited
lemma in Section 4.3 documented below under `## Formalization Notes`.

## Source & Attribution

- **Title**: *Stability of reverse isoperimetric inequalities in the plane: Area, Cheeger, and inradius*
- **Author(s)**: Kostiantyn Drach, Kateryna Tatarko
- **Copyright**: Copyright © 2026 Kostiantyn Drach, Kateryna Tatarko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06096 (`arXiv:2410.06096v2`); DOI: https://doi.org/10.1112/blms.70292; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

### Paper Modules (`Papers.arxiv_2410_06096`)

All paper-specific definitions and proofs live inside `namespace Papers.arxiv_2410_06096` and are
re-exported through `Papers/arxiv_2410_06096.lean`:

- `Papers/arxiv_2410_06096/Defs.lean`: Lens profile functions $\mathcal{F}, \mathcal{G}$, lens
  isoperimetric and inradius quotients $\mathcal{I}(K), \mathrm{in}(K)$, isometry and
  positive-scaling equivariance, Blaschke volume/perimeter bounds, Minkowski characterization of
  Hausdorff distance, Lemma 4.1 (Hausdorff distance from pieces), Lemma 4.2 (proximity of lenses),
  and the large-inradius stability case $r \ge 1 - \sqrt{\varepsilon'}$.
- `Papers/arxiv_2410_06096/ExponentOptimality.lean`: Constant-width remark ($w$-constant-width
  implies $1/w$-convex), Proposition 2.1 and the $\mathbb{R}^3$ non-concavity counterexample, the
  quantitative area-to-inradius reduction for Theorem A (lens ratio bound, triangle estimate,
  quadratic bound), and Section 2.3 showing via the shrunk disk family
  $K_0 = \overline{B}(0, 1 - \delta)$ that any universal stability exponent $\alpha$ satisfies
  $\alpha \le 1/2$.
- `Papers/arxiv_2410_06096/CheegerReduction.lean`: Classical planar Cheeger inequality, lens
  Cheeger profile $\mathcal{H}$ and quotient $\mathrm{Ch}(K)$, Kawohl–Lachand-Robert
  characterization (Theorem 3.1), the reverse Cheeger inequality and lens rigidity (Section 3.1),
  and the two-regime universal upper bound on $t_L |\partial L| / |L|$ reducing Cheeger stability
  to Theorem C (Section 3.2).
- `Papers/arxiv_2410_06096/TouchingArcCalculus.lean`: Explicit arc-to-projection ratio $H(\varphi)$,
  monotonicity and convexity of $H$ on $[0, \pi/2]$, explicit constants $C(r), D(r), \tilde{C}(r),
  \tilde{D}(r)$, the small/big angle dichotomy (Section 4.2), the exact four-big-angles count, and
  radial Lipschitz estimates.
- `Papers/arxiv_2410_06096/TouchingPolygon.lean`: Touching $1$-convex polygons
  (`IsTouchingOneConvexPolygon`), curvilinear sector decompositions $\Omega_i, \tilde{\Omega}_j$,
  the Section 4.2 rotation Claim 4.3 (`curvilinear_sector_rotation_claim`), and conditional
  Theorem C under the touching assumption (Section 4.2).
- `Papers/arxiv_2410_06096/PolygonPruning.lean`: Section 4.3 disk-pruning construction
  $K \subset \tilde{K}$, the sharp $C = 0$ planar Burago–Zalgaller chord-arc excess bound
  (`burago_zalgaller_planar_arc_excess`), the stadium-isosceles counterexample showing no $C > 0$
  exists in $\mathbb{R}^2$ (`planar_stadium_isosceles_counterexample`,
  `not_burago_zalgaller_pos_const_planar`), and the Hausdorff distance estimate between $K$ and
  $\tilde{K}$.
- `Papers/arxiv_2410_06096/MainTheorems.lean`: One-to-one source recalls, polygon-to-body
  approximation and scaling to arbitrary $\lambda > 0$, full proofs of Theorems A, B, C and the
  Corollary of Theorem A, and the joint non-vacuity witness on the shrunk disk
  (`main_stability_theorems_witness`).

### Reusable Library Modules (`PaperLib/Geometry/Convex/InnerParallel/`)

General, paper-independent Euclidean convex-geometry results developed for this formalization reside
under `PaperLib/Geometry/Convex/InnerParallel/`:

- `Basic.lean`: Inner parallel bodies $A_t$, algebraic/inclusion properties, and coarea formula.
- `PlanarSteiner.lean`: Planar Cauchy perimeter, Steiner perimeter and area formulas, concavity of
  $t \mapsto \mathcal{H}^1(\partial A_t)$, convexity of $t \mapsto \mathrm{vol}_2(A_t)$, and
  Bonnesen's planar inequality.
- `LambdaConvexBody.lean`, `LambdaLens.lean`: $\lambda$-convex bodies, $\lambda$-polytopes, and
  $\lambda$-lenses with exact inradius, perimeter, and volume formulas.
- `ReverseInradius.lean`, `ReverseIsoperimetric.lean`, `PlanarComparison.lean`: Reverse inradius
  and reverse isoperimetric inequalities with lens rigidity, polytope Hausdorff approximation, and
  inner-parallel perimeter comparison.
- `PlanarCheeger.lean`: Planar Cheeger constant, Kawohl–Lachand-Robert characterization, and
  classical Cheeger inequality.
- `ConvexCap.lean`, `BallPolytopeArc.lean`: Nested planar convex caps, chord-arc excess bounds,
  and planar unit-disk polytope arc geometry.

## Statement Correspondence

| Source Reference (`Stability_Lambda_convex_final.tex`) | Lean 4 Declaration (`Papers.arxiv_2410_06096`) |
| --- | --- |
| Reverse Isoperimetric Inequality (L251–257) | `reverse_isoperimetric_inequality` |
| Theorem A (L261–275) | `theorem_A_stability_reverse_isoperimetric` |
| Corollary 1.1 (Corollary of Theorem A, L285–290) | `corollary_reverse_isoperimetric_stability` |
| Classical Cheeger inequality (L299–303) | `classical_planar_cheeger_inequality` |
| Theorem B in compiled order (source label `Thm:C`, L311–328) | `theorem_C_reverse_cheeger_and_stability` |
| Remark on constant-width bodies (L330–332) | `isLambdaConvexBody_of_hasConstantWidth` |
| Reverse Inradius Inequality (L344–348) | `reverse_inradius_quotient_ge_one` |
| Theorem C in compiled order (source label `Thm:B`, L350–363) | `theorem_B_stability_reverse_inradius` |
| Proposition 2.1 (L388–402) | `innerParallel_frontier_antitone_and_concave` |
| Remark on non-concavity in $\mathbb{R}^3$ (L404) | `not_concaveOn_innerParallel_frontier_fin_three` |
| Section 2.3 exponent optimality $\alpha \le 1/2$ (L468–491) | `stability_exponent_le_one_half` |
| Theorem 3.1 (L500–504) | `kawohl_lachand_robert_cheeger_formula` |
| Lemma 4.1 (L664–671) | `hausdorffDist_decomposition_into_pieces` |
| Lemma 4.2 (L675–703) | `lemma_proximity_of_lenses` |
| Claim 4.3 (Section 4.2, L891–896) | `curvilinear_sector_claim` |
| Lemma 4.4 (L957–963; $C = 0$ repair + $C > 0$ counterexample) | `lemma_burago_zalgaller_planar_repaired`, `not_burago_zalgaller_pos_const_planar` |
| Joint non-vacuity witness | `main_stability_theorems_witness` |

## Formalization Notes

### 1. Section 4.3, Lemma 4.4 (source label `Lem:BZ`, `Stability_Lambda_convex_final.tex:957-963`, `arXiv:2410.06096v2`): Euclidean Specialization $C = 0$

- **Compiled statement**: For a convex body $\Omega \subset \mathbb{R}^2$, a boundary arc
  $\gamma \subset \partial \Omega$ connecting $x, y \in \partial \Omega$ of integral curvature at
  most $\pi$, and a rectifiable arc $\gamma' \subset \mathbb{R}^2 \setminus \mathrm{int}(\Omega)$
  connecting $x$ and $y$ (otherwise disjoint from $\partial \Omega$) such that $\gamma' \cup [x, y]$
  bounds a convex domain, Lemma 4.4 states that there exists a constant $C > 0$ such that
  $$
    \lvert \gamma' \rvert^2 \ge \lvert \gamma \rvert^2 \bigl(1 + C \, d_{\mathcal{H}}(\gamma', \gamma)^2\bigr)
      + 4 \, d_{\mathcal{H}}(\gamma', \gamma)^2.
  $$
- **Mathematical context**: In Yu. D. Burago and V. A. Zalgaller, *"Convex sets in Riemannian spaces
  of non-negative curvature"*, Uspekhi Mat. Nauk **32** (1977), no. 3, Section 6.7.2, the factor
  $1 + C \, d_{\mathcal{H}}(\gamma', \gamma)^2$ comes from a strictly positive lower sectional
  curvature bound $K > 0$ of the ambient surface. In the Euclidean plane $\mathbb{R}^2$ ($K = 0$),
  the corresponding coefficient is $C = 0$, and the sharp inequality is
  $\lvert \gamma' \rvert^2 \ge \lvert \gamma \rvert^2 + 4 \, d_{\mathcal{H}}(\gamma', \gamma)^2$.
  Immediately after Lemma 4.4 (`Stability_Lambda_convex_final.tex:965-968`), the proof drops the
  $C \, \lvert \gamma \rvert^2 d_{\mathcal{H}}(\gamma', \gamma)^2$ term and uses only the sharp
  $C = 0$ bound $d_{\mathcal{H}}(\gamma', \gamma) \le \frac{1}{2}\sqrt{\lvert \gamma' \rvert^2 - \lvert \gamma \rvert^2}$,
  so Section 4.3 and Theorem C (source label `Thm:B`) are completely unaffected.
- **Counterexample to $C > 0$**: Let
  $\Omega = [(0, -\tfrac{1}{2}), (1, -\tfrac{1}{2})] + \overline{B}(0, \tfrac{1}{2}) \subset \mathbb{R}^2$
  be the planar $C^{1,1}$ stadium body, let $x = (0, 0), y = (1, 0) \in \partial \Omega$, let
  $\gamma = [x, y] \subset \partial \Omega$ be the flat top boundary segment (integral curvature
  identically $0 \le \pi$), and for any $h \in (0, \tfrac{1}{2}]$ let $\gamma'$ be the two-segment
  roof of the isosceles triangle $D' = \mathrm{conv}\{x, y, (\tfrac{1}{2}, h)\}$. Then
  $\gamma' \subset \mathbb{R}^2 \setminus \mathrm{int}(\Omega)$,
  $\gamma' \cap \partial \Omega = \{x, y\}$, $\gamma' \cup [x, y] = \partial D'$,
  $\lvert \gamma \rvert = 1$, $\lvert \gamma' \rvert = \sqrt{1 + 4 h^2}$, and
  $d_{\mathcal{H}}(\gamma', \gamma) = h > 0$, so
  $\lvert \gamma' \rvert^2 = \lvert \gamma \rvert^2 + 4 \, d_{\mathcal{H}}(\gamma', \gamma)^2$
  holds with exact equality and no constant $C > 0$ satisfies the stated inequality (verified under
  standard Lean axioms in `Papers.arxiv_2410_06096.planar_stadium_isosceles_counterexample` and
  `Papers.arxiv_2410_06096.not_burago_zalgaller_pos_const_planar`).
- **Sharp formalization**: Formalized with $C = 0$ as
  `Papers.arxiv_2410_06096.burago_zalgaller_planar_arc_excess` and recalled as
  `Papers.arxiv_2410_06096.lemma_burago_zalgaller_planar_repaired`, yielding
  `Papers.arxiv_2410_06096.planar_arc_hausdorffDist_le_pi_sqrt_two` and the full proof of
  Theorem C (source label `Thm:B`).
