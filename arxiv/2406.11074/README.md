# Cusps of Caustics by Reflection in Ellipses (`arXiv:2406.11074`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record four localized discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2406.11074`, Bor, Spivakovsky, and Tabachnikov,
*Cusps of caustics by reflection in ellipses*, DOI `https://doi.org/10.1112/jlms.70033`). All
references are to compiled text preceding `\end{document}` (line 1048). Each item includes a
compiling Lean 4 counterexample on genuine carriers satisfying all standing assumptions of the
paper, together with the corresponding repaired formal statement.

---

### 1. Confocal ellipse parameter range in Section 3, Case 1

- **Source location**: `main.tex` (`arXiv:2406.11074`), Section 3,
  Case 1, line 462.
- **Printed statement**: "Let $E = C_{\lambda_0}$, $b^2 < \lambda_0 < a^2$, be the confocal
  ellipse passing through $O$".
- **Note**: Under the paper's own confocal family convention in Section 2.1 (lines 319–323),
  $$C_\lambda : \frac{x^2}{a^2 - \lambda} + \frac{y^2}{b^2 - \lambda} = 1,$$
  $C_\lambda$ is an interior confocal ellipse for $0 < \lambda < b^2$, whereas $b^2 < \lambda < a^2$
  parametrizes the confocal hyperbolas (unbounded curves). Thus the inequality in Case 1 is a typo
  giving the hyperbolic parameter interval rather than the elliptic one.
- **Lean counterexample**: `Papers.arxiv_2406_11074.erratum_case1_lam_range` in
  `Papers/arxiv_2406_11074/EllipseCaustic.lean` proves on the $(5, 3)$ ellipse with non-focal
  interior point $O = (2, 1)$ that $0 < \lambda_E(O) < 3^2$ (hence $\neg (3^2 < \lambda_E(O))$),
  that $C_{21}$ (with $3^2 < 21 < 5^2$) passes through $(4, 6) \notin \mathcal{E}_{5, 3}$, and that
  every $C_\lambda$ with $b^2 < \lambda < a^2$ contains points of arbitrarily large norm.
- **Amended formalization**: `case_one_two_confocal_inflection` (`EllipseCausticCases.lean`) and
  `theorem_one_ellipse_caustic_cusps` (`EllipseCaustic.lean`) use the exact elliptic range
  $0 < \lambda_E(O) < b^2$ (with boundary $\lambda_E(O) = b^2$ on the focal segment) and the
  hyperbolic range $b^2 < \lambda_H(O) < a^2$.

---

### 2. Pencil equation for $O = (a, 0)$ in Section 4.3

- **Source location**: `main.tex` (`arXiv:2406.11074`), Section 4.3,
  line 771.
- **Printed statement**: "Suppose, without loss of generality, that $O = (a, 0)$, $a > 0$, hence
  $\gamma$ is given by $p = a\cos\alpha$, and the inflection points of $T^n(\gamma)$ are
  $T^n(r_0)$, where $r_0 = (0, 0), (\pi, 0)$ or $\pm(\pi/2, a)$."
- **Note**: By Lemma `\ref{lemma:pencil}` (`\eqref{eq:line}`, line 616), the pencil of rays
  through $(a, b)$ is $p(\alpha) = a\sin\alpha - b\cos\alpha$. Substituting $b = 0$ gives
  $p(\alpha) = a\sin\alpha$, not $p(\alpha) = a\cos\alpha$. The subsequent 3-jet computations in
  Section 4.3 (lines 775 and 823) indeed use $p(\alpha) = a\sin\alpha$, which passes through the
  stated points $(0, 0)$, $(\pi, 0)$, and $\pm(\pi/2, a)$.
- **Lean counterexample**: `Papers.arxiv_2406_11074.erratum_sec43_pencil_cos_vs_sin` in
  `Papers/arxiv_2406_11074/CircleCaustic.lean` shows for $O = (1/2, 0)$ inside the unit circle that
  the ray $(0, (1/2)\cos 0) = (0, 1/2)$ is not incident to $O$, whereas the pencil curve
  `Dynamics.rayPencilCurve O` satisfies $p(\alpha) = (1/2)\sin\alpha$, passes through $(0, 0)$
  incident to $O$, and differs from $(1/2)\cos 0$ at $\alpha = 0$.
- **Amended formalization**: `lemma_pencil_rayPencilCurve` (`CircleCaustic.lean`),
  `pencilSupport_zero_left` (`CircleTwistAlgebra.lean`), and the Section 4.3 non-degeneracy proofs
  (`isOrdinaryInflectionPoint_circleCausticRay_iff`, `theorem_two_circle_caustic_cusps`) use
  $p(\alpha) = a\sin\alpha$ consistently throughout.

---

### 3. Focus stationarity and interior poles in the major-axis Proposition (Section 5.2)

- **Source location**: `main.tex` (`arXiv:2406.11074`), Section 5.2,
  first Proposition, lines 883–896.
- **Printed statement**: For any $O = (x_0, 0)$ with $|x_0| < a$, the proposition asserts
  $O_n = (-1)^n f^n(O)$, $O'_n = (-1)^{n+1} f^n(-O)$ with
  $f(x) = \frac{(a^2 + c^2)x - 2ac^2}{-2ax + a^2 + c^2}$, and (when $C$ is not a circle)
  $O_{2n} \to -F$, $O_{2n+1} \to F$, $O'_{2n} \to F$, $O'_{2n+1} \to -F$ as $n \to \infty$.
- **Note**: Two boundary behaviors inside $|x_0| < a$ are omitted from the statement:
  1. *Unstable focal fixed point*: the hypothesis $|x_0| < a$ permits $O = F = (c, 0)$ (and
     $O = -F = (-c, 0)$ for $O'_n$). Since $f(c) = c$, one has $O_{2n} = F$ and $O_{2n+1} = -F$ for
     all $n$ (consistent with Remark 2(c)), so $O_{2n}$ does not converge to $-F$.
  2. *Interior pole / cusp at infinity*: the denominator $-2ax + a^2 + c^2$ vanishes at
     $x = \frac{a^2 + c^2}{2a} \in (c, a)$, which lies strictly inside the interval $(-a, a)$
     (and similarly preimages of the pole under iterates of $f$ lie in $(-a, a)$). At these
     points the cusp lies at infinity in $\mathbb{RP}^1$, so the affine evaluation $f^n(x_0)$ is
     undefined and the dynamics must be formulated projectively on $\mathbb{RP}^1$.
- **Lean counterexamples**: In `Papers/arxiv_2406_11074/AxisCusps.lean`, on the $(5, 3)$ ellipse
  ($c = 4$):
  - `erratum_majorAxis_focus_not_tendsto` proves $|4| < 5$, `majorAxisCuspCoord 5 3 4 (2 * n) = 4`
    for all $n$, and $\neg \lim_{n \to \infty} O_{2n} = -4$.
  - `erratum_majorAxis_pole_in_interior` proves $|41/10| < 5$ while
    $-2 \cdot 5 \cdot (41/10) + (2 \cdot 5^2 - 3^2) = 0$, yielding the point at infinity
    `majorAxisCuspProj 5 3 (41 / 10) 1 1 = 0` with nonzero first coordinate.
- **Amended formalization**: `AxisCusps.lean` formulates the recurrence projectively via
  `majorAxisMatrix` and `majorAxisCuspProj` / `majorAxisCuspNegProj` (valid for all $x_0$ and all
  $n$), proves agreement with affine iterates away from poles, and establishes the limits
  `tendsto_majorAxisCuspCoord_even`, `tendsto_majorAxisCuspCoord_odd` under $0 < b < a$ and
  $x_0 \ne c$ (and `tendsto_majorAxisCuspNegCoord_even`, `tendsto_majorAxisCuspNegCoord_odd` under
  $0 < b < a$ and $x_0 \ne -c$), alongside the parabolic circular limit
  `tendsto_majorAxisCuspCoord_circle` for $b = a$.

---

### 4. Missing circular exception in the minor-axis Proposition (Section 5.2)

- **Source location**: `main.tex` (`arXiv:2406.11074`), Section 5.2,
  second Proposition, lines 925–939.
- **Printed statement**: Under the standing convention $0 < b \le a$ (Section 2.1, line 301), the
  minor-axis proposition asserts without a circular exception that
  $g(y) = \frac{y(c^2 - b^2) - 2bc^2}{2by + c^2 - b^2}$ is an elliptic Möbius transformation
  conjugate to a rotation by $4\theta$, where $c + ib = ae^{i\theta}$.
- **Note**: Unlike the major-axis proposition immediately preceding it (line 895), the
  circular case $b = a$ ($c = 0$) is not excluded. When $b = a$, $g$ simplifies to
  $g(y) = \frac{-b^2 y}{2by - b^2}$, which has the real fixed point $y = 0$ and is parabolic
  (not elliptic); moreover $c + ib = ib = ae^{i\pi/2}$ gives rotation angle $4\theta = 2\pi$
  (the identity rotation), whereas $g$ is not the identity map.
- **Lean counterexample**: `Papers.arxiv_2406_11074.erratum_minorAxis_circle_not_elliptic` in
  `Papers/arxiv_2406_11074/AxisCusps.lean` proves for $(a, b) = (1, 1)$ that
  `minorAxisMobius 1 1 0 = 0` with nonzero denominator, `minorAxisMobius 1 1 (1 / 4) = 1 / 2 ≠ 1 / 4`,
  while $e^{4i(\pi/2)} = 1$.
- **Amended formalization**: `minorAxisMobius_ne_self`, `minorAxisMatrix_no_real_eigenvalue`,
  `cayleyUnitCircle_minorAxisMatrix_mulVec`, and `cayleyUnitCircle_minorAxisMatrix_pow_mulVec`
  in `AxisCusps.lean` explicitly require $0 < b < a$ for ellipticity and conjugacy to rotation by
  $4\theta$.

## Source & Attribution

- **Title**: *Cusps of caustics by reflection in ellipses*
- **Author(s)**: Gil Bor, Mark Spivakovsky, Serge Tabachnikov
- **Copyright**: Copyright © 2024 Gil Bor, Mark Spivakovsky, Serge Tabachnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.11074 (`arXiv:2406.11074v1`); DOI: https://doi.org/10.1112/jlms.70033; Journal of the London Mathematical Society (Rank #54)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical statements and proofs in
`main.tex` (`arXiv:2406.11074`, published in *Journal of the London
Mathematical Society*, DOI `https://doi.org/10.1112/jlms.70033`).

All definitions, lemmas, propositions, and theorems in Sections 1–4 and Sections 5.1–5.2 are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external
axioms or `sorry`. Conjectures 1 and 2 from Section 1 are formalized as `Prop` predicates on
canonical carriers (`EuclideanGeometry.axisEllipse`, `EuclideanGeometry.affineEllipse`,
`TauCeti.SmoothStrictlyConvexDomain 2`, and the `PaperLib.Dynamics.Billiard.*` library).

**Scope boundary:** Sections 5.3–5.6 (external light source, caustic complexity, pseudo-integrable
billiards, and caustics by refraction) and brief narrative remarks in Section 1 / Section 5.1
comparing planar elliptic billiards to geodesic flows on triaxial ellipsoids and spherical or
hyperbolic conics contain qualitative observations, open problems, and figures without numbered
theorems or propositions in `main.tex`; accordingly, they are not formalized as proved theorems
beyond the 2D Liouville-metric and abstract integrable billiard framework in `ArnoldLiouville.lean`.

Four minor source discrepancies identified during formalization are documented with exact line
references, compiling Lean counterexamples, and amended statements in
`## Formalization Notes`.

## Section-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_2406_11074` and are re-exported by
[Papers/arxiv_2406_11074.lean](Papers/arxiv_2406_11074/).

| Paper section / result (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1, Conjecture 1 & Conjecture 2 | `EllipseConjectures.lean` | `HasExactFourOrdinaryCusps`, `ConjectureOne`, `theorem_two_hasExactFourOrdinaryCusps_circle`, `convexDomainBilliardMap`, `convexDomainCausticRay`, `ellipseSmoothDomain`, `ConjectureTwo`, `quarticOvalDomain`, `quarticOvalDomain_ne_affineEllipse` |
| Section 1 & Section 3, Theorem 1 & Remark 2(a)–(c) | `EllipseCaustic.lean` | `theorem_one_ellipse_caustic_cusps`, `remark_2a_axial_cusp_coords`, `remark_2c_focus_caustic`, `theorem_one_5_3_witness`, `theorem_one_majorAxis_witness`, `theorem_one_center_witness`, `erratum_case1_lam_range` |
| Section 1 & Section 4, Theorem 2 & Lemmas 4–5 | `CircleCaustic.lean`, `CircleTwistAlgebra.lean` | `lemma_pencil_rayPencilCurve`, `lemma_pencil_polar`, `lemma_inf3_twistMap`, `circleCausticRay`, `isInflectionPoint_circleCausticRay_iff`, `isOrdinaryInflectionPoint_circleCausticRay_iff`, `isProjectiveOrdinaryCuspAt_circleCaustic_iff`, `circleCaustic_cusp_locations`, `theorem_two_circle_caustic_cusps`, `circleCaustic_cusp_at_infinity_witness`, `erratum_sec43_pencil_cos_vs_sin` |
| Section 2.1, Proposition 1 & Remarks 3–4 | `ArnoldLiouville.lean` | `prop_int_invariant_form`, `prop_int_unique_up_to_const`, `prop_int_local_translation`, `remark_ind_table_independence`, `remark_hyp_two_component_translation`, `hasMatchingTwoJetVia_of_leafShift_chart`, `iterate_hasMatchingTwoJetVia` |
| Section 3, Cases 1–2 | `EllipseCausticCases.lean` | `ellipseCausticRay`, `prop_int_ellipseBilliard`, `lemma_tang_ellipse`, `lemma_tang_hyperbola`, `lemma_inf_step`, `case_one_two_confocal_inflection` |
| Section 3, Case 3 & axial projective bridges | `EllipseAxialCases.lean` | `iterate_ellipseBilliardMap_add_int_mul_pi`, `lemma_rho_reflection`, `case_three_axis_inflection`, `causticProj_ellipseCausticRay_zero`, `causticProj_ellipseCausticRay_pi`, `causticProj_ellipseCausticRay_pi_div_two`, `causticProj_ellipseCausticRay_neg_pi_div_two` |
| Section 5.1, Liouville billiards | `ArnoldLiouville.lean` | `IsLiouvilleMetric2D`, `sec_lio_integrable_inflection_preservation` |
| Section 5.2, Mirror equation & major/minor axis Propositions | `AxisCusps.lean` | `mirror_equation_iff`, `majorAxisMobius`, `majorAxisCuspProj`, `majorAxisCuspCoord`, `tendsto_majorAxisCuspCoord_even`, `tendsto_majorAxisCuspCoord_odd`, `tendsto_majorAxisCuspCoord_circle`, `minorAxisMobius`, `minorAxisCuspProj`, `cayleyUnitCircle_minorAxisMatrix_pow_mulVec`, `erratum_majorAxis_focus_not_tendsto`, `erratum_majorAxis_pole_in_interior`, `erratum_minorAxis_circle_not_elliptic` |

## Shared Mathematical Infrastructure

The formalization builds on `Mathlib`, `TauCeti` (`TauCeti.SmoothStrictlyConvexDomain`), and the
following paper-independent `PaperLib` modules:

- `PaperLib.Geometry.Euclidean.Ellipse` (`axisEllipse`, `axisEllipseBoundary`, `affineEllipse`)
- `PaperLib.Geometry.Euclidean.ProjectiveConic` (`IsOnConic`, `IsTangentToConic`, `affineToProj`)
- `PaperLib.Dynamics.Billiard.BoundaryImpact` (`firstImpactTime`, `firstImpactPoint`)
- `PaperLib.Dynamics.Billiard.ConfocalEllipse` (confocal conic pencil and ellipse billiard phase space)
- `PaperLib.Dynamics.Billiard.ConfocalBilliardMap` (elliptic billiard map, analyticity, area preservation, and focal reflection)
- `PaperLib.Dynamics.Billiard.OrientedLineCaustic` (oriented-line coordinates, ray pencils, envelopes/caustics, Wronskian, and inflection points)
- `PaperLib.Dynamics.Billiard.OrdinaryCusp` (affine and projective ordinary cusps and duality with ordinary inflection points)
- `PaperLib.Dynamics.Billiard.IntegrableFoliation` (planar symplectic maps, Hamiltonian vector fields, leaf 1-forms, and 2-jet matching)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2406_11074'
lake exe axioms --module 'Papers.arxiv_2406_11074'
```
