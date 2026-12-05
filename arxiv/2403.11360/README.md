# On the Area of Ordinary Hyperbolic Reduced Polygons (`arXiv:2403.11360v1`)

Lean 4 formalization of Ádám Sagmeister's preprint *On the area of ordinary hyperbolic reduced polygons* (`arXiv:2403.11360v1`, `math.MG`).

> **Scope note (Theorem 3.1 upper bound refuted)**: All sound definitions and theorems of the paper—including the strict lower bound $w < \mathrm{diam}(P)$ of Theorem 3.1, Lemmas 3.2–3.3, Theorems 4.1–4.2, Corollary 4.3, and the Introduction Theorem—are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). The upper diameter inequality claimed in Theorem 3.1 (`\label{thm:diameterbound}`, `main.tex:144-149`, cited from Lassak `arXiv:2401.07831`) is false for regular hyperbolic triangles of thickness $w = 4$ and is refuted under standard Lean axioms (`Papers.arxiv_2403_11360.not_theorem_3_1_upper_bound`); see `## Refuted Key Results` and `## Formalization Notes`.

## Source & Attribution

- **Title**: *On the area of ordinary hyperbolic reduced polygons*
- **Author(s)**: Ádám Sagmeister
- **Copyright**: Copyright © 2024 Ádám Sagmeister (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11360 (`arXiv:2403.11360v1`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Status

- **Verification Status**: Every theorem in `Papers.arxiv_2403_11360` and its supporting module `PaperLib.Geometry.Hyperbolic.ReducedPolygon` is proved with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Theorem 3.1 Status**: In Section 3 (`\label{thm:diameterbound}`, `main.tex:144-149`), the strict lower bound $w < \mathrm{diam}(P)$ is proved directly from the hyperbolic Pythagorean theorem (`Papers.arxiv_2403_11360.diameter_lower_bound` / `IsOrdinaryReduced.width_lt_diam`), while the upper bound $d < \mathrm{arcosh}(\cosh w \sqrt{1 + \frac{\sqrt{2}}{2}\sinh w})$ (cited from M. Lassak, `arXiv:2401.07831`) is disproved via an explicit regular hyperbolic triangle counterexample at $w = 4$ (`Papers.arxiv_2403_11360.regular_triangle_counterexample`, `Papers.arxiv_2403_11360.not_theorem_3_1_upper_bound`).
- **Sound Main Results**: Lemmas 3.2 and 3.3, Theorem 4.1, Theorem 4.2, Corollary 4.3, and the Introduction Theorem (Theorem 1.1) do not rely on the Theorem 3.1 upper bound and are proved under standard Lean axioms using canonical `UpperHalfPlane` (`ℍ`), `TauCeti.UpperHalfPlane.CompactConvexPolygon`, and `PaperLib` hyperbolic geometry carriers.
- **Minor Proof-Display Notes**: Several intermediate formulas in the manuscript proofs contain minor typographical slips (e.g., `main.tex` line 197 names $\angle(p_i, t_i, v_{i+(n+1)/2})$ instead of $\angle(t_i, v_i, t_{i+(n+1)/2})$ before lines 220–223 compute the latter; line 303 writes "concave" for convex before line 325 writes "$-F_w$ is strictly concave"; lines 316–320 and 402 omit factors in intermediate derivative displays; line 364 writes $g_w(x)$ for $g_w(\pi/n)$). None affect any definition or theorem statement; see `## Source correspondence` headers in the respective Lean modules.

## Refuted Key Results

- **Theorem 3.1 upper bound** (`\label{thm:diameterbound}`, `main.tex:144-149`, `arXiv:2403.11360v1`, citing M. Lassak `arXiv:2401.07831`): refuted under standard Lean axioms by `Papers.arxiv_2403_11360.not_theorem_3_1_upper_bound` with explicit regular hyperbolic triangle counterexample at $w = 4$ in `Papers.arxiv_2403_11360.regular_triangle_counterexample` (`Theorem3_1Refutation.lean`; see `## Formalization Notes`). Every standing and local hypothesis (`P.IsOrdinaryReduced 4`, `UpperHalfPlane.IsReduced P.carrier`, `UpperHalfPlane.minimalWidth P.carrier = 4`) is proved for this triangle via `Papers.arxiv_2403_11360.regular_triangle_isReduced` and `Papers.arxiv_2403_11360.IsRegularOddPolygon.minimalWidth_eq`. The strict lower bound $w < \mathrm{diam}(P)$ of Theorem 3.1 holds and is proved in `Papers.arxiv_2403_11360.diameter_lower_bound`.

Downstream dependencies on the refuted Theorem 3.1 upper bound: None — Lemmas 3.2–3.3, Theorems 4.1–4.2, Corollary 4.3, and the Introduction Theorem (Theorem 1.1) are logically independent of the upper bound in Theorem 3.1 and are proved under standard Lean axioms.

## Formalization Notes

### Theorem 3.1 upper diameter bound (`main.tex:144-149`, `arXiv:2403.11360v1`)

In Section 3 (`\label{thm:diameterbound}`, `main.tex:144-149`, `arXiv:2403.11360v1`), citing M. Lassak (`arXiv:2401.07831`), the manuscript states that every ordinary reduced polygon $R \subset H^2$ of thickness $w$ and diameter $d$ satisfies
$$
w < d < \mathrm{arcosh}\!\left(\cosh w \sqrt{1 + \frac{\sqrt{2}}{2}\sinh w}\right).
$$
While the strict lower bound $w < d$ holds (`Papers.arxiv_2403_11360.diameter_lower_bound` / `TauCeti.UpperHalfPlane.CompactConvexPolygon.IsOrdinaryReduced.width_lt_diam`), the stated upper inequality fails for regular hyperbolic triangles of sufficiently large thickness $w$ (in particular, $w = 4$).

Specifically, let $P$ be a regular hyperbolic triangle ($n = 3$) of thickness $w > 0$ (`Papers.arxiv_2403_11360.exists_isRegularOddPolygon`). Then $P$ is an ordinary reduced polygon (`P.IsOrdinaryReduced w`), a hyperbolic reduced convex body (`Papers.arxiv_2403_11360.regular_triangle_isReduced`), and has Lassak minimal width $w$ (`Papers.arxiv_2403_11360.IsRegularOddPolygon.minimalWidth_eq`). Dropping the altitude of length $w$ from vertex $v_0$ to the midpoint $t_0$ of the opposite side $[v_1, v_2]$ produces a hyperbolic right triangle with hypotenuse $d = d(v_0, v_1)$ and legs $w$ and $d/2$, giving
$$
\cosh d = \cosh w \cosh\!\left(\frac{d}{2}\right)
$$
(`Papers.arxiv_2403_11360.regular_triangle_cosh_side_eq`). Using $\cosh d = 2\cosh^2(d/2) - 1$, one has $\cosh(d/2) > \frac{1}{2}\cosh w$ and hence $\cosh d > \frac{1}{2}\cosh^2 w$. At $w = 4$, $\cosh 4 > \frac{1}{2} e^4 > 8$, so
$$
1 + \frac{\sqrt{2}}{2}\sinh 4 < 1 + \cosh 4 \le \frac{1}{4}\cosh^2 4,
$$
whence $\cosh 4 \sqrt{1 + \frac{\sqrt{2}}{2}\sinh 4} \le \frac{1}{2}\cosh^2 4 < \cosh d \le \cosh(\mathrm{diam}(P))$, and consequently $\mathrm{arcosh}\!\left(\cosh 4 \sqrt{1 + \frac{\sqrt{2}}{2}\sinh 4}\right) < \mathrm{diam}(P)$. This is proved under standard Lean axioms in `Papers.arxiv_2403_11360.regular_triangle_counterexample` and `Papers.arxiv_2403_11360.not_theorem_3_1_upper_bound`.

All other results in the paper (the lower bound of Theorem 3.1, Lemmas 3.2–3.3, Theorems 4.1–4.2, Corollary 4.3, and the Introduction Theorem) do not depend on the Theorem 3.1 upper bound (line 151 mentions Blaschke's Selection Theorem only heuristically, while Section 4 constructs regular $n$-gons directly) and are proved under standard Lean axioms.

## Formalized Results

| Source item (`main.tex` v1) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Supporting lines, width, minimal width, reduced bodies, ordinary reduced $n$-gons (`§2–3`) | `UpperHalfPlane.IsSupportingLine`, `UpperHalfPlane.minimalWidth`, `UpperHalfPlane.IsReduced`, `CompactConvexPolygon.IsOrdinaryReduced` | `PaperLib/Geometry/Hyperbolic/ReducedPolygon.lean` |
| Minimal width of regular odd $n$-gons (`§2–4`) | `Papers.arxiv_2403_11360.exists_cyclicShift_fix_diagInter`, `Papers.arxiv_2403_11360.IsRegularOddPolygon.minimalWidth_le`, `Papers.arxiv_2403_11360.IsRegularOddPolygon.minimalWidth_eq` | `MinimalWidth.lean` |
| Introduction Theorem (`lines 126–128`) | `Papers.arxiv_2403_11360.exists_regularOddPolygon_maximizing_area` | `ExtremalArea.lean` |
| Theorem 3.1 (`\label{thm:diameterbound}`, `lines 144–149`) | `Papers.arxiv_2403_11360.diameter_lower_bound` (lower bound); `Papers.arxiv_2403_11360.regular_triangle_counterexample`, `Papers.arxiv_2403_11360.not_theorem_3_1_upper_bound` (upper bound refuted) | `ButterflyCover.lean`, `Theorem3_1Refutation.lean` |
| Lemma 3.2 (`\label{lemma:butterflies}`, `lines 163–180`, `butterfly.png`) | `Papers.arxiv_2403_11360.butterfly_subset_carrier`, `Papers.arxiv_2403_11360.carrier_eq_iUnion_butterfly` | `ButterflyCover.lean` |
| Lemma 3.3 (`\label{lemma:congruence}`, `lines 192–224`) | `Papers.arxiv_2403_11360.butterfly_triangles_congruent`, `Papers.arxiv_2403_11360.sum_interiorAngle_eq_two_mul_sum_alpha`, `Papers.arxiv_2403_11360.volume_butterfly` | `ButterflyCongruence.lean` |
| Theorem 4.1 (`\label{thm:area}`, `lines 232–282`) | `Papers.arxiv_2403_11360.butterflyAngleAlpha_eq_areaAngleFn`, `Papers.arxiv_2403_11360.area_eq_sub_two_mul_sum`, `Papers.arxiv_2403_11360.sum_butterflyAnglePhi_le_pi` | `AreaFormula.lean` |
| Theorem 4.2 (`\label{thm:extremum}`, `lines 286–353`) | `Papers.arxiv_2403_11360.area_le_regular_and_eq_iff` | `ExtremalArea.lean` |
| Corollary 4.3 (`lines 356–411`) | `Papers.arxiv_2403_11360.regularOddPolygon_area_strictMono`, `Papers.arxiv_2403_11360.regular_area_tendsto_disk_area`, `Papers.arxiv_2403_11360.area_lt_disk_area` | `AreaMonotonicity.lean` |

## Module Structure

- `PaperLib/Geometry/Hyperbolic/ReducedPolygon.lean`: reusable hyperbolic supporting lines, `lineDist`, `widthAlong`, `minimalWidth`, `IsConvexBody`, `IsReduced`, `oppSideIdx`, `IsOrdinaryReduced`, and `width_lt_diam`.
- `Papers/arxiv_2403_11360/HyperbolicTrig.lean`: hyperbolic right-triangle laws, law of sines, and Napier's analogy on `ℍ`.
- `Papers/arxiv_2403_11360/Defs.lean`: opposite-side orthogonal projections `oppProj`, diagonal intersections `diagInter`, butterflies `butterfly`, butterfly angles `butterflyAnglePhi` / `butterflyAngleAlpha`, and area-angle functions `funcR`, `funcG`, `funcF`, `areaAngleFn`.
- `Papers/arxiv_2403_11360/ButterflyCover.lean`: Theorem 3.1 lower bound (`diameter_lower_bound`) and Lemma 3.2 (`carrier_eq_iUnion_butterfly`).
- `Papers/arxiv_2403_11360/ButterflyCongruence.lean`: Lemma 3.3 (`butterfly_triangles_congruent`), interior angle sum splitting, butterfly area, and angle bounds.
- `Papers/arxiv_2403_11360/AreaFormula.lean`: Theorem 4.1 (`area_eq_sub_two_mul_sum`) and `∑ φ_i ≤ π`.
- `Papers/arxiv_2403_11360/RegularPolygon.lean`: `IsRegularOddPolygon`, rotational symmetry, and hyperbolic SAS congruence helpers.
- `Papers/arxiv_2403_11360/RegularPolygonCongruence.lean`: butterfly angle `φ_i = π / n` and area formula for regular odd polygons, plus rigidity (`congruent_of_butterflyAnglePhi_eq_pi_div`).
- `Papers/arxiv_2403_11360/RegularPolygonExistence.lean`: explicit construction and existence of regular odd hyperbolic `n`-gons of thickness `w` (`exists_isRegularOddPolygon`).
- `Papers/arxiv_2403_11360/ExtremalArea.lean`: strict convexity of `areaAngleFn`, Theorem 4.2 (`area_le_regular_and_eq_iff`), and the Introduction Theorem (`exists_regularOddPolygon_maximizing_area`).
- `Papers/arxiv_2403_11360/AreaMonotonicity.lean`: Corollary 4.3 (`regularOddPolygon_area_strictMono`, `regular_area_tendsto_disk_area`, `area_lt_disk_area`).
- `Papers/arxiv_2403_11360/WidthInvariance.lean`: `PSL(2, ℝ)`-invariance of hyperbolic supporting lines, `widthAlong`, `minimalWidth`, `IsReduced`, vertical projection `nearestVertical`, and perpendicular geodesic semicircles `perpSemicircle`.
- `Papers/arxiv_2403_11360/MinimalWidth.lean`: cyclic symmetry fixing `diagInter` and proof that every regular odd hyperbolic `n`-gon of thickness `w` has minimal width `w` (`IsRegularOddPolygon.minimalWidth_eq`).
- `Papers/arxiv_2403_11360/Theorem3_1Refutation.lean`: proof that every `CompactConvexPolygon n` is a convex body (`compactConvexPolygon_isConvexBody`), reducedness of regular hyperbolic triangles (`regular_triangle_isReduced`), exact side relation (`regular_triangle_cosh_side_eq`), explicit `w = 4` counterexample (`regular_triangle_counterexample`), and formal refutation (`not_theorem_3_1_upper_bound`) of the Theorem 3.1 upper diameter bound.
- `Papers/arxiv_2403_11360.lean`: root umbrella module exporting the formalization.
