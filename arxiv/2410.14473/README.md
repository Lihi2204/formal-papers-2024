# Super-Regular Polytopes in Cyclotomic Hypercubes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Cristian Cobeli and Alexandru Zaharescu, *Super-regular polytopes in cyclotomic hypercubes*,
> `arXiv:2410.14473v1` (2024), <https://arxiv.org/abs/2410.14473>.

## Formalization Notes

Source manuscript: Cristian Cobeli and Alexandru Zaharescu, *Super-regular polytopes in cyclotomic hypercubes*, `arXiv:2410.14473v1` (`CZ_CyclotomicVertices_arxiv.tex`).

---

### Omitted `+` Operator and Imaginary-Part Condition for the East Pole (Subsection 2.5)

1. **Source location (`CZ_CyclotomicVertices_arxiv.tex`, `arXiv:2410.14473v1`, Subsection 2.5, lines 928 and 941–945)**:
   - Line 928:
     > While $\mathrm{EP}(q)$ is real for every $q$, $\mathrm{NP}(q)$ is purely imaginary only if $q$ is odd.
   - Lines 941–945 (the East Pole display in Subsection 2.5):
     > The East Pole is the real number:
     > $$\mathrm{EP}(q) = \sum_{j=1}^{\lfloor q/4 \rfloor} \omega^j - \sum_{j=\lfloor q/4 \rfloor + 1}^{\lfloor 3q/4 \rfloor} \omega^j \sum_{j=\lfloor 3q/4 \rfloor + 1}^{q-1} \omega^j.$$

2. **Mathematical explanation**:
   - The East Pole display in Subsection 2.5 omits the `+` operator between the middle subtracted sum and the trailing sum $\sum_{j=\lfloor 3q/4 \rfloor + 1}^{q-1} \omega^j$. With the `+` sign restored (`Papers.arxiv_2410_14473.eastPole` in [`ComplexPoles.lean`](Papers/arxiv_2410_14473/ComplexPoles.lean)), the three index intervals partition $\{1, \dots, q - 1\}$ so that `eastPole q` belongs to `complexVertices q 1` for every $q \ge 3$ (`Papers.arxiv_2410_14473.eastPole_mem_complexVertices`).
   - Subsection 2.5 states under the standing assumption $q \ge 3$ that $\mathrm{EP}(q)$ is real for every $q$. With the floor-index formula, `eastPole q` has imaginary part $0$ whenever $4 \nmid q$ (in particular for every odd $q \ge 3$, which is the main setting of the paper). However, whenever $4 \mid q$ with $q \ge 3$, the boundary indices $j = q / 4$ and $j = 3q / 4$ satisfy $\omega^{q/4} = i$ and $\omega^{3q/4} = -i$ and receive opposite signs ($+1$ in the first sum and $-1$ in the second sum), so their imaginary parts add to give $\mathrm{Im}(\mathrm{EP}(q)) = 2 \neq 0$.

3. **Compiling Lean counterexamples ([`ComplexPoles.lean`](Papers/arxiv_2410_14473/ComplexPoles.lean))**:
   - `Papers.arxiv_2410_14473.eastPole_im_eq_two_of_four_dvd`: proves `(eastPole q).im = 2` for every integer $q \ge 3$ satisfying $4 \mid q$.
   - `Papers.arxiv_2410_14473.eastPole_im_four`: proves `(eastPole 4).im = 2` at the concrete parameter $q = 4$.

4. **Sharp amended statements ([`ComplexPoles.lean`](Papers/arxiv_2410_14473/ComplexPoles.lean))**:
   - `Papers.arxiv_2410_14473.eastPole`: defines $\mathrm{EP}(q)$ with the `+` operator before the third sum.
   - `Papers.arxiv_2410_14473.eastPole_im_eq_zero`: proves `(eastPole q).im = 0` for all $q \ge 3$ with $\neg (4 \mid q)$ (and `Papers.arxiv_2410_14473.eastPole_im_eq_zero_of_odd` for all odd $q \ge 3$).

## Source & Attribution

- **Title**: *Super-regular polytopes in cyclotomic hypercubes*
- **Author(s)**: Cristian Cobeli, Alexandru Zaharescu
- **Copyright**: Copyright © 2024 Cristian Cobeli, Alexandru Zaharescu (retained under CC BY 4.0;
  source preprint `CZ_CyclotomicVertices_arxiv.tex`).
- **Source**: <https://arxiv.org/abs/2410.14473> (`arXiv:2410.14473v1`, 2024-10-18; arXiv `math.NT`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Lean Code License**: Apache License 2.0 (`Apache-2.0`;
  <https://www.apache.org/licenses/LICENSE-2.0>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2410.14473.lean` and
  `Papers/arxiv-2410.14473/*.lean`) and companion `README.md` are an AI-generated
  mathematical formalization adapted from `arXiv:2410.14473v1`. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and formalizable
remarks across Sections 1–5 of `CZ_CyclotomicVertices_arxiv.tex`
(`arXiv:2410.14473v1`) are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero external `megatheorem`s, and zero unproved conjecture
hypotheses. In particular, the positive-proportion density bound for self-visible $K$-polytopes
cited from Athreya–Cobeli–Zaharescu (`[ACZ2023, Theorem 2]`, used in Subsection 1.2 for Theorem 4)
is proved directly from first principles in [`SelfVisiblePolytopes.lean`](Papers/arxiv_2410_14473/SelfVisiblePolytopes.lean)
via residue-class collision counts and a coordinate-pair union bound. Figures 1–3 in the manuscript
are illustrative plots of sample triangles, pyramids, and complex-plane vertices; all mathematical
objects and theorems they illustrate are formalized analytically and algebraically.

Formalization notes (specifically the omitted `+` sign and the `¬ 4 ∣ q` reality condition for the East
Pole $\mathrm{EP}(q)$ in Subsection 2.5, together with compiling counterexamples for $4 \mid q$) are
documented in `## Formalization Notes`.

## Module Overview

Entry point: `Papers.arxiv_2410_14473` ([`Papers/arxiv-2410.14473.lean`](Papers/arxiv_2410_14473/)).

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| [`CyclotomicNorm.lean`](Papers/arxiv_2410_14473/CyclotomicNorm.lean) | Sections 1, 2.1–2.4 | Primitive root `omega`, cyclotomic subfield `cyclotomicSubfield`, shifted $\omega$-basis `omegaBasis`, integer ring `cyclotomicIntegers` ($\mathbb{Z}[\omega]$), trace identities (`trace_eq_sum_galois`, `trace_eq_neg_sum_coords`, `trace_mul_omega_pow`), trace embedding `traceMap`, `cyclotomicNorm`, `cyclotomicDist`, Galois invariance, Krasner-like subfield inclusion, norm formula `cyclotomicNorm_sq_eq`, and Euclidean comparison `euclideanNorm_le_cyclotomicNorm`. |
| [`NormalizedDistance.lean`](Papers/arxiv_2410_14473/NormalizedDistance.lean) | Subsections 2.3, 2.6, 5.3 | Symmetric hypercube `cyclotomicBox` ($\mathscr{B}(p, N)$), vertex set `cyclotomicVertices` ($\mathcal{V}(p, N)$), exact cardinalities, exact cyclotomic diameter `boxDiameter_eq`, `normalizedDist` ($\mathfrak{d}_{p, N}$), origin-to-vertex bounds `cyclotomicDist_zero_vertex_bounds`, and `centralAngle` / `triangleAngle` laws of cosines. |
| [`ComplexPoles.lean`](Papers/arxiv_2410_14473/ComplexPoles.lean) | Subsection 2.5 | Complex realization `complexBox` and `complexVertices`, cardinal poles `northPole`, `southPole`, `eastPole`, `westPole`, imaginary/real pole characterizations (`northPole_re_eq_zero`, `northPole_re_eq_one_of_even`, `eastPole_im_eq_zero`, counterexample `eastPole_im_eq_two_of_four_dvd`), and exact Euclidean diameter `complexEuclideanDiameter_eq_two_mul` / `complexEuclideanDiameter_eq_div_I`. |
| [`PointToVertexMoments.lean`](Papers/arxiv_2410_14473/PointToVertexMoments.lean) | Section 3 | Vertex-coordinate cancellation sums (`sum_vertexCoords_linear`–`sum_vertexCoords_quartic`), exact point-to-vertex average `avgSqDistToVertices_eq`, exact second moment `secondMomentToVertices_eq` / `secondMomentToVertices_eq_boxDiameter`, and uniform $O(p^{-1})$ bounds `secondMomentToVertices_le_of_euclideanNorm_sq_le` / `secondMomentToVertices_le`. |
| [`VertexToVertexMoments.lean`](Papers/arxiv_2410_14473/VertexToVertexMoments.lean) | Section 4 | Exact vertex-to-vertex average squared distance `avgSqDistVertices_eq`, fourth moment `fourthMomentVertices_eq`, and second moment about the mean `secondMomentVertices_eq`. |
| [`IsoscelesTriangles.lean`](Papers/arxiv_2410_14473/IsoscelesTriangles.lean) | Subsections 1.1, 5.1, 5.2 | Point-to-vertex average bounds `avgSqDistToVertices_bounds`, quantitative concentration `card_filter_normalizedDist_vertex_ge`, quantitative isosceles-triangle theorem `card_filter_isosceles_triangles_ge`, and Theorem 1 (`almost_all_triangles_almost_isosceles`). |
| [`CentralAngles.lean`](Papers/arxiv_2410_14473/CentralAngles.lean) | Subsections 1.1, 5.3 | Origin-to-vertex concentration `almost_all_vertices_dist_zero_near_half`, negligible-trace remark `almost_all_vertices_negligible_trace`, quantitative central-angle theorem `card_filter_abs_cos_centralAngle_le`, and Theorem 2 (`almost_all_angles_near_right`). |
| [`SuperRegularPolytopes.lean`](Papers/arxiv_2410_14473/SuperRegularPolytopes.lean) | Subsections 1.1, 5.4, 5.5 | Vertex-to-vertex average bounds `avgSqDistVertices_bounds`, quantitative pair concentration `card_filter_normalizedDist_vertices_ge`, $K$-polytope super-regularity `almost_all_polytopes_superRegular_inv`, Theorem 3 (`prop_bad_vertex_pairs_le`), and Corollary 1 (`prop_good_polytopes_ge`). |
| [`Pyramids.lean`](Papers/arxiv_2410_14473/Pyramids.lean) | Subsection 1.1 | Corollary 2 on super-regular pyramids and near-origin right-angled lateral faces (`almost_all_pyramids_superRegular`, `almost_all_pyramids_near_origin`) and intended-domain joint non-vacuity witness `nonvacuity_witness_fin_seven` on $\mathscr{B}(7, 2)$. |
| [`SelfVisiblePolytopes.lean`](Papers/arxiv_2410_14473/SelfVisiblePolytopes.lean) | Subsection 1.2 | Mutual lattice visibility `IsVisible` and gcd characterization `isVisible_iff_gcd_eq_one`, self-visible $K$-polytopes `selfVisiblePolytopes` ($\Omega_K(p, N)$), and elementary positive-density lower bound `selfVisiblePolytopes_density_ge`. |
| [`LeveledPyramids.lean`](Papers/arxiv_2410_14473/LeveledPyramids.lean) | Subsection 1.2 | Box-wide exact first moment `avgSqDistBox_eq` around $1/6$, second moment bound `secondMomentBox_le`, leveled-height polytope super-regularity `almost_all_box_polytopes_superRegular`, and Theorem 4 (`almost_all_selfVisible_polytopes_superRegular`). |

## Source Correspondence

| Source Section / Item (`CZ_CyclotomicVertices_arxiv.tex`) | Lean Declaration(s) in `Papers.arxiv_2410_14473` |
|:--- |:--- |
| Section 1, trace embedding, cyclotomic distance, and normalized distance | `traceMap`, `cyclotomicDist`, `normalizedDist` |
| Subsection 1.1, Theorem 1 (almost isosceles triangles) | `almost_all_triangles_almost_isosceles` |
| Subsection 1.1, Theorem 2 (near-right central angles) | `almost_all_angles_near_right` |
| Subsection 1.1, Theorem 3 (bad vertex pairs bound) | `prop_bad_vertex_pairs_le` |
| Subsection 1.1, Corollary 1 (super-regular $K$-polytopes) | `prop_good_polytopes_ge` |
| Subsection 1.1, Corollary 2 (super-regular pyramids) | `almost_all_pyramids_superRegular`, `almost_all_pyramids_near_origin` |
| Subsection 1.2, Theorem 4 (self-visible $K$-polytopes) | `IsVisible`, `isVisible_iff_gcd_eq_one`, `IsSelfVisible`, `selfVisiblePolytopes`, `selfVisiblePolytopes_density_ge`, `almost_all_box_polytopes_superRegular`, `almost_all_selfVisible_polytopes_superRegular` |
| Subsections 2.1–2.3, trace, Galois invariance, and box/vertex cardinalities | `trace_eq_sum_galois`, `trace_eq_neg_sum_coords`, `trace_mul_omega_pow`, `cyclotomicDist_galois`, `adjoin_le_adjoin_of_cyclotomicDist_lt_half_conjugate`, `card_cyclotomicBox`, `card_cyclotomicVertices` |
| Subsection 2.4, Lemma 2.1 & Remark 2.1 (norm formula and Euclidean comparison) | `cyclotomicNorm_sq_eq`, `euclideanNorm_le_cyclotomicNorm` |
| Subsection 2.5, cardinal poles and Euclidean diameter | `northPole`, `southPole`, `eastPole`, `westPole`, `northPole_re_eq_zero`, `northPole_re_eq_one_of_even`, `eastPole_im_eq_zero`, `eastPole_im_eq_two_of_four_dvd`, `complexEuclideanDiameter_eq`, `complexEuclideanDiameter_eq_two_mul`, `complexEuclideanDiameter_eq_div_I` |
| Subsection 2.6, Lemma 2.2 (cyclotomic diameter and normalized distance) | `boxDiameter_eq`, `normalizedBoxDiameter_eq_one`, `normalizedVerticesDiameter_eq_one` |
| Section 3, Lemma 3.1 (point-to-vertex average) | `avgSqDistToVertices_eq` |
| Section 3, vertex-coordinate cancellation sums and Lemma 3.2 (second moment) | `sum_vertexCoords_linear`, `sum_vertexCoords_quadratic`, `sum_vertexCoords_quadratic_sum`, `sum_vertexCoords_cubic`, `sum_vertexCoords_quartic`, `secondMomentToVertices_eq`, `secondMomentToVertices_eq_boxDiameter`, `secondMomentToVertices_le_of_euclideanNorm_sq_le`, `secondMomentToVertices_le` |
| Section 4, Lemmas 4.1–4.3 (vertex-to-vertex moments) | `avgSqDistVertices_eq`, `fourthMomentVertices_eq`, `secondMomentVertices_eq` |
| Subsection 5.1, average bounds and Theorem 5 (point-to-vertex concentration) | `avgSqDistToVertices_bounds`, `sum_sq_normalizedDist_sub_avg_subset_le`, `card_filter_outlier_normalizedDist_vertex_lt`, `card_filter_abs_normalizedDist_vertex_ge`, `card_filter_normalizedDist_vertex_ge` |
| Subsection 5.2, Theorem 6 (quantitative isosceles triangles) | `card_filter_abs_isosceles_triangles_ge`, `card_filter_isosceles_triangles_ge` |
| Subsection 5.3, origin-to-vertex bounds, Remark 5.1, and Theorem 7 (quantitative central angles) | `cyclotomicDist_zero_vertex_bounds`, `almost_all_vertices_dist_zero_near_half`, `almost_all_vertices_negligible_trace`, `card_filter_normalizedDist_sq_expansion_ge`, `card_filter_abs_cos_centralAngle_le_explicit`, `card_filter_abs_cos_centralAngle_le` |
| Subsection 5.4, vertex-to-vertex average bounds and Theorem 8 (pair concentration) | `avgSqDistVertices_bounds`, `card_filter_normalizedDist_vertices_ge` |
| Subsection 5.5, Theorem 9 (quantitative $K$-polytopes) | `almost_all_polytopes_superRegular_inv_explicit`, `almost_all_polytopes_superRegular_inv` |
