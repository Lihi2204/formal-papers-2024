# A Class of Explicit Solutions for the Fermat Problem for Tetrahedra (`arXiv:2405.08004v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anastasios N. Zachos, *A class of explicit solutions for the Fermat problem for tetrahedra* (`arXiv:2405.08004v1`).

## Formalization Notes

Source audited: `An_explicit_solution_of_the_Fermat-Torricelli_problem_for_tetrahedra.tex` (`arXiv:2405.08004v1`, lines 1--843 up to `\end{document}`). All compiled mathematical discrepancies below are localized index, algebraic, inequality, or decimal slips that are formally refuted on genuine Euclidean lines or $3$-simplices under standard Lean axioms and amended in [`Defs.lean`](Papers/arxiv_2405_08004/Defs.lean), [`QuadraticExplicit.lean`](Papers/arxiv_2405_08004/QuadraticExplicit.lean), [`Errata.lean`](Papers/arxiv_2405_08004/Errata.lean), and [`Example1.lean`](Papers/arxiv_2405_08004/Example1.lean).

### 1. Over-broad projection condition in Theorem 1 (lines 217--219)

- **Source location**: Section 1, Theorem 1, lines 217--219 (`arXiv:2405.08004v1`):
  > "The composition $d\circ \gamma$ is strictly convex for any line $\gamma$ in $\mathbb{R}^{3}\times \mathbb{R}^{3},$ whose projections to the two factors ane [are] distinct lines."
- **Note**: Having distinct affine line images under the two factor projections $\pi_1 \circ \gamma$ and $\pi_2 \circ \gamma$ does not by itself imply strict convexity of $t \mapsto d(\gamma_1(t), \gamma_2(t))$:
  1. For parallel distinct lines traversed at equal velocity ($\gamma_1(t) = (t, 0, 0)$ and $\gamma_2(t) = (t, 1, 0)$), the distance is constant $1$.
  2. For intersecting non-parallel lines meeting simultaneously ($\gamma_1(t) = (t, 0, 0)$ and $\gamma_2(t) = (0, t, 0)$), $d(\gamma_1(t), \gamma_2(t)) = |t|\sqrt{2}$ is linear on $[0, \infty)$.
  Strict convexity holds precisely when the relative velocity $(x_2 - x_1) - (y_2 - y_1)$ is nonzero and the relative trajectory $(x_1 - y_1) + t\bigl((x_2 - x_1) - (y_2 - y_1)\bigr)$ does not pass through $0$ (equivalently, $\gamma_1(t) - \gamma_2(t)$ does not trace a line through the origin).
- **Lean counterexample**: `Papers.arxiv_2405_08004.erratum_thm1_distinct_lines_false` proves both counterexample families (parallel equal-velocity lines and intersecting concurrent lines) in `EuclideanSpace ℝ (Fin 3)` under standard Lean axioms.
- **Formalization**: `Papers.arxiv_2405_08004.thurston_strictConvexOn_dist_lineMap` (backed by `EuclideanGeometry.strictConvexOn_dist_lineMap`) proves strict convexity under the exact condition `(x₂ - x₁) - (y₂ - y₁) ≠ 0` and `∀ c : ℝ, (x₁ - y₁) + c • ((x₂ - x₁) - (y₂ - y₁)) ≠ 0`, which suffices for uniqueness of the Fermat point (`EuclideanGeometry.existsUnique_isFermatPoint`).

### 2. Index typo in the fourth Spira--Synge cosine relation (Eq. (1.5), line 262)

- **Source location**: Section 1, Theorem 3, Eq. (1.5), line 262 (`arXiv:2405.08004v1`):
  > "$1 + \cos\angle A_{1}A_{0}A_{2} + \cos\angle A_{1}A_{0}A_{3} + \cos\angle A_{2}A_{0}A_{4} = 0$."
- **Note**: For balanced unit vectors $\sum_{i=1}^4 \vec{u}(0, i) = 0$, expanding $\|\vec{u}(0, 1) + \vec{u}(0, 2) + \vec{u}(0, 3)\|^2 = \|-\vec{u}(0, 4)\|^2 = 1$ yields the three pairwise cosines among the first three rays:
  $$1 + \cos\angle A_1 A_0 A_2 + \cos\angle A_1 A_0 A_3 + \cos\angle A_2 A_0 A_3 = 0.$$
  By Eq. (1.3), $\cos\angle A_2 A_0 A_3 = \cos\angle A_1 A_0 A_4$, whereas the printed term $\cos\angle A_2 A_0 A_4$ equals $\cos\angle A_1 A_0 A_3$ by Eq. (1.4).
- **Lean counterexample**: `Papers.arxiv_2405_08004.erratum_coseq4_printed_false` exhibits a concrete non-degenerate tetrahedron with $A_1 = (\tfrac{3}{5}, \tfrac{4}{5}, 0)$, $A_2 = (\tfrac{3}{5}, -\tfrac{4}{5}, 0)$, $A_3 = (-\tfrac{3}{5}, \tfrac{12}{25}, \tfrac{16}{25})$, $A_4 = (-\tfrac{3}{5}, -\tfrac{12}{25}, -\tfrac{16}{25})$ whose unique Fermat--Torricelli point is $A_0 = (0, 0, 0)$, where the printed expression evaluates to $\tfrac{96}{125} \ne 0$.
- **Formalization**: `Papers.arxiv_2405_08004.spira_synge_one_add_cos_sum` (and `EuclideanGeometry.one_add_cos_angle_sum_eq_zero`) proves
  $$1 + \cos\angle A_1 A_0 A_2 + \cos\angle A_1 A_0 A_3 + \cos\angle A_2 A_0 A_3 = 0.$$

### 3. Omitted square root in the closed-form radius $x(a_{12}, \omega)$ (Eq. (3.1), line 571)

- **Source location**: Section 3, Theorem 4, Eq. (3.1), line 571 (`arXiv:2405.08004v1`):
  > "$x(a_{12}, \omega) = y(a_{12}, \omega) = \frac{\sqrt{2}\,a_{12}}{2(1 - \cos\omega)}$."
- **Note**: Substituting $x = y$ into the law of cosines Eq. (3.10) gives $\cos\omega = \frac{2x^2 - a_{12}^2}{2x^2}$, so $2x^2(1 - \cos\omega) = a_{12}^2$ and hence
  $$x(a_{12}, \omega) = y(a_{12}, \omega) = \frac{\sqrt{2}\,a_{12}}{2\sqrt{1 - \cos\omega}},$$
  with $\sqrt{1 - \cos\omega}$ in the denominator rather than $1 - \cos\omega$. (Note that the author's numerical evaluations in Examples 1 and 2 use the square-root formula.)
- **Lean counterexample**: `Papers.arxiv_2405_08004.erratum_eq10_printed_false` evaluates both formulas on `EuclideanGeometry.regularTetrahedron` ($a_{12} = 2\sqrt{2}$, $\cos\omega = -1/3$, $a_{01} = \sqrt{3}$), proving `xExplicit a₁₂ ω = √3` while `xPrinted a₁₂ ω = 3 / 2 ≠ √3`.
- **Formalization**: `Papers.arxiv_2405_08004.xExplicit` and `Papers.arxiv_2405_08004.dist_zero_eq_xExplicit` establish $a_{01} = a_{02} = \frac{\sqrt{2}\,a_{12}}{2\sqrt{1 - \cos\omega}}$.

### 4. Reversed upper bound on $a_{13}$ (lines 560 and 643)

- **Source location**: Section 3, setup before Theorem 4 (line 560) and proof of Theorem 4 (line 643) (`arXiv:2405.08004v1`):
  > "$\frac{\sqrt{2}}{2}\frac{a_{12}}{1 - \cos\omega}\sin\arccos\left(\frac{-1 - \cos\omega}{2}\right) < a_{13} < \frac{\sqrt{2}}{2}\frac{a_{12}}{1 - \cos\omega}$."
- **Note**: Under Theorem 4's hypotheses ($a_{23} = a_{13}$ and $\cos\phi = \frac{-1 - \cos\omega}{2} < 0$), the law of cosines Eq. (3.8) gives $a_{13}^2 = x^2 + z^2 - 2xz\cos\phi > x^2$ because $x, z > 0$ and $\cos\phi < 0$. Thus $x(a_{12}, \omega) < a_{13}$ holds universally (so $a_{13}$ is bounded *below*, not *above*, by $x(a_{12}, \omega)$, and when $\cos\omega < 0$ we also have $\mathrm{xPrinted}(a_{12}, \omega) < x(a_{12}, \omega) < a_{13}$).
- **Lean counterexample**: `Papers.arxiv_2405_08004.erratum_a13_upper_bound_false` proves that for every tetrahedron satisfying Theorem 4's hypotheses, `xExplicit a₁₂ ω < a₁₃` and `¬ (a₁₃ < xExplicit a₁₂ ω)` (and when $\cos\omega < 0$, also `¬ (a₁₃ < xPrinted a₁₂ ω)`).
- **Formalization**: `Papers.arxiv_2405_08004.z_quadratic_and_eq_zExplicit` proves $x(a_{12}, \omega) < a_{13}$ unconditionally from the hypotheses of Theorem 4 and derives Eq. (3.2) directly from $z > 0$ and $\cos\phi < 0$ without requiring an upper bound on $a_{13}$.

### 5. Bounds on $a_{34}$ and root-selection condition for Theorem 4 (Eqs. (3.3)--(3.4), lines 564 and 659)

- **Source location**: Section 3, setup before Theorem 4 (line 564), proof of Theorem 4 (line 659), and Eqs. (3.3)--(3.4) (`arXiv:2405.08004v1`):
  > Line 564: "$z\sin\omega < a_{34} < z\sin\omega$."
  > Line 659: "$z\sin\omega < a_{34} < z$."
- **Note**:
  1. Line 564 is a vacuous typographical duplicate ($u < a_{34} < u$, satisfied by no real $a_{34}$).
  2. Line 659 replaces the upper bound by $a_{34} < z$, which fails whenever $\cos\omega \le 0$ (since $a_{34}^2 - z^2 = d(d - 2z\cos\omega) > 0$, as on `EuclideanGeometry.regularTetrahedron` where $\cos\omega = -1/3$ and $z = \sqrt{3} < 2\sqrt{2} = a_{34}$).
  3. Even when $\cos\omega > 0$ and $z\sin\omega < a_{34} < z$ holds, Eqs. (3.3) and (3.4) need not hold: solving $d^2 - 2z\cos\omega\,d + z^2 - a_{34}^2 = 0$ gives the $+$ root $d_{\mathrm{explicit}} = z\cos\omega + \sqrt{a_{34}^2 - z^2\sin^2\omega}$ if and only if $z\cos\omega \le d$, whereas when $d < z\cos\omega$, $d$ equals the $-$ root $z\cos\omega - \sqrt{a_{34}^2 - z^2\sin^2\omega}$ (which still satisfies $a_{34} \in (z\sin\omega, z)$).
- **Lean counterexamples**:
  - `Papers.arxiv_2405_08004.erratum_a34_bounds_false` proves `∀ u v : ℝ, ¬ (u < v ∧ v < u)` and shows on `EuclideanGeometry.regularTetrahedron` that $\cos\omega \le 0$ and $z < a_{34}$ (counterexample to $a_{34} < z$).
  - `Papers.arxiv_2405_08004.erratum_eq17_eq18_acute_false` constructs a genuine $3$-simplex with $\omega = \pi/3$ ($\cos\omega = 1/2 > 0$), $x = y = 1$, $z = 4$, $d = 1$ ($a_{34} = \sqrt{13} \in (2\sqrt{3}, 4) = (z\sin\omega, z)$) satisfying every standing hypothesis of Theorem 4 yet failing both Eq. (3.3) ($d = 1 \ne 3 = d_{\mathrm{explicit}}$) and Eq. (3.4) ($a_{14} = \sqrt{7/2} \ne \sqrt{29/2} = a_{14,\mathrm{explicit}}$).
- **Formalization**: `Papers.arxiv_2405_08004.d_quadratic_and_eq_dExplicit`, `Papers.arxiv_2405_08004.a14_a24_eq_a14Explicit`, and `Papers.arxiv_2405_08004.explicit_solution_theorem` establish Eqs. (3.3) and (3.4) under the exact necessary-and-sufficient root-selection condition $z\cos\omega \le d$ (with `d_eq_minus_root_iff` characterizing the complementary acute branch $d \le z\cos\omega$, and `theorem4_acute_sharp_branch_example` exhibiting an acute witness with $z\cos\omega = 2 \le 3 = d < 4 = z$).

### 6. Numerical evaluation note in Example 1 (line 676)

- **Source location**: Section 3, Example 1, lines 673--679 (`arXiv:2405.08004v1`):
  > "Let $\omega = 105^{\circ},$ $a_{12} = 3,$ $a_{23} = a_{13} = 4,$ $a_{34} = 4.5$. By substituting these values in (3.5), (3.1), (3.2), (3.3), (3.4), we get: $\phi = 111.752^{\circ},$ $a_{14} = a_{24} = 3.96628,$ $x = y = 1.89071,$ $z = 2.89323$ and $d = 2.85566.$"
- **Discrepancy and formalization note**: Evaluating Eqs. (3.5), (3.1), and (3.2) gives $\phi \approx 111.752^\circ$, $x = y \approx 1.89071$, and $z \approx 2.89323$ in agreement with the text, whereas Eqs. (3.3) and (3.4) evaluate to $d \approx 2.77821 \in (2.77, 2.78)$ and $a_{14} = a_{24} \approx 3.89699 \in (3.89, 3.90)$, giving a counterexample to the printed values `2.85566` and `3.96628` (`Papers.arxiv_2405_08004.example1_explicit_values` and `Papers.arxiv_2405_08004.example1_tetrahedron_explicit_solution`).

## Source & Attribution

- **Title**: *A class of explicit solutions for the Fermat problem for tetrahedra*
- **Author(s)**: Anastasios N. Zachos
- **Copyright**: Copyright © 2024 Anastasios N. Zachos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08004 (`arXiv:2405.08004v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, propositions, corollaries, theorems, figures, remarks, and numerical examples from `An_explicit_solution_of_the_Fermat-Torricelli_problem_for_tetrahedra.tex` (`arXiv:2405.08004v1`) are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. All declarations in `Papers/arxiv_2405_08004/` live inside `namespace Papers.arxiv_2405_08004` and are stated on canonical shared carriers:

- Euclidean affine spaces and simplices: `Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3`, `Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))`, `EuclideanSpace ℝ (Fin 3)`, `EuclideanSpace ℝ (Fin 2)`, `Affine.Simplex.IsDisphenoid`, `Affine.Simplex.circumcenter`, `Affine.Simplex.circumradius`, `Affine.Simplex.interior`, `EuclideanGeometry.regularTetrahedron`, and `∠`.
- Normed-space Fermat--Torricelli foundations (`PaperLib/Geometry/FermatTorricelli/Basic.lean`): `NormedSpace.fermatTorricelliObjective`, `NormedSpace.fermatTorricelliSet`, `NormedSpace.fermatTorricelliSet_nonempty`, and `NormedSpace.convexOn_fermatTorricelliObjective`.
- Euclidean affine Fermat--Torricelli foundations (`PaperLib/Geometry/Euclidean/FermatTorricelli.lean`): `EuclideanGeometry.fermatObjective`, `EuclideanGeometry.IsFermatPoint`, `EuclideanGeometry.fermatPoint`, `EuclideanGeometry.unitVec`, `EuclideanGeometry.fermatObjective_eq_fermatTorricelliObjective`, `EuclideanGeometry.isFermatPoint_iff_mem_fermatTorricelliSet`, `EuclideanGeometry.fermatTorricelliSet_eq_singleton_fermatPoint`, `EuclideanGeometry.strictConvexOn_dist_lineMap`, `EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero`, `EuclideanGeometry.isFermatPoint_of_norm_sum_unitVec_le_one`, `EuclideanGeometry.cos_angle_zero_one_eq_two_three`, `EuclideanGeometry.one_add_cos_angle_sum_eq_zero`, `EuclideanGeometry.angle_eq_two_pi_div_three_of_sum_unitVec_eq_zero`, and `EuclideanGeometry.isFermatPoint_of_ray_scale`.

Localized typographical, algebraic, inequality, and decimal discrepancies in the compiled source text (Theorem 1 *"distinct lines"*, Eq. (1.5), Eq. (3.1), the upper bound on $a_{13}$, the bounds and acute root-selection condition on $a_{34}$ and $d$, and the Example 1 decimal prints for $d$ and $a_{14}$) are documented with formal standard-Lean-axioms counterexamples on genuine Euclidean lines and $3$-simplices and sharp amended theorems in `## Formalization Notes`, [`Errata.lean`](Papers/arxiv_2405_08004/Errata.lean), [`QuadraticExplicit.lean`](Papers/arxiv_2405_08004/QuadraticExplicit.lean), and [`Example1.lean`](Papers/arxiv_2405_08004/Example1.lean). The Section 4 concluding discussion summarizes open directions and bibliographic context with no new formal claims.

## Modules

| Module | Summary |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2405_08004/Defs.lean) | Problem 1 (`fermatObjective3`), bridges to `NormedSpace.fermatTorricelliObjective` and `NormedSpace.fermatTorricelliSet`, Definition 1 (`fermatPoint3`, `IsFermatTorricelliPoint`, `IsFermatCavalieriPoint`, dichotomy), Thurston's strict convexity (Theorem 1), Sturm--Lindelöf characterization (Theorem 2), Spira--Synge cosine relations (Theorem 3), and Platonic, isosceles, and almost Platonic tetrahedra (Definitions 2--4) with non-vacuity witnesses. |
| [`IsoscelesAndNatural.lean`](Papers/arxiv_2405_08004/IsoscelesAndNatural.lean) | Circumcenter cosine relations (Eqs. (2.1)--(2.6)), Proposition 1 (`fermatPoint3_eq_circumcenter_of_isIsosceles`), Corollaries 1--2 (`fermatPoint3_eq_circumcenter_of_isAlmostPlatonic`, `fermatPoint3_eq_circumcenter_of_isPlatonic`), Definition 5 and Proposition 2 (`IsNaturalFermatTorricelliSetup`, `IsNaturalFermatTorricelliPoint`, `naturalFermatTorricelliPoint_angles`, Figure 1), Remark 1 and Figure 2 (`planar_torricelli_equiangular`, `planar_torricelli_of_corner_angles_lt`), and Proposition 3 (`fermatPoint3_ray_plasticity`, `fermatPoint3_ray_plasticity'`, `exists_nonIsosceles_ray_plasticity`). |
| [`QuadraticExplicit.lean`](Papers/arxiv_2405_08004/QuadraticExplicit.lean) | Closed-form algebraic functions (`phiCos`, `xExplicit`, `xPrinted`, `zExplicit`, `dExplicit`, `a14Explicit`) and Theorem 4 (`cos_phi_eq_phiCos`, `law_of_cosines_six_triangles`, `dist_zero_eq_dist_one_of_a23_eq_a13`, `dist_zero_eq_xExplicit`, `z_quadratic_and_eq_zExplicit`, `d_quadratic_and_eq_dExplicit`, `d_eq_minus_root_iff`, `a14_a24_eq_a14Explicit`, `explicit_solution_theorem`). |
| [`Errata.lean`](Papers/arxiv_2405_08004/Errata.lean) | Formal standard-Lean-axioms counterexamples and sharpness witnesses (`erratum_thm1_distinct_lines_false`, `erratum_coseq4_printed_false`, `erratum_eq10_printed_false`, `erratum_a13_upper_bound_false`, `erratum_a34_bounds_false`, `erratum_eq17_eq18_acute_false`, `theorem4_acute_sharp_branch_example`). |
| [`Example1.lean`](Papers/arxiv_2405_08004/Example1.lean) | Full geometric realization of Example 1 (`example1AlmostPlatonic`, `example1Tetrahedron`, `example1_tetrahedron_explicit_solution`) via Proposition 3 and Theorem 4, plus rigorous interval bounds and printed-decimal refutations (`example1_explicit_values`). |
| [`MehlhosExample.lean`](Papers/arxiv_2405_08004/MehlhosExample.lean) | Mehlhos's non-isogonal tetrahedron (`mehlhosVertices`, `mehlhosTetrahedron`, `mehlhosTetrahedron_edges`), cubic determination of its Fermat--Torricelli point (`mehlhosTetrahedron_fermatPoint3`), and Example 2 (`example2_mehlhos_explicit_solution`). |

## Source Correspondence

| Source item (`An_explicit_solution_of_the_Fermat-Torricelli_problem_for_tetrahedra.tex`) | Lean declaration(s) in `Papers.arxiv_2405_08004` |
|:--- |:--- |
| Section 1, Problem 1, Eq. (1.1) (lines 104--111) | `Tetrahedron3`, `fermatObjective3`, `fermatObjective3_eq_sum_sqrt`, `fermatObjective3_eq_fermatTorricelliObjective` |
| Section 1, Definition 1 (lines 116--124) | `fermatPoint3`, `mem_fermatTorricelliSet_iff_eq_fermatPoint3`, `fermatTorricelliSet_eq_singleton_fermatPoint3`, `IsFermatTorricelliPoint`, `IsFermatCavalieriPoint`, `fermatPoint3_torricelli_or_cavalieri`, `exists_fermatCavalieriPoint_tetrahedron` |
| Section 1, Theorem 1 (lines 217--219) | `thurston_convexOn_dist`, `thurston_strictConvexOn_dist_lineMap`, `erratum_thm1_distinct_lines_false` |
| Section 1, Theorem 2 (lines 226--240) | `sturm_lindelof_torricelli`, `sturm_lindelof_cavalieri` |
| Section 1, Theorem 3, Eqs. (1.2)--(1.5) (lines 244--265) | `spira_synge_cos_01_eq_23`, `spira_synge_cos_12_eq_03`, `spira_synge_cos_02_eq_13`, `spira_synge_one_add_cos_sum`, `erratum_coseq4_printed_false` |
| Section 2, Definitions 2--4 (lines 289--300) | `IsPlatonicTetrahedron`, `IsIsoscelesTetrahedron`, `IsAlmostPlatonicTetrahedron`, `isPlatonicTetrahedron_regularTetrahedron` |
| Section 2, Proposition 1 (lines 316--457) | `cos_angle_circumcenter_01_eq_23`, `cos_angle_circumcenter_02_eq_13`, `cos_angle_circumcenter_12_eq_03`, `one_add_cos_angle_circumcenter_sum_eq_zero`, `fermatPoint3_eq_circumcenter_of_isIsosceles`, `isFermatTorricelliPoint_circumcenter_of_isIsosceles` |
| Section 2, Corollaries 1--2 (lines 460--474) | `fermatPoint3_eq_circumcenter_of_isAlmostPlatonic`, `fermatPoint3_eq_circumcenter_of_isPlatonic` |
| Section 2, Definition 5, Proposition 2, Figure 1 (lines 478--509) | `IsNaturalFermatTorricelliSetup`, `IsNaturalFermatTorricelliPoint`, `exists_naturalFermatTorricelliSetup`, `naturalFermatTorricelliPoint_angles` |
| Section 2, Remark 1, Figure 2 (lines 511--519) | `planar_torricelli_equiangular`, `not_collinear_triangle`, `planar_torricelli_of_corner_angles_lt` |
| Section 2, Proposition 3 (lines 526--540) | `fermatPoint3_ray_plasticity`, `fermatPoint3_ray_plasticity'`, `exists_nonIsosceles_ray_plasticity` |
| Section 3, Theorem 4, Eqs. (3.1)--(3.4) (lines 560--668) | `phiCos`, `xExplicit`, `xPrinted`, `zExplicit`, `dExplicit`, `a14Explicit`, `cos_phi_eq_phiCos`, `law_of_cosines_six_triangles`, `dist_zero_eq_dist_one_of_a23_eq_a13`, `dist_zero_eq_xExplicit`, `z_quadratic_and_eq_zExplicit`, `d_quadratic_and_eq_dExplicit`, `d_eq_minus_root_iff`, `a14_a24_eq_a14Explicit`, `explicit_solution_theorem`, `erratum_eq10_printed_false`, `erratum_a13_upper_bound_false`, `erratum_a34_bounds_false`, `erratum_eq17_eq18_acute_false`, `theorem4_acute_sharp_branch_example` |
| Section 3, Example 1 (lines 673--679) | `example1AlmostPlatonic`, `example1Tetrahedron`, `example1_explicit_values`, `example1_tetrahedron_explicit_solution` |
| Section 3, Example 2 (Mehlhos's tetrahedron, lines 136, 164, 187--192, 681--686) | `mehlhosVertices`, `mehlhosTetrahedron`, `mehlhosTetrahedron_edges`, `mehlhosTetrahedron_fermatPoint3`, `example2_mehlhos_explicit_solution` |
