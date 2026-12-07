# Answers to Questions of Grünbaum and Loewner (`arXiv:2404.15188`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Answers to questions of Grünbaum and Loewner*
- **Authors**: Sergii Myroshnychenko, Kateryna Tatarko, and Vladyslav Yaskin
- **Source**: `arXiv:2404.15188v2` ([https://arxiv.org/abs/2404.15188](https://arxiv.org/abs/2404.15188)), published in *Advances in Mathematics* (2025-02-01), DOI [`10.1016/j.aim.2024.110081`](https://doi.org/10.1016/j.aim.2024.110081)
- **Primary TeX source**: `main.tex`
- **Root module**: [`Papers/arxiv_2404_15188.lean`](Papers/arxiv_2404_15188/) (`Papers.arxiv_2404_15188`)

## Source & Attribution

- **Title**: *Answers to questions of Grünbaum and Loewner*
- **Author(s)**: S. Myroshnychenko, K. Tatarko, V. Yaskin
- **Copyright**: Copyright © 2024 S. Myroshnychenko, K. Tatarko, V. Yaskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.15188 (`arXiv:2404.15188v2`); DOI: https://doi.org/10.1016/j.aim.2024.110081; Advances in Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

Every compiled mathematical definition, construction, lemma, and theorem across Sections 1–4 of `main.tex` (`arXiv:2404.15188v2`: Problems 1–2, Lemmas 4–5, Theorem 3, and Remark 2) is formalized in `namespace Papers.arxiv_2404_15188` with zero `sorry`s, proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

Remarks 1 and 3 in Section 4 (`main.tex:360-362`, `main.tex:371-377`) are prose comments on open problems ($\mu(3) = \mu(4) = 1$ and centroid projection bounds). Two minor literal statement discrepancies found in `main.tex` (Eq. (5) at `main.tex:156-158` and the strict inequality at `main.tex:217`) are documented with machine-checked counterexamples and sharp repairs under [Formalization Notes](#formalization-notes).

## Formalization Notes

All definitions, lemmas, and theorems in `arXiv:2404.15188v2` (`main.tex`) are formalized faithfully, with the following two minor literal statement notes verified under standard Lean axioms:

1. **Spherical Parseval identity with dual homogeneity degrees (`main.tex:156-158`, `arXiv:2404.15188v2`)**:
   - In Section 2 (Eq. (5)), for smooth even functions $f$ and $g$ on $\mathbb{R}^n \setminus \{0\}$ homogeneous of degrees $-k$ and $-n + k$ ($0 < k < n$), respectively, the compiled display writes $\int_{S^{n-1}} \widehat{f}(\xi) g(\xi)\, d\xi = \int_{S^{n-1}} f(\xi) \widehat{g}(\xi)\, d\xi$.
   - Since $\widehat{f}$ and $g$ both have degree $-n + k$, the dual-degree Parseval identity places both transforms on the same side with a $(2\pi)^n$ factor, while the self-adjoint identity holds when $f$ and $g$ share the same homogeneity degree $-k$. For $n = 5$, $k = 1$, $f(x) = \|x\|^{-1}$, and $g(x) = \|x\|^{-4}$, the literal left-hand integral equals $16\pi^2 |S^4|$ while the right-hand integral equals $2\pi^3 |S^4|$ ([`Papers.arxiv_2404_15188.spherical_parseval_literal_counterexample_fin_five`](Papers/arxiv_2404_15188/SphericalParseval.lean)).
   - The exact dual-degree identity is proved in [`Papers.arxiv_2404_15188.spherical_parseval_dual_deg`](Papers/arxiv_2404_15188/SphericalParseval.lean), and the equal-degree self-adjoint identity used in Section 4 (`main.tex:269` and `main.tex:335`, with $k = 1$) is proved in [`Papers.arxiv_2404_15188.spherical_parseval_same_deg`](Papers/arxiv_2404_15188/SphericalParseval.lean).

2. **Strict vs. non-strict inequality for the auxiliary body $M_a$ (`main.tex:217`, `arXiv:2404.15188v2`)**:
   - In Section 4 (`main.tex:217`), to show $\|x\|_M^{-1} > 0$ on $\mathbb{R}^n \setminus \{0\}$, the text writes $|x|^{-1} > (x_1^2 + \cdots + x_{n-1}^2 + x_n^2 / a^2)^{-1/2}$ for small $a > 0$ and all $x \in \mathbb{R}^n \setminus \{0\}$.
   - On the punctured hyperplane $\{x \in \mathbb{R}^n \setminus \{0\} : x_n = 0\}$, equality holds for every $a > 0$; [`Papers.arxiv_2404_15188.bodyM_line217_literal_counterexample`](Papers/arxiv_2404_15188/IntersectionBodyFourier.lean) witnesses this on $x_0 = e_0 \neq 0$ for every $n \ge 2$ and $a > 0$.
   - The sharp non-strict bound $\|x\| \le \|\mathrm{axisScaleMap}\, x\|$ for $0 < a \le 1$ is proved in [`Papers.arxiv_2404_15188.norm_le_norm_axisScaleMap`](Papers/arxiv_2404_15188/BodyM.lean), which together with $2a^{n-2} \le 1/4$ ($n \ge 5$, $0 < a \le 1/2$) gives $\|x\|_M^{-1} \ge \frac{3}{4}\|x\|^{-1} > 0$ ([`Papers.arxiv_2404_15188.bodyMInvGauge_ge_three_fourths`](Papers/arxiv_2404_15188/BodyM.lean)).

---

## Key Results & Source Map

| Source section / label (`main.tex`) | Mathematical statement | Lean 4 declaration(s) |
| :--- | :--- | :--- |
| Section 1 (`lines 69–97`, Problems 1 & 2) | Intrinsic section centroids, Grünbaum's set $\mathcal{G}(K)$, `GrunbaumProblem n`, Loewner's $\mu(K)$ and $\mu(n)$ | [`CentroidDefs.lean`](Papers/arxiv_2404_15188/CentroidDefs.lean): `sectionCentroid`, `grunbaumSet`, `GrunbaumProblem`, `loewnerSectionCount`, `loewnerMin` |
| Section 1 (`lines 102–103`) | Every interior point of a convex body is the centroid of at least one hyperplane section; $\mu(n) \ge 1$ | [`GrunbaumExistence.lean`](Papers/arxiv_2404_15188/GrunbaumExistence.lean): `exists_hyperplane_through_point_sectionCentroid_eq`, `one_le_loewnerMin` |
| Section 2 (`lines 129–154`, Eqs. (1)–(4)) | Angular Fourier transform of smooth homogeneous functions, even inversion, norms and linear maps | [`AngularFourier.lean`](Papers/arxiv_2404_15188/AngularFourier.lean), [`HomogFourierInversion.lean`](Papers/arxiv_2404_15188/HomogFourierInversion.lean), [`SphericalRadonFourier.lean`](Papers/arxiv_2404_15188/SphericalRadonFourier.lean): `homogFourier_homogFourier_of_even`, `homogFourier_inv_norm`, `homogFourier_inv_norm_comp_linearEquiv`, `homogFourier_even_neg_sub_one_eq_pi_mul_funkTransform` |
| Section 2 (`lines 156–160`, Eq. (5)) | Spherical Parseval (equal-degree, dual-degree, and dimension-5 literal counterexample) | [`SphericalParseval.lean`](Papers/arxiv_2404_15188/SphericalParseval.lean): `spherical_parseval_same_deg`, `spherical_parseval_dual_deg`, `spherical_parseval_literal_counterexample_fin_five` |
| Section 2 (`lines 164–173`) | Lutwak/Koldobsky Fourier formulas and positivity criterion for intersection bodies | [`IntersectionBodyFourier.lean`](Papers/arxiv_2404_15188/IntersectionBodyFourier.lean): `radialFun_lutwakIntersectionBody_eq_homogFourier`, `homogFourier_radialFun_nonneg_of_isIntersectionBody` |
| Section 3 (`lines 178–191`) | Planar case: $c(K)$ bisects $\ge 3$ chords, $3 \le \mu(2)$, positive answer for $n = 2$ | [`PlanarCase.lean`](Papers/arxiv_2404_15188/PlanarCase.lean): `planar_three_bisected_chords`, `three_le_loewnerMin_two`, `grunbaumProblem_two` |
| Section 4 (`lines 212–227`, Lemma 4) | Auxiliary body $M_a$ is a convex body with strictly positive curvature for small $a > 0$ | [`BodyM.lean`](Papers/arxiv_2404_15188/BodyM.lean): `bodyMConvexBody`, `exists_bodyM_convex_strictlyPositiveCurvature` (plus sharp `norm_le_norm_axisScaleMap`; literal line-217 counterexample `bodyM_line217_literal_counterexample` in [`IntersectionBodyFourier.lean`](Papers/arxiv_2404_15188/IntersectionBodyFourier.lean)) |
| Section 4 (`lines 229–240`, Lemma 5) | $M_a$ is not an intersection body; $(\|\cdot\|_M^{-1})^\wedge(\pm e_n) < 0$ | [`IntersectionBodyFourier.lean`](Papers/arxiv_2404_15188/IntersectionBodyFourier.lean): `not_isIntersectionBody_bodyM`, `exists_bodyM_not_isIntersectionBody`, `homogFourier_bodyMInvGauge_pole`, `homogFourier_bodyMInvGauge_neg_pole` |
| Section 4 (`lines 245–301`, `313`) | Smooth axial bumps $G, H, g_\lambda$, Hadamard division $\phi_\lambda$, perturbed convex bodies $K_{\lambda, \varepsilon}$ | [`SmoothPerturbHelpers.lean`](Papers/arxiv_2404_15188/SmoothPerturbHelpers.lean), [`PerturbedGauge.lean`](Papers/arxiv_2404_15188/PerturbedGauge.lean), [`PerturbationFamily.lean`](Papers/arxiv_2404_15188/PerturbationFamily.lean): `gLam`, `phiLam`, `PerturbSetup`, `exists_perturbSetup`, `perturbedConvexBody` |
| Section 4 (`lines 202–208`, `302–355`, Theorem 3) | Balanced perturbed body $K \subset \mathbb{R}^n$ ($n \ge 5$) with $\langle c(K \cap \xi^\perp), e_n \rangle \ge 0$ and equality iff $\xi = \pm e_n$ | [`MainResult.lean`](Papers/arxiv_2404_15188/MainResult.lean): `taylorR`, `balFun`, `barycenter_inner_perturbedConvexBody_eq`, `mainThm` |
| Section 1 & 4 (`lines 88–105`, Theorem 3 corollary) | $\mu(n) = 1$ and negative answer to Grünbaum's problem for all $n \ge 5$ | [`MainResult.lean`](Papers/arxiv_2404_15188/MainResult.lean): `exists_convexBody_loewnerSectionCount_eq_one`, `loewnerMin_eq_one`, `not_grunbaumProblem` |
| Section 4 (`lines 364–368`, Remark 2) | Infinitely many $k$-dimensional sections with centroid $c(K)$ for $1 \le k \le n - 2$ | [`GrunbaumExistence.lean`](Papers/arxiv_2404_15188/GrunbaumExistence.lean): `infinite_kDimSections_sectionCentroid_eq_barycenter` |

---

## Module Architecture

1. [`CentroidDefs.lean`](Papers/arxiv_2404_15188/CentroidDefs.lean): Intrinsic $k$-dimensional section centroids, subspace pushforward and polar formulas, Grünbaum's set, `GrunbaumProblem`, `loewnerSectionCount`, and `loewnerMin`.
2. [`GrunbaumExistence.lean`](Papers/arxiv_2404_15188/GrunbaumExistence.lean): Grünbaum's existence theorem (`1 ≤ loewnerMin n`) and Remark 2 on lower-dimensional barycentric sections.
3. [`PlanarCase.lean`](Papers/arxiv_2404_15188/PlanarCase.lean): Positive solution to Grünbaum's problem in $\mathbb{R}^2$.
4. [`AngularFourier.lean`](Papers/arxiv_2404_15188/AngularFourier.lean): Schwartz and tempered-distribution angular Fourier transforms and `homogFourier`.
5. [`HomogFourierInversion.lean`](Papers/arxiv_2404_15188/HomogFourierInversion.lean): Distributional identification, pointwise even inversion, $c_n$, norm powers, and linear change of variables.
6. [`SphericalRadonKernel.lean`](Papers/arxiv_2404_15188/SphericalRadonKernel.lean): Pole Gaussian approximate-identity kernel on $\mathbb{S}^{m+1}$.
7. [`SphericalRadonFourier.lean`](Papers/arxiv_2404_15188/SphericalRadonFourier.lean): Koldobsky's spherical Radon formula (Eq. (1)) and self-adjointness of `Convex.funkTransform`.
8. [`SphericalParseval.lean`](Papers/arxiv_2404_15188/SphericalParseval.lean): Equal-degree and dual-degree spherical Parseval theorems plus literal Eq. (5) counterexample.
9. [`CurvatureConvexity.lean`](Papers/arxiv_2404_15188/CurvatureConvexity.lean): Strictly positive curvature, coercive half-squared gauge Hessians, and $C^2$ perturbation stability.
10. [`BodyM.lean`](Papers/arxiv_2404_15188/BodyM.lean): Auxiliary origin-symmetric body $M_a$ and Lemma 4.
11. [`SmoothPerturbHelpers.lean`](Papers/arxiv_2404_15188/SmoothPerturbHelpers.lean): Hadamard division, cap-supported bump $G$, positive axial kernel $H$, and odd-power Taylor remainder.
12. [`IntersectionBodyFourier.lean`](Papers/arxiv_2404_15188/IntersectionBodyFourier.lean): Lutwak/Koldobsky intersection-body criteria, Lemma 5, and line-217 witness.
13. [`PerturbedGauge.lean`](Papers/arxiv_2404_15188/PerturbedGauge.lean): Two-parameter perturbed radial profile, Minkowski gauge, and rotational invariance.
14. [`PerturbationFamily.lean`](Papers/arxiv_2404_15188/PerturbationFamily.lean): Convex combination $g_\lambda$, smooth odd division $\phi_\lambda$, `PerturbSetup`, and `perturbedConvexBody`.
15. [`MainResult.lean`](Papers/arxiv_2404_15188/MainResult.lean): Section centroids of $K_{\lambda, \varepsilon}$, Taylor remainder `taylorR`, balancing functional `balFun`, `mainThm`, `loewnerMin_eq_one`, and `not_grunbaumProblem`.

---

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2404_15188
lake exe axioms --module Papers.arxiv_2404_15188
```
