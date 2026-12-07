# Lean 4 Formalization of `arXiv:2404.14253`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Emil Dare, Markus Kiderlen, and Christoph Thäle, *A Blaschke–Petkantschin formula for linear and affine subspaces with application to intersection probabilities* (`arXiv:2404.14253v1`, *Nonlinear Analysis*, 2025).

## Source & Attribution

- **Title**: *A Blaschke–Petkantschin formula for linear and affine subspaces with application to intersection probabilities*
- **Author(s)**: Emil Dare, Markus Kiderlen, Christoph Thäle
- **Copyright**: Copyright © 2025 Emil Dare, Markus Kiderlen, Christoph Thäle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14253 (`arXiv:2404.14253v1`); DOI: https://doi.org/10.1016/j.na.2024.113672; *Nonlinear Analysis* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, preliminary lemmas, main mixed linear-affine Blaschke–Petkantschin formulas (both extended-nonnegative `ℝ≥0∞` and Bochner `ℝ`-valued forms), corollaries, fixed-subspace equivalence, unit-ball intersection probabilities/moments/asymptotics/closed forms, and tangent-sphere intersection densities/beta laws/moments/asymptotics from `arXiv:2404.14253v1`, all proved under standard Lean axioms.

Reusable, paper-independent integral-geometric foundations (Grassmannians, relative Grassmannians, affine Grassmannians, subspace determinants, tuple/linear/affine/polar Blaschke–Petkantschin formulas, radial affine measures, and spherical/Beta/Stirling identities) are built in `PaperLib/Geometry/BlaschkePetkantschin/`.

## Modules

### `Papers/arxiv_2404_14253/` (`namespace Papers.arxiv_2404_14253`)

- `Papers/arxiv_2404_14253.lean` — Top-level umbrella export.
- `Defs.lean` — Core constants and weight/density definitions: `jhWeightENNReal`, `jhWeight`, `bpConst`, `bpTildeConst`, `fixedSubspaceConst`, `jhBallWeight`, `unitBallInterDensity`, `unitBallInterProb`, `tangentSphereInterDensity`.
- `RotationalReduction.lean` — Section 3: $\mathrm{SO}(n)$-action on functions on $A(n, q)$, rotational mean, radial profile existence (`exists_radialProfile`, `exists_measurable_radialProfile`), Lemma 3.1 (`lemma_enough_rotational`, `lemma_enough_rotational_integral`), Hug–Schneider–Schuster & Rataj constants (`hssConst`, `ratajAxisConst`), and Lemma 3.2 (`lemma_integral_subspaceDet`).
- `MainFormulaPrep.lean` — Section 7.1 preparatory sphere-area telescoping (`bpInterConst_mul_ratajAxisConst_eq_bpConst`), polar orthogonal-complement integration, and incidence kernels.
- `MainFormula.lean` — Theorem 4.1 in `ℝ≥0∞` (`theorem_general_lintegral`, `theorem_general_lintegral_of_isRotationInvariant`).
- `MainFormulaBochner.lean` — Theorem 4.1 Bochner `ℝ`-valued version (`theorem_general`, `theorem_general_nonneg`, `integrable_jhWeight_mul_of_integrable_interLinear`) and Section 3/4 ball-indicator weight evaluation (`jhWeightENNReal_ballIndicator`, `jhWeight_ballIndicator`).
- `MultipleAndFixedSubspace.lean` — Corollary 4.2 (`corollary_hIndicator_lintegral`, `corollary_hIndicator`), Corollary 4.3 (`corollary_hConstant_lintegral`, `corollary_hConstant`), repaired Corollary 4.4 (`corollary_multipleIntersections_lintegral`), and source refutation `not_published_corollary_multipleIntersections_const`.
- `FixedSubspace.lean` — Theorem 4.5 (`theorem_general_fixedSubspace_lintegral`, `theorem_general_fixedSubspace`) and Section 7.3 equivalence Theorem 4.1 $\leftrightarrow$ Theorem 4.5 (`theorem_general_iff_fixedSubspace`).
- `UnitBallIntersection.lean` — Section 5: Theorem 5.1 (`unitBallInterDist_cdf`, `unitBallInterDist_map_eq_withDensity`, `unitBallInterDensity_isProbabilityDensity`), continuity at $\delta = 1$ (`continuousAt_unitBallInterDensity_one`), deterministic-$L_0$ versions (`unitBallInterDist_map_fixedSubspace_eq_withDensity`, `integrable_rpow_unitBallInterDist_fixedSubspace_iff`, `unitBallInter_hittingProb_fixedSubspace`), Corollary 5.2 (`integrable_rpow_unitBallInterDist_iff`, `unitBallInterDist_expectation_top_of_gamma_zero`), Corollary 5.3 (`unitBallInter_hittingProb`), `expectation_unitBallInterDist_three_two_one`, and `unitBallInter_nonvacuity_witness`.
- `ClosedFormsAndAsymptotics.lean` — High-dimensional Stirling asymptotics (`tendsto_unitBallInterProb_asymptotic`, `tendsto_unitBallInterProb_gamma_asymptotic`, `tendsto_tangentSphereExpectation_div_sqrt`), odd-dimensional $p_{n,q,\gamma} = 1/2$ families (`unitBallInterProb_odd_half_mid`, `unitBallInterProb_odd_half_top`), exact closed forms for $(n, q, \gamma) \in \{(2,1,0), (3,2,1), (3,1,0), (8,5,2), (9,5,3), (9,6,1)\}$, and source refutations.
- `SphereTangentIntersection.lean` — Section 6: Lemma 6.1 (`lemma_sphere_slice`), Theorem 6.2 (`tangentSphereInterDensity_isProbabilityDensity`, `tangentSphereInterDist_map_eq_withDensity`, `tangentSphereInterDist_invSq_map_eq_beta`, deterministic-$L_0$ `tangentSphereInterDist_map_fixedSubspace_eq_withDensity`), Corollary 6.3 (`integrable_rpow_tangentSphereInterDist_iff`, `tangentSphereInterDist_expectation_top_of_gamma_zero`, `tangentSphereInterDist_expectation_of_pos`, `tangentSphereInterDist_expectation_div_sqrt_tendsto`), and `tangentSphereInter_nonvacuity_witness`.

### Supporting `PaperLib/Geometry/BlaschkePetkantschin/` Modules

- `SpecialFunctions.lean`, `Grassmannian.lean`, `RelativeGrassmannian.lean`, `TupleBlaschkePetkantschin.lean`, `SubspaceDeterminant.lean`, `AffineGrassmannian.lean`, `RadialAffineMeasures.lean`, `SubspaceIntersection.lean`, `RelativeAffineGrassmannian.lean`, `LinearBlaschkePetkantschin.lean`, `LinearIntersectionBP.lean`, `PolarBlaschkePetkantschin.lean`, `ContainingAffineMeasure.lean`, `AffineBlaschkePetkantschin.lean`.

## Statement Mapping

| Paper Reference | Formalized Declaration(s) |
|---|---|
| Lemma 3.1 (Eq. (3.2)) | `lemma_enough_rotational`, `lemma_enough_rotational_integral` |
| Eq. (3.3) | `hssConst_eq_integral_subspaceDet_rpow` |
| Lemma 3.2 (Eq. (3.4)) | `lemma_integral_subspaceDet` |
| Theorem 4.1 (Eqs. (4.1)–(4.2)) | `theorem_general_lintegral`, `theorem_general`, `theorem_general_lintegral_of_isRotationInvariant` |
| Eq. (4.3) | `jhWeightENNReal_ballIndicator`, `jhWeight_ballIndicator` |
| Corollary 4.2 | `corollary_hIndicator_lintegral`, `corollary_hIndicator` |
| Corollary 4.3 | `corollary_hConstant_lintegral`, `corollary_hConstant` |
| Corollary 4.4 | `corollary_multipleIntersections_lintegral` (repaired constant) |
| Theorem 4.5 (Eq. (4.4)) & Sec. 7.3 | `theorem_general_fixedSubspace_lintegral`, `theorem_general_fixedSubspace`, `theorem_general_iff_fixedSubspace` |
| Theorem 5.1 & Sec. 5 Remarks | `unitBallInterDist_cdf`, `unitBallInterDist_map_eq_withDensity`, `continuousAt_unitBallInterDensity_one`, `unitBallInterDist_map_fixedSubspace_eq_withDensity` |
| Corollary 5.2 (Moments of $d(o, E \cap L)$) | `integrable_rpow_unitBallInterDist_iff`, `integrable_rpow_unitBallInterDist_fixedSubspace_iff`, `unitBallInterDist_expectation_top_of_gamma_zero` |
| Corollary 5.3 (Hitting probability $p_{n,q,\gamma}$) | `unitBallInter_hittingProb`, `unitBallInter_hittingProb_fixedSubspace` |
| Sec. 5 Asymptotics, Odd $1/2$ Families & Closed Forms | `unitBallInterProb_eq_gamma_ratio`, `tendsto_unitBallInterProb_asymptotic`, `tendsto_unitBallInterProb_gamma_asymptotic`, `unitBallInterProb_odd_half_mid`, `unitBallInterProb_odd_half_top`, `rawUnitBallDensity_*`, `hittingProb_*`, `expectation_*` |
| Lemma 6.1 | `lemma_sphere_slice` |
| Theorem 6.2 | `tangentSphereInterDensity_isProbabilityDensity`, `tangentSphereInterDist_map_eq_withDensity`, `tangentSphereInterDist_invSq_map_eq_beta`, `tangentSphereInterDist_map_fixedSubspace_eq_withDensity` |
| Corollary 6.3 (Moments & $\sqrt{n}$-Asymptotics) | `integrable_rpow_tangentSphereInterDist_iff`, `tangentSphereInterDist_expectation_top_of_gamma_zero`, `tangentSphereInterDist_expectation_of_pos`, `tangentSphereInterDist_expectation_div_sqrt_tendsto`, `tendsto_tangentSphereExpectation_div_sqrt` |

## Formalization Notes

Six minor typographical/algebraic discrepancies in `arXiv:2404.14253v1` were identified during formalization; in each case, the sharp repaired statement is proved and the published expression is refuted under standard Lean axioms in `Papers.arxiv_2404_14253`:

1. **Corollary 4.4 constant (`EmilMarkusChristoph.tex:499, 1327, 1331`, `arXiv:2404.14253v1`)**: The denominator in the leading constant was written as $\omega_{p_1} \cdots \omega_{p_m}$ instead of $\omega_{p_1+1} \cdots \omega_{p_m+1}$ (arising from a shifted index in the telescoping Crofton product on `EmilMarkusChristoph.tex:1321`). The repaired constant is proved in `Papers.arxiv_2404_14253.corollary_multipleIntersections_lintegral`, and the published constant is refuted in `Papers.arxiv_2404_14253.not_published_corollary_multipleIntersections_const`. (In the surrounding proof text, `EmilMarkusChristoph.tex:1281` also writes $\omega_{n-(q-\gamma)-1}$ for $\omega_{n-(q-\gamma)+1}$, and `EmilMarkusChristoph.tex:1325` writes $n-1+\gamma$ for $n-q+\gamma$.)
2. **Section 5 sphere-area asymptotic (`EmilMarkusChristoph.tex:634`, `arXiv:2404.14253v1`)**: Converting the Gamma-function asymptotic to sphere areas gives $(2\pi / n)^{(q-\gamma)/2}$ rather than $(2 / (\pi n))^{(q-\gamma)/2}$. The repaired asymptotic is proved in `Papers.arxiv_2404_14253.tendsto_unitBallInterProb_asymptotic`, and the misprinted factor is refuted in `Papers.arxiv_2404_14253.not_published_unitBallInterProb_asymptotic`.
3. **Section 5 density $f_{3,2,1}(\delta)$ for $\delta > 1$ (`EmilMarkusChristoph.tex:661`, `arXiv:2404.14253v1`)**: The formula omitted the factor $1/\delta$ multiplying $\sqrt{1 - \delta^{-2}}$; the true value is $\frac{1}{2}(\operatorname{arccsc}(\delta) - \delta^{-1}\sqrt{1 - \delta^{-2}})$. Proved in `Papers.arxiv_2404_14253.rawUnitBallDensity_three_two_one_of_one_lt` and refuted in `Papers.arxiv_2404_14253.not_published_f_3_2_1` (the paper's expectation $\mathbb{E}[d(o, E \cap L)] = \pi/4$ at `EmilMarkusChristoph.tex:673` holds for the repaired density and is proved in `Papers.arxiv_2404_14253.expectation_three_two_one` and `Papers.arxiv_2404_14253.expectation_unitBallInterDist_three_two_one`).
4. **Section 5 density $f_{9,6,1}(\delta)$ on $[0, 1]$ (`EmilMarkusChristoph.tex:693`, `arXiv:2404.14253v1`)**: The denominator `265` was transposed from `256` in $\frac{75\pi}{256}\delta^4$. Proved in `Papers.arxiv_2404_14253.rawUnitBallDensity_nine_six_one_of_mem_Icc` and refuted in `Papers.arxiv_2404_14253.not_published_f_9_6_1_le_one`.
5. **Section 5 density $f_{9,6,1}(\delta)$ for $\delta > 1$ (`EmilMarkusChristoph.tex:694`, `arXiv:2404.14253v1`)**: The leading coefficient inside $5(15\delta^6 + 10\delta^4 + 8\delta^2 - 48)\sqrt{\delta^2 - 1}$ is `15` rather than `16`. Proved in `Papers.arxiv_2404_14253.rawUnitBallDensity_nine_six_one_of_one_lt` and refuted in `Papers.arxiv_2404_14253.not_published_f_9_6_1_gt_one` (the paper's $p_{9,6,1} = 15\pi/256$ and $\mathbb{E}[d(o, E \cap L)] = 5\pi/8$ hold for the repaired density and are proved in `hittingProb_nine_six_one` and `expectation_nine_six_one`).
6. **Corollary 6.3 second expectation equality (`EmilMarkusChristoph.tex:871–874`, `arXiv:2404.14253v1`)**: The second equality claimed $\frac{\omega_{\gamma+1}}{\omega_{n-(q-\gamma)+1}} = (2\pi)^{-(n-q)}$, which fails already for $(n, q, \gamma) = (3, 2, 1)$. The valid first equality is proved in `Papers.arxiv_2404_14253.tangentSphereInterDist_expectation_of_pos`, and the second equality is refuted in `Papers.arxiv_2404_14253.not_published_corollary_6_3_second_eq`. (At `EmilMarkusChristoph.tex:651`, the prose also writes "$q=1$ and $\gamma=2$" for $n=2$, where the displayed formulas immediately below use $\gamma=0$.)
