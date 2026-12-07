# Formalization of `arXiv:2410.04131`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A several variables Kowalski-Słodkowski theorem for topological spaces* by
Jaikishan, Sneh Lata, and Dinesh Singh (`arXiv:2410.04131`,
`KS-several-variables-3.tex`).

## Scope

Every compiled theorem, corollary, remark, and example in `KS-several-variables-3.tex` (Sections
1–4) is formalized and proved in Lean 4 with zero `sorry`.

## Formalization Notes

- **Example 3.7 (`\label{cont-nec}`, `KS-several-variables-3.tex:445-457`, `arXiv:2410.04131`)**:
  Writing $f = p + g \in H^2(\mathbb{D})$ according to a Hamel-basis splitting extending
  $\mathcal{B}_1 = \{z^n : n \ge 0\}$, line 454 literally defines $F(f) = p(w) + \delta$ for a
  fixed $w \in \mathbb{D}$ and $\delta \neq 0$, and asserts (line 456) that $F$ satisfies the
  non-continuity hypotheses of Theorem 3.2. However, evaluating this unconditional formula at
  $f = 0$ (where $p = 0$ and $g = 0$) gives $F(0) = \delta \neq 0$, violating the hypothesis
  $\Lambda(0) = 0$ of Theorem 3.2 (`KS-several-variables-3.tex:382`). We prove this formally in
  `Papers.arxiv_2410_04131.example_3_7_literal_fails_map_zero` (with non-vacuity witness
  `Papers.arxiv_2410_04131.example_3_7_literal_counterexample_nonvacuous`) in
  `Papers/arxiv_2410_04131/TopologicalKS.lean` under standard Lean axioms, and prove the intended
  necessity of continuity via the sharp piecewise repair
  $$F(p + g) = \begin{cases} p(w), & g = 0, \\ p(w) + \delta, & g \neq 0 \end{cases}$$
  (`Papers.arxiv_2410_04131.example37RepairedMap`) in
  `Papers.arxiv_2410_04131.example37RepairedMap_properties` and
  `Papers.arxiv_2410_04131.example_3_7_continuity_necessary`, which satisfies $F(0) = 0$,
  $F \neq 0$, and the polynomial zero-existence hypothesis of Theorem 3.2 while failing additivity
  and continuity.
- **Vector-valued zero condition in Theorems 3.1, 3.2, Remark 3.5, and Corollary 3.6
  (`KS-several-variables-3.tex:286, 298-302, 374-391, 435-441`, `arXiv:2410.04131`)**:
  Line 286 defines a zero of $p \in \mathcal{P}_n^{\mathcal{A}}$ literally as $p(z_0) = 0$ in
  $\mathcal{A}$ (`HasZeroIn`). For scalar-valued polynomials ($\mathcal{A} = \mathbb{C}$, i.e.,
  $m = 1$) this condition is non-vacuous and coincides with non-invertibility. However, for any
  Banach algebra $\mathcal{A}$ with $\dim_{\mathbb{C}} \mathcal{A} \ge 2$ (including
  $\mathcal{A} = \mathbb{C}^m$ with $m \ge 2$ in Corollary 3.6), taking constant polynomials
  $p \equiv a$ and $q = 0$ forces $a = \Lambda(a) e$ for every $a \in \mathcal{A}$, so no map
  $\Lambda$ satisfies the literal vanishing condition (in particular, the claimed character
  evaluation $\Lambda(f) = \langle f(w), e_k \rangle_{\mathbb{C}^m}$ does not satisfy it for
  $m \ge 2$). We formalize both the exact literal statements (`polynomial_ks_thm`,
  `topological_ks_thm`, `topological_ks_maximal_domain`, `corollary_3_6_vector_polydiscHardy`,
  `corollary_3_6_vector_polydiscHInfty`) and the vacuity obstruction
  (`Papers.arxiv_2410_04131.polynomial_ks_literal_forces_span_one`,
  `Papers.arxiv_2410_04131.not_exists_literal_ks_pi_complex_of_two_le`,
  `Papers.arxiv_2410_04131.corollary_3_6_literal_vacuous_polydiscHardy_of_two_le`,
  `Papers.arxiv_2410_04131.corollary_3_6_literal_vacuous_polydiscHInfty_of_two_le`), together
  with the sharp spectral repair replacing $p(z) = 0$ by $p(z) \notin G(\mathcal{A})$
  (`HasNonUnitIn`, which agrees with `HasZeroIn` when $\mathcal{A} = \mathbb{C}$) in
  `Papers.arxiv_2410_04131.polynomial_ks_spectral_thm`,
  `Papers.arxiv_2410_04131.topological_ks_spectral_of_embedding`,
  `Papers.arxiv_2410_04131.topological_ks_spectral_maximal_domain`,
  `Papers.arxiv_2410_04131.corollary_3_6_vector_polydiscHardy_spectral`, and
  `Papers.arxiv_2410_04131.corollary_3_6_vector_polydiscHInfty_spectral`, accompanied by
  unconditional non-degenerate joint-hypothesis witnesses for $n = 2, m = 2$.

## Module Map

- **`PaperLib/Analysis/BanachAlgebra/KowalskiSlodkowski/{Basic,Main}.lean`**: Paper-independent
  Banach-algebra development of the Kowalski–Słodkowski theorem
  (`NormedAlgebra.IsAdditiveSpectral`, `NormedAlgebra.kowalski_slodkowski`,
  `NormedAlgebra.IsAdditiveSpectral.toAlgHom`).
- **`Papers/arxiv_2410_04131/Defs.lean`**: $\mathcal{A}$-valued multivariate polynomials
  $\mathcal{P}_n^{\mathcal{A}}$ (`AMvPoly`, `evalAMvPoly`, `polyOnSubalgebra`), polynomial convex
  hull $\widehat{D}$ (`polynomialConvexHull`), zero-existence predicate (`HasZeroIn`), and outer
  functions in $H^p(\mathbb{D})$ (`IsOuterDiskHardy`).
- **`Papers/arxiv_2410_04131/BackgroundGKZ.lean`**: Section 1 background function-space GKZ
  theorems — Theorems 1.4 (`mashreghi_ransford_banach_space`), 1.5 (`jaikishan_lata_singh_thm`),
  and 1.6 (`sampat_several_variables_gkz`).
- **`Papers/arxiv_2410_04131/PolynomialKS.lean`**: Theorems 1.1 (`gleason_kahane_zelazko_thm`),
  1.2 (`kowalski_slodkowski_thm`, `kowalski_slodkowski_algHom`), and 3.1
  (`polynomial_ks_hull`, `polynomial_ks_thm`, `polynomial_ks_dim_one`, `polynomial_ks_pi`,
  `polynomial_ks_euclidean_openBall`, `polynomial_ks_euclidean_closedBall`).
- **`Papers/arxiv_2410_04131/TopologicalKS.lean`**: Theorem 3.2 (`topological_ks_of_embedding`,
  `topological_ks_thm`, and its domain specializations), Remarks 3.3 and 3.5
  (`hasZeroIn_unitPolydisc_one_iff_not_isOuterDiskHardy`,
  `hasZeroIn_unitPolydisc_one_iff_not_isOuterPolydiscHardyOne`,
  `hasZeroIn_unitPolydisc_one_iff_not_isOuterElement`, `topological_ks_maximal_domain`,
  `topological_ks_maximal_domain_scalar`), and Example 3.7
  (`example_3_7_literal_fails_map_zero`, `example_3_7_literal_counterexample_nonvacuous`,
  `example37RepairedMap_properties`, `example_3_7_continuity_necessary`).
- **`Papers/arxiv_2410_04131/PolydiscHardyDensity.lean`**: Multivariate polynomial density in
  `PolydiscHardy p n` ($0 < p < \infty$) and canonical weak-* polydisc Hardy space
  `PolydiscHInfty n` ($p = \infty$) with weak-* polynomial density.
- **`Papers/arxiv_2410_04131/PolydiscHardyKS.lean`**: Corollary 3.6
  (`corollary_3_6_vector_polydiscHardy`, `corollary_3_6_vector_polydiscHInfty`,
  `scalar_polydiscHardy_ks`, `scalar_polydiscHInfty_ks`) and Theorem 3.8
  (`weighted_composition_polydiscHardy_to_polydiscHardy`,
  `weighted_composition_polydiscHInfty_to_polydiscHardy`,
  `weighted_composition_polydiscHardy_to_polydiscHInfty`,
  `weighted_composition_polydiscHInfty_to_polydiscHInfty`).
- **`Papers/arxiv_2410_04131/HardyOuterTools.lean`** &
  **`Papers/arxiv_2410_04131/HardyOuterKS.lean`**: One-variable Hardy-space inner–outer
  factorization and Theorems 1.3 (`mashreghi_ransford_hardy`,
  `mashreghi_ransford_diskHardySpace`, `mashreghi_ransford_hInfty`), 1.7
  (`sebastian_daniel_hardy`, `sebastian_daniel_hInfty`), 2.1
  (`hardy_ks_polydiscHardyOne`, `hardy_ks_diskHardySpace`, `hardy_ks_hInfty`), and 2.2
  (`hardy_weighted_composition_polydiscHardyOne`, `hardy_weighted_composition_diskHardySpace`,
  `hardy_weighted_composition_hInfty`).
- **`Papers/arxiv_2410_04131/MultiplicativeHardy.lean`**: Section 4 — Theorem 4.1
  (`maouche_thm`), connectedness of $(A(\mathbb{D}))^\times$ (`isConnected_units_diskAlgebra`,
  `mem_connectedComponent_one_diskAlgebra`), and Theorem 4.2 (`multiplicative_gkz_hardy`,
  `multiplicative_gkz_diskHardySpace`).
- **`Papers/arxiv_2410_04131.lean`**: Root umbrella module re-exporting all paper modules.

## Source Paper Results

| Source Item | Location (`KS-several-variables-3.tex`) | Lean Declaration(s) (`Papers.arxiv_2410_04131.*`) |
| --- | --- | --- |
| Theorem 1.1 | L84–86 | `gleason_kahane_zelazko_thm` |
| Theorem 1.2 | L92–98 | `kowalski_slodkowski_thm`, `kowalski_slodkowski_algHom` |
| Theorem 1.3 | L107–111 | `mashreghi_ransford_hardy`, `mashreghi_ransford_diskHardySpace`, `mashreghi_ransford_hInfty` |
| Theorem 1.4 | L140–142 | `mashreghi_ransford_banach_space` |
| Theorem 1.5 | L148–158 | `jaikishan_lata_singh_thm` |
| Theorem 1.6 | L173–178 | `sampat_several_variables_gkz` |
| Theorem 1.7 | L182–192 | `sebastian_daniel_hardy`, `sebastian_daniel_hInfty` |
| Theorem 2.1 | L232–252 | `hardy_ks_polydiscHardyOne`, `hardy_ks_diskHardySpace`, `hardy_ks_hInfty` |
| Theorem 2.2 | L256–270 | `hardy_weighted_composition_polydiscHardyOne`, `hardy_weighted_composition_diskHardySpace`, `hardy_weighted_composition_hInfty` |
| Theorem 3.1 | L298–370 | `polynomial_ks_hull`, `polynomial_ks_thm`, `polynomial_ks_dim_one`, `polynomial_ks_pi`, `polynomial_ks_euclidean_openBall`, `polynomial_ks_euclidean_closedBall` |
| Theorem 3.2 | L374–398 | `topological_ks_of_embedding`, `topological_ks_thm`, `topological_ks_dim_one`, `topological_ks_pi`, `topological_ks_euclidean_openBall`, `topological_ks_euclidean_closedBall` |
| Remark 3.3 | L400–404 | `hasZeroIn_unitPolydisc_one_iff`, `not_hasZeroIn_unitPolydisc_one_of_isOuterDiskHardy`, `hasZeroIn_unitPolydisc_one_iff_not_isOuterDiskHardy`, `hasZeroIn_unitPolydisc_one_iff_not_isOuterPolydiscHardyOne`, `hasZeroIn_unitPolydisc_one_iff_not_isOuterElement` |
| Remark 3.5 | L409–415 | `topological_ks_maximal_domain`, `topological_ks_maximal_domain_scalar` |
| Corollary 3.6 | L435–441 | `corollary_3_6_vector_polydiscHardy`, `corollary_3_6_vector_polydiscHInfty`, `scalar_polydiscHardy_ks`, `scalar_polydiscHInfty_ks` |
| Example 3.7 | L445–457 | `example_3_7_literal_fails_map_zero`, `example_3_7_literal_counterexample_nonvacuous`, `example37RepairedMap_properties`, `example_3_7_continuity_necessary` |
| Theorem 3.8 | L461–473 | `weighted_composition_polydiscHardy_to_polydiscHardy`, `weighted_composition_polydiscHInfty_to_polydiscHardy`, `weighted_composition_polydiscHardy_to_polydiscHInfty`, `weighted_composition_polydiscHInfty_to_polydiscHInfty` |
| Theorem 4.1 | L478–485 | `maouche_thm` |
| Theorem 4.2 (Section 4) | L493–503 | `multiplicative_gkz_hardy`, `multiplicative_gkz_diskHardySpace` |

## Source & Attribution

- **Title**: *A several variables Kowalski-Słodkowski theorem for topological spaces*
- **Author(s)**: Jaikishan, Sneh Lata, Dinesh Singh
- **Copyright**: Copyright © 2025 Jaikishan, Sneh Lata, Dinesh Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04131 (`arXiv:2410.04131v3`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
