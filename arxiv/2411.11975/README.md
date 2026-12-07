# Examples in Discrete Iteration of Arbitrary Intervals of Slopes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manuel D. Contreras, Francisco J. Cruz-Zamorano, and Luis Rodríguez-Piazza, *Examples in Discrete Iteration of Arbitrary Intervals of Slopes* ([arXiv:2411.11975v1](https://arxiv.org/abs/2411.11975), 2024-11-18).

## Source & Attribution

- **Title**: *Examples in Discrete Iteration of Arbitrary Intervals of Slopes*
- **Author(s)**: Manuel D. Contreras, Francisco J. Cruz-Zamorano, Luis Rodríguez-Piazza
- **Copyright**: Copyright © 2024 Manuel D. Contreras, Francisco J. Cruz-Zamorano, Luis Rodríguez-Piazza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11975 (`arXiv:2411.11975v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For a holomorphic self-map $f : \mathbb{H} \to \mathbb{H}$ of the upper half-plane (or equivalently a non-elliptic holomorphic self-map of the unit disc $\mathbb{D}$ conjugated via a Cayley transform to have Denjoy–Wolff point $\infty$), the **interval of slopes** of an orbit $(f^n(z_0))_{n \ge 0}$ is the set $\mathrm{Slope}[f, z_0] \subseteq [0, \pi]$ of cluster points of $(\arg f^n(z_0))_{n \ge 0}$.

When $f$ is parabolic with zero hyperbolic step, $\mathrm{Slope}[f, z_0]$ is a non-empty compact interval $[a, b] \subseteq [0, \pi]$ independent of $z_0 \in \mathbb{H}$. Contreras, Cruz-Zamorano, and Rodríguez-Piazza prove that **every** closed interval $[a, b] \subseteq [0, \pi]$ arises in this way:

1. **Degenerate cases ($a = b$ and $[a, b] = [0, \pi]$):** Explicit parabolic zero-hyperbolic-step self-maps realize singleton intervals $\{a\}$ (`z ↦ z + exp(i a)` for $a \in (0, \pi)$, while $a \in \{0, \pi\}$ use dedicated zero-step constructions `slopeZeroMap` and `slopePiMap` in `ParabolicCriteria.lean` since `z ↦ z ± 1` has positive hyperbolic step) and the full interval $[0, \pi]$.
2. **Non-degenerate intervals $[a, b] \subsetneq [0, \pi]$:** Writing $\theta = (b - a)/2 \in (0, \pi/2)$ and $\varphi = a + \theta \in (0, \pi)$, one constructs an explicit series
   $$p(z) = \sum_{k=0}^\infty \frac{a_k e^{i \theta_k}}{(z + \gamma_k)^{\varepsilon_k}}$$
   and perturbed identity $F(z) = z + p(z)$ preserving the sector $\{|\arg z| < \theta\}$ and rotated half-planes, then conjugates $f(w) = e^{i\varphi} F(e^{-i\varphi} w)$ to obtain a parabolic self-map of $\mathbb{H}$ of zero hyperbolic step with Denjoy–Wolff point $\infty$ and $\mathrm{Slope}[f, z] = [a, b]$ for every $z \in \mathbb{H}$.
3. **Boundary angular regularity:** Under a logarithmic and inverse-exponent summability condition on $(a_k, \gamma_k, \varepsilon_k)$, the Herglotz measure $\mu$ of $f$ is absolutely continuous with respect to Lebesgue measure with finite first moment $\int_{\mathbb{R}} |t| \, d\mu(t) < \infty$ and drift $\beta = \int_{\mathbb{R}} t \, d\mu(t)$, placing the Cayley-conjugated disc self-map in the second-order angular regularity class $C_A^2(\tau)$ at every boundary point $\tau \in \partial\mathbb{D}$.

## Module Structure

- [`Papers/arxiv_2411_11975.lean`](Papers/arxiv_2411_11975/): Root umbrella importing and re-exporting all nine formalization modules.
- [`Papers/arxiv_2411_11975/Basic.lean`](Papers/arxiv_2411_11975/Basic.lean): Cayley conjugation between $\mathbb{D}$ and $\mathbb{H}$, Denjoy–Wolff theorem, slope set `slopeSet`, hyperbolic distance and hyperbolic step classification, and the compact slope-interval theorem for parabolic zero-hyperbolic-step maps.
- [`Papers/arxiv_2411_11975/HerglotzRepresentation.lean`](Papers/arxiv_2411_11975/HerglotzRepresentation.lean): General Herglotz representation on $\mathbb{H}$ and parabolic Herglotz characterization.
- [`Papers/arxiv_2411_11975/ParabolicCriteria.lean`](Papers/arxiv_2411_11975/ParabolicCriteria.lean): Parabolicity and zero-hyperbolic-step criteria, polar-form estimates, and singleton slope examples $\mathrm{Slope}[f, z] = \{a\}$.
- [`Papers/arxiv_2411_11975/FullInterval.lean`](Papers/arxiv_2411_11975/FullInterval.lean): Explicit parabolic zero-hyperbolic-step self-map realizing the full slope interval $\mathrm{Slope}[f, z] = [0, \pi]$.
- [`Papers/arxiv_2411_11975/SeriesConstruction.lean`](Papers/arxiv_2411_11975/SeriesConstruction.lean): Sector and half-plane definitions, parameter record `SlopeSeriesParams` (`\label{cond:all-positive}`–`\label{cond:big-gamma}`), small-argument condition `HasSmallArgCond`, explicit coefficient witness (`\label{ex:coefficients-arbitrary-slope}` and `\label{cond:sum-for-l1}`), holomorphicity and sector invariance, and boundary growth estimates.
- [`Papers/arxiv_2411_11975/OrbitSlopes.lean`](Papers/arxiv_2411_11975/OrbitSlopes.lean): Trapezium orbit trapping and existence of subsequences with limit slopes $\pm \theta$.
- [`Papers/arxiv_2411_11975/AngularRegularity.lean`](Papers/arxiv_2411_11975/AngularRegularity.lean): Angular regularity classes $C_A^p(\tau)$, Julia–Wolff–Carathéodory $C_A^1(\tau)$ consequence, finite first-moment criterion for $C_A^2(\tau)$ (Proposition 3.4), and Lebesgue density formula for Herglotz measures.
- [`Papers/arxiv_2411_11975/MainTheorem.lean`](Papers/arxiv_2411_11975/MainTheorem.lean): Rotated conjugated self-map, arbitrary non-degenerate slope construction, and the general realizability theorem for all $[a, b] \subseteq [0, \pi]$.
- [`Papers/arxiv_2411_11975/ExampleRegularity.lean`](Papers/arxiv_2411_11975/ExampleRegularity.lean): Full slit-plane holomorphicity, general half-plane invariance, Herglotz density and first-moment identity, $C_A^2(\tau)$ regularity corollary, and joint non-vacuity on $[ \pi / 6, \pi / 3 ]$.

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2411_11975`.

| Source Reference (`main.tex`) | Lean 4 Declaration | Module |
| --- | --- | --- |
| Cayley conjugation $\mathbb{D} \leftrightarrow \mathbb{H}$ | `cayleyToUHP`, `cayleyFromUHP`, `iterate_cayleyConj` | `Basic.lean` |
| Theorem (`\label{thm:DW}`, Denjoy–Wolff) | `denjoy_wolff_disc` | `Basic.lean` |
| Definition of $\mathrm{Slope}[f, z_0]$ | `slopeSet` | `Basic.lean` |
| Hyperbolic distance & hyperbolic step | `uhpHyperbolicDist`, `uhpHyperbolicStep`, `IsZeroHyperbolicStep`, `IsUHPParabolic` | `Basic.lean` |
| Theorem (`\label{thm:slope-0hs}`, compact slope interval) | `slopeSet_eq_Icc_of_isUHPParabolic_isZeroHyperbolicStep` | `Basic.lean` |
| Theorem (`\label{thm:Herglotz-general}`, general Herglotz) | `herglotzGeneralExpr`, `IsRepresentedByPair`, `existsUnique_herglotz_representation` | `HerglotzRepresentation.lean` |
| Theorem (`\label{thm:Herglotz}`, parabolic Herglotz) | `isUHPParabolic_iff_exists_herglotz` | `HerglotzRepresentation.lean` |
| Parabolic & zero-step criteria; singleton $\mathrm{Slope}[f, z] = \{a\}$ | `isUHPParabolic_of_bounded_im_pos`, `uhpHyperbolicStep_eq_zero_of_subseq_im_atTop`, `exists_parabolic_zeroStep_slopeSet_singleton` | `ParabolicCriteria.lean` |
| Full interval case $\mathrm{Slope}[f, z] = [0, \pi]$ | `exists_parabolic_zeroStep_slopeSet_full` | `FullInterval.lean` |
| Parameter hypotheses (`\label{cond:all-positive}`–`\label{cond:big-gamma}`) & series $p, F$ | `openCone`, `rotatedHalfPlane`, `deltaConst`, `SlopeSeriesParams`, `HasSmallArgCond`, `seriesTerm`, `seriesMap`, `perturbedIdMap` | `SeriesConstruction.lean` |
| Summability condition & Example | `HasLogAndInvEpsSummable`, `exists_slopeSeriesParams_example` | `SeriesConstruction.lean` |
| Remark (`\label{remark:p-is-holomorphic}`, holomorphicity of $p$) | `differentiableOn_seriesMap_slitPlane_shifted`, `differentiableOn_seriesMap_slitPlane`, `slitPlane_shifted_eq_compl_Iic`, `differentiableOn_seriesMap_compl_Iic` | `SeriesConstruction.lean`, `ExampleRegularity.lean` |
| Lemma (`\label{lemma:invariant-angle}`, sector invariance of $p$) | `seriesMap_mapsTo_openCone` | `SeriesConstruction.lean` |
| Remark (`\label{remark:F-self-map}`, half-plane invariance of $F$) | `perturbedIdMap_mapsTo_openCone`, `perturbedIdMap_mapsTo_rotatedHalfPlane`, `perturbedIdMap_mapsTo_halfPlane` | `SeriesConstruction.lean`, `ExampleRegularity.lean` |
| Boundary growth estimate | `norm_seriesMap_le_of_im_rot_nonneg`, `tendsto_seriesMap_zero_along_rotated_I`, `norm_conjugatedSlopeMap_sub_id_le` | `SeriesConstruction.lean`, `MainTheorem.lean` |
| Orbit trapping & Lemma | `trapeziumRegion`, `orbit_mem_openCone`, `orbit_re_step_le`, `lower_estimate_norm_seriesTerm`, `slope_step_ge_tan_of_mem_trapezium`, `exists_subseq_arg_tendsto_pm_theta` | `OrbitSlopes.lean` |
| Conjugated self-map | `conjugatedSlopeMap`, `conjugatedSlopeMap_properties` | `MainTheorem.lean` |
| Theorem | `exists_arbitrary_slope_example` | `MainTheorem.lean` |
| Main Theorem (`\label{thm:arbitrary-slope}`, all $[a, b] \subseteq [0, \pi]$) | `exists_parabolic_zeroStep_slopeSet_Icc` | `MainTheorem.lean` |
| Angular classes $C_A^p(\tau)$ & $C_A^1(\tau)$ JWC consequence | `IsAngularClassAt`, `isAngularClassAt_one_of_hasAngularDerivAt`, `isAngularClassAt_one_of_isNonEllipticDiscSelfMap` | `AngularRegularity.lean` |
| Proposition 3.4 ($C_A^2(\tau)$ from finite first Herglotz moment) & Herglotz density | `sub_id_eq_shift_add_integral_of_integrable_abs`, `beta_eq_integral_id_of_tendsto_sub_id_zero`, `isAngularClassAt_two_of_integrable_abs`, `herglotz_measure_eq_withDensity_of_bounded_continuousOn` | `AngularRegularity.lean` |
| Proposition (`\label{prop:regularity-example-slope}`, $\mu \ll \mathrm{Leb}$, $\int \|t\|\,d\mu < \infty$, $\beta = \int t\,d\mu$) | `herglotz_measure_eq_withDensity_conjugatedSlopeMap`, `integrable_abs_and_beta_eq_integral_conjugatedSlopeMap`, `regularity_example_slope` | `ExampleRegularity.lean` |
| $C_A^2(\tau)$ regularity corollary & joint intended-domain witness | `isAngularClassAt_two_conjugatedSlopeMap`, `exists_regular_arbitrary_slope_example`, `intended_domain_nonvacuity` | `ExampleRegularity.lean` |

## Formalization Notes

None.
