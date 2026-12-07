# Two-dimensional Brownian motion with dependent components: turning angle analysis

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model and analytical results in:
> Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomanska, Krzysztof Burnecki, and Diego Krapf,
> *Two-dimensional Brownian motion with dependent components: turning angle analysis*,
> `arXiv:2407.06374v4` (2025), DOI `10.1063/5.0227369`.

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled source text of `arXiv:2407.06374v4` (`_2025-01-29_article_revised_nored.tex`), together with the corresponding counterexamples and repairs formalized in Lean 4 under standard Lean axioms.

1. **Sign discrepancy in the general convolution integral (Section 3.2, eq. (16), `_2025-01-29_article_revised_nored.tex`, lines 302–308)**
   - **Compiled claim**: In Section 3.2, eq. (16) expresses $g_{\hat\phi}(\theta) = (p_\alpha * \overline{p}_{-\alpha})(\theta)$ for $\theta \in (-2\pi, 2\pi)$ as
     $$\frac{1-\rho^2}{4\pi^2} \int_{\max\{0,\theta\}}^{\min\{2\pi, 2\pi+\theta\}} \frac{1}{\cos^2(x)\sqrt{\frac{D_2}{D_1}} + \sin^2(x)\sqrt{\frac{D_1}{D_2}} - 2\rho\sin(x)\cos(x)} \times \frac{1}{\cos^2(\theta-x)\sqrt{\frac{D_2}{D_1}} + \sin^2(\theta-x)\sqrt{\frac{D_1}{D_2}} - 2\rho\sin(\theta-x)\cos(\theta-x)}\,\mathrm{d}x.$$
   - **Note**: Because $\overline{p}_{-\alpha}(y) = p_\alpha(-y)$ for $y \in (-2\pi, 0)$, substituting $y = \theta - x$ yields $p_\alpha(x - \theta)$, whose cross-term in $\theta - x$ carries $+2\rho\sin(\theta - x)\cos(\theta - x)$ rather than $-2\rho\sin(\theta - x)\cos(\theta - x)$ (consistent with the specialization $\overline{p}_{-\alpha}(\theta) = \frac{\sqrt{1-\rho^2}}{2\pi}\frac{1}{1+\rho\sin(2\theta)}$ and eq. (17)). Under the paper's standing assumptions $D_1, D_2 > 0$ and $\rho \in (-1, 1)$, the literal formula in eq. (16) disagrees with both $(p_\alpha * \overline{p}_{-\alpha})(\theta)$ and eq. (17): for example, at $D_1 = D_2 = 1$, $\rho = 1/2 \in (-1, 1)$, and $\theta = \pi \in (-2\pi, 2\pi)$, the literal formula gives a strictly smaller value than the true convolution.
   - **Formalization**: Both the true convolution `diffDensity` (repaired with $x - \theta$ / $+2\rho\sin(\theta - x)\cos(\theta - x)$) and the literal formula `paperLiteralDiffDensity` are formalized in `Papers/arxiv_2407_06374/TurningAngles.lean`, along with the proved counterexample `Papers.arxiv_2407_06374.paperLiteralDiffDensity_lt_diffDensity` (`paperLiteralDiffDensity 1 1 (1 / 2) Real.pi < diffDensity 1 1 (1 / 2) Real.pi`) and the specialized match `diffDensity_eq_self` to eq. (17).

## Source & Attribution

- **Title**: *Two-dimensional Brownian motion with dependent components: turning angle analysis*
- **Author(s)**: Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomanska, Krzysztof Burnecki, Diego Krapf
- **Copyright**: Copyright © 2025 Michał Balcerek, Adrian Pacheco-Pozo, Agnieszka Wyłomanska, Krzysztof Burnecki, Diego Krapf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06374 (`arXiv:2407.06374v4`); DOI: https://doi.org/10.1063/5.0227369; arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every** mathematical definition, equation, and analytical theorem in `arXiv:2407.06374v4` (Sections 2, 3, coordinate normalization in Section 4, and Section 5), using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, strictly inside `namespace Papers.arxiv_2407_06374`, and relying solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 4 empirical financial/polystyrene-bead data analyses and Monte Carlo histogram figures are empirical simulation/data material outside the theorem inventory; the coordinate standardization identity in Section 4 is formalized in `standardize_coords_eq`. See `## Formalization Notes` for the sign discrepancy in compiled eq. (16) and its formalized counterexample and repair.

## Module Map

- [`Papers/arxiv_2407_06374.lean`](Papers/arxiv_2407_06374/) — Root umbrella module importing all five paper modules.
- [`Model.lean`](Papers/arxiv_2407_06374/Model.lean) — Sections 2–3 (eqs. (1)–(8)) & Section 4 coordinate normalization:
  - Lower-triangular Cholesky factor `choleskyMatrix`, covariance matrix `covMatrix` (`A Aᵀ = Σ`), time-scaled covariance `timeCovMatrix`, and inverse `invCovMatrix`.
  - Correlated 2D Brownian motion `correlatedBM`, increments `bmIncrement`, and `unitIncrement`.
  - Increment autocovariance (`autocovariance_increment`, `unit_autocovariance_increment`), cross-covariance (`crosscovariance_increment`, `crosscovariance_increment_symm`), centered 2D multivariate Gaussian laws (`hasLaw_bmIncrement`, `hasLaw_correlatedBM`), independence of disjoint increments (`indepFun_bmIncrement_of_le`), mean square displacement (`mean_sq_displacement`), horizontal reflection sign reversal (`mirror_fst_negates_correlation`), rotational frame cross-covariance (`rotate_frame_crosscovariance`), and coordinate standardization (`standardize_coords_eq`).
- [`PolarAngles.lean`](Papers/arxiv_2407_06374/PolarAngles.lean) — Subsection 3.1 (eqs. (9)–(12)):
  - Polar angle `polarAngle` in `[0, 2π)` (`v = ‖v‖ • unitDir (polarAngle v)`, eq. (9)), `bmPolarAngle`, `incrementPolarAngle`, and `unitIncrementPolarAngle`.
  - Matrix polar density `polarAngleMatrixDensity` (eq. (10)), explicit time-independent density `polarAngleExplicit` (eq. (11)), `polarAngleMatrixDensity_eq_polarAngleExplicit`, equal-diffusivity form `polarAngleExplicit_eq_self` (eq. (12)), and `π`-periodicity.
  - Polar-coordinate integration (`hasLaw_polarAngle`, `hasPDF_polarAngle`), probability normalization (`lintegral_polarAnglePDF_eq_one`, `integral_polarAnglePDF_eq_one`), process/increment laws (`hasLaw_bmPolarAngle`, `hasLaw_incrementPolarAngle`), and mutual independence of unit-step increment polar angles (`iIndepFun_unitIncrementPolarAngle`).
- [`TurningAngles.lean`](Papers/arxiv_2407_06374/TurningAngles.lean) — Subsection 3.2 (eqs. (13)–(19) geometry & analytic densities):
  - Turning angle `turningAngle` in `[0, π]` (`cos_turningAngle`, eq. (13)), `bmTurningAngle`, `unitTurningAngle`, planar rotation invariance (`turningAngle_planarRot`, `unitTurningAngle_planarRot`), piecewise difference relation (`turningAngle_eq_piecewise`, eq. (14)), and modulo-`π` reduction `modPi` / `modTurningAngle` (eq. (15)).
  - Reflected density `negPolarAnglePDF`, convolution difference density `diffDensity` (`diffDensity_eq_full_convolution`, `diffDensity_eq_self` for eq. (17)), folded turning-angle density `turningAngleExplicit` / `turningAnglePDF` (eq. (18)), symmetry about `π / 2` (`turningAngleExplicit_pi_sub`), isotropic uniform density `1 / π` (eq. (19), `diffDensity_isotropic`, `turningAngleExplicit_isotropic`), and the eq. (16) counterexample `paperLiteralDiffDensity_lt_diffDensity`.
- [`TurningAngleLaws.lean`](Papers/arxiv_2407_06374/TurningAngleLaws.lean) — Subsection 3.2 probabilistic turning-angle theorems:
  - Convolution law of `α_{t+1}^Δ - α_t^Δ` (`hasLaw_unitIncrementPolarAngle_sub`), folded laws of `ϕ̂_t` (`hasLaw_modTurningAngle`) and `ϕ_t` (`hasLaw_unitTurningAngle`), equality in law (`map_unitTurningAngle_eq_modTurningAngle`), isotropic uniform `(0, π)` law (`hasLaw_unitTurningAngle_isotropic`), time stationarity, and distributional rotation invariance (`hasLaw_unitTurningAngle_planarRot`).
- [`TimeVarying.lean`](Papers/arxiv_2407_06374/TimeVarying.lean) — Section 5 (eq. (20) & change-point correlation) + non-vacuity witnesses:
  - Predictable time-varying correlation `timeVaryingCorrelatedBM` via Itô stochastic integration, martingale cross-covariation `martingale_timeVaryingCorrelatedBM_mul_sub` (eq. (20)), continuous-time covariance formula, and MSD invariance.
  - Stepwise-constant change-point correlation `stepCorrelation` and `changePointBM`: indistinguishability from the Itô construction, regime-wise Gaussian increment laws and Pearson correlations before and after `t₀`, exact integral cross-covariance `cov_changePointBM_eq_integral`, and concrete intended-domain non-vacuity witnesses on `piGluedWienerMeasure (Fin 2)` (`intendedDomain_piGluedWiener_witness`, `paper_example_piGluedWiener_witness`).
