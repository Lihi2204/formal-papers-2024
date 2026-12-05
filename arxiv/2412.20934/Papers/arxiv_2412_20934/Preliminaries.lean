module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20934.DomainsAndDensities
public import Papers.arxiv_2412_20934.SpectrumAndOptimality

/-!
# Preliminaries on Fokker–Planck Equations, Sturm–Liouville Spectrum, and Optimality Conditions

This umbrella module re-exports `Papers.arxiv_2412_20934.DomainsAndDensities` and
`Papers.arxiv_2412_20934.SpectrumAndOptimality` covering the real-interval, stationary-density,
reversible-diffusion, Sturm–Liouville spectral, Rayleigh variational, and Euler–Lagrange /
Appendix A foundations of Saber Jafarizadeh, "Optimal Diffusion Processes" (`arXiv:2412.20934v1`,
`Diffusion_Process_ArXiv_Format.tex`, Sections 2–4 and Appendix A).

## Main declarations

* `Papers.arxiv_2412_20934.openInterval`, `Papers.arxiv_2412_20934.rightFilter`,
  `Papers.arxiv_2412_20934.leftFilter`: extended-real open intervals $(x_1, x_2)$ and boundary
  approach filters.
* `Papers.arxiv_2412_20934.IsStationaryDensityOn`,
  `Papers.arxiv_2412_20934.stationaryMeasure`, `Papers.arxiv_2412_20934.firstMoment`,
  `Papers.arxiv_2412_20934.secondMoment`, `Papers.arxiv_2412_20934.stationaryVariance`,
  `Papers.arxiv_2412_20934.cdfOn`: stationary probability densities, moments, and CDFs.
* `Papers.arxiv_2412_20934.IsReversibleDiffusionOn`,
  `Papers.arxiv_2412_20934.IsSturmLiouvilleEigenpair`,
  `Papers.arxiv_2412_20934.IsGeneratorEigenpair`,
  `Papers.arxiv_2412_20934.IsAdmissibleTestFn`, `Papers.arxiv_2412_20934.rayleighQuotient`,
  `Papers.arxiv_2412_20934.spectralGap`: reversible diffusions and Sturm–Liouville spectrum.
* `Papers.arxiv_2412_20934.eulerLagrange_multiplier_eq_zero`,
  `Papers.arxiv_2412_20934.optimal_eigenfn_eq`, `Papers.arxiv_2412_20934.optimal_drift_eq`,
  `Papers.arxiv_2412_20934.optimal_eigenvalue_eq`: Euler–Lagrange and Appendix A optimality
  identities.

## Source correspondence

Corresponds to `Diffusion_Process_ArXiv_Format.tex`
(`arXiv:2412.20934v1`), Sections 2–4 and Appendix A.

## Formalization Notes

None.
-/
