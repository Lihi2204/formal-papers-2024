# Formalization of `arXiv:2403.04291`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Positivity preserving and mass conservative projection method for the Poisson-Nernst-Planck equation* by Fenghua Tong and Yongyong Cai (`arXiv:2403.04291`).

## Formalization Notes

Source: Fenghua Tong and Yongyong Cai, *Positivity preserving and mass conservative projection method for the Poisson-Nernst-Planck equation*, `arXiv:2403.04291` (`PNP_mp_arxiv.tex`).

None.

## Source & Attribution

- **Title**: *Positivity preserving and mass conservative projection method for the Poisson-Nernst-Planck equation*
- **Author(s)**: Fenghua Tong, Yongyong Cai
- **Copyright**: Copyright © 2024 Fenghua Tong, Yongyong Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04291 (`arXiv:2403.04291v1`, submitted 2024-03-07); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, constructions, lemmas, theorems, remarks, and Appendix KKT/semi-smooth Newton formulations in `PNP_mp_arxiv.tex` (Sections 1–4 and Appendix) are formalized in `namespace Papers.arxiv_2403_04291`, together with constructive non-vacuity and active-constraint witnesses in `Witnesses.lean`.
- **Non-theorem empirical scope**: Section 5 (`Numerical experiments`: Examples 5.1, 5.2, and 5.3) consists of floating-point numerical convergence tables, iteration-count histograms, and 2D/3D simulation plots, which are empirical benchmarks outside the mathematical theorem scope.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_04291.lean` | Umbrella module re-exporting all leaf modules |
| `Papers/arxiv_2403_04291/Grid.lean` | 2D periodic finite-difference grid, operators (`diffFwdX`, `diffBwdX`, `diffFwdY`, `diffBwdY`, `laplacianH`, `divAvgGrad`), norms, summation by parts (Lemma 2.1), discrete Poincaré/inverse/Sobolev inequalities, and elliptic linear solvers |
| `Papers/arxiv_2403_04291/Continuous.lean` | Continuous 2D periodic PNP PDE (`IsPeriodicPNPSolution`), electric potential energy (`electricEnergy`), periodic time-space regularity `C^{k_t}([0, T]; C^{k_s}_p(\Omega))` (`IsPeriodicTimeSpaceSmooth`), and mass conservation |
| `Papers/arxiv_2403_04291/Projection.lean` | Discrete $L^2$ and $H^1$ positivity-preserving mass-conservative projections (`l2Proj`, `h1Proj`), KKT characterizations (`IsL2KKT`, `IsH1KKT`), multiplier sign, stability/contraction, and Appendix water-filling & semi-smooth Newton systems (`l2SemiSmoothNewtonStep`, `h1SystemF1`, `h1SystemF2`, `h1GenJacobian`) |
| `Papers/arxiv_2403_04291/Truncation.lean` | Biased reference solutions (`refP`, `refN`, `refPhi`), composite trapezoidal quadrature bounds, spatial truncation bounds, and Lemma 3.2 (`lemma_local_truncation`) |
| `Papers/arxiv_2403_04291/TruncationH1.lean` | $C^5_p$ discrete $H^1$ first-step local truncation error bounds (`lemma_local_truncation_h1_step0`) and $H^1$ reference-interpolation bounds for CNFDP2 |
| `Papers/arxiv_2403_04291/SchemeL2.lean` | CNFDP scheme (`cnfdpSeq`, `IsCNFDPSolution`), unique solvability (`existsUnique_cnfdp_solution`), Lemma 2.2 (`cnfdp_multipliers_nonneg`), and Lemma 2.3 (`cnfdp_projection_energy_bound`) |
| `Papers/arxiv_2403_04291/SchemeH1.lean` | CNFDP2 scheme (`cnfdp2Seq`, `IsCNFDP2Solution`), unique solvability (`existsUnique_cnfdp2_solution`), Lemma 4.1 (`cnfdp2_multipliers_nonneg`), and Lemma 4.2 (`cnfdp2_projection_energy_bound`) |
| `Papers/arxiv_2403_04291/ErrorL2.lean` | Discrete $L^2$ error analysis for CNFDP: Lemma 3.3 (`lemma_l2_projection_error_contraction`), Lemma 3.4 (`lemma_nonlin_l2_bound`), Theorem 3.1 (`theorem_main_l2_convergence`), and Remark 3 (`remark_l2_additional_estimates`) |
| `Papers/arxiv_2403_04291/ErrorH1.lean` | Discrete $H^1$ error analysis for CNFDP2: Lemma 4.3 (`lemma_h1_projection_error_contraction`), discrete nonlinear $H^1$ estimates (`lemma_nonlin_h1_bound`), and Theorem 4.4 (`theorem_main_h1_convergence`) |
| `Papers/arxiv_2403_04291/Witnesses.lean` | Constructive non-vacuity instantiations of `IsPeriodicPNPSolution`, `theorem_main_l2_convergence`, `remark_l2_additional_estimates`, `theorem_main_h1_convergence`, active-constraint $L^2$/$H^1$ projections, and CNFDP/CNFDP2 solution sequences |

## Main Results Index

| Paper Item (`PNP_mp_arxiv.tex`) | Lean Declaration (`Papers.arxiv_2403_04291.*`) |
|:--- |:--- |
| Section 1 (Eqs. (1.1), (1.3), (1.7)) | `IsPeriodicPNPSolution`, `IsPeriodicPNPSolution.mass_conservation_p`, `IsPeriodicPNPSolution.mass_conservation_n`, `electricEnergy` |
| Lemma 2.1 | `summation_by_parts_laplacian`, `summation_by_parts_divAvgGrad` |
| Section 2.2 (CNFDP well-posedness, Remark 1 (Eq. (2.11)), Remark 2) | `cnfdpSeq`, `IsCNFDPSolution`, `existsUnique_cnfdp_solution`, `l2Proj_eq_piecewise` |
| Lemma 2.2 | `cnfdp_multipliers_eq`, `cnfdp_multipliers_nonneg` |
| Lemma 2.3 | `cnfdp_projection_energy_eq`, `cnfdp_projection_energy_bound` |
| Theorem 3.1 | `theorem_main_l2_convergence` |
| Lemma 3.2 | `lemma_local_truncation` |
| Lemma 3.3 | `lemma_l2_projection_error_contraction` |
| Lemma 3.4 | `lemma_nonlin_l2_bound` |
| Remark 3 | `remark_l2_additional_estimates` |
| Section 4 (CNFDP2 well-posedness) | `cnfdp2Seq`, `IsCNFDP2Solution`, `existsUnique_cnfdp2_solution` |
| Lemma 4.1 | `cnfdp2_multipliers_nonneg` |
| Lemma 4.2 | `cnfdp2_projection_energy_bound` |
| Lemma 4.3 | `lemma_h1_projection_error_contraction` |
| Theorem 4.4 | `theorem_main_h1_convergence` |
| Appendix (KKT water-filling & semi-smooth Newton) | `l2Proj_eq_piecewise`, `l2SemiSmoothNewtonStep`, `l2SemiSmoothNewtonStep_eq_root_of_active_eq`, `isH1KKT_iff_h1System`, `h1GenJacobian`, `h1GenJacobian_injective` |
