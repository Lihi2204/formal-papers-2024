# Spatial Segregation Across Travelling Fronts in Heterogeneous Cell Populations

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Spatial segregation across travelling fronts in individual-based and
continuum models for the growth of heterogeneous cell populations* by José A. Carrillo, Tommaso
Lorenzi, and Fiona R. Macfarlane (`arXiv:2412.08535v3`, revised source dated `2025-04-03`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Spatial segregation across travelling fronts in individual-based and continuum models for the growth of heterogeneous cell populations*
- **Authors**: José A. Carrillo, Tommaso Lorenzi, and Fiona R. Macfarlane
- **Copyright**: Copyright © 2025 José A. Carrillo, Tommaso Lorenzi, and Fiona R. Macfarlane (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2412.08535 (`arXiv:2412.08535v3`, `2025-04-03`, `math.AP`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode)
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All analytical definitions, derivations, remarks, and theorems of `arXiv:2412.08535v3` are
formalized inside `namespace Papers.arxiv_2412_08535` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems or conditional hypotheses:

- **Individual-based model and continuum limit (Sections 1.2, 2.1, 2.2; Appendix A)**: lattice
  cell density, weighted cellular pressure, pressure-regulated branching probabilities
  (`divisionProb`, `deathProb`, `quiescenceProb`), pressure-gradient biased movement probabilities
  (`moveProb`, `stayProb`), exact discrete mass-balance decomposition (`balanceUpdate_sub_self_eq`),
  second-order upwind flux convergence (`tendsto_movementFluxOp_div_sq`), continuum PDE limit
  (`tendsto_balanceUpdate_continuumLimit`, `hasDerivAt_continuumLimit_of_balanceUpdate`), mobility
  ordering under scaling (`strictMono_mobility_of_tendsto`, `gammaFromMobility`), and reduction of
  the continuum PDE system to travelling-wave ODEs (`isHeterogeneousCellPDESolution_travellingWave`).
- **Segregated travelling-wave analysis (Section 3; Theorem 1; Remarks 2–4; Appendix B)**:
  existence, explicit front geometry, flux-preserving pressure kinks, density jump ratios, and
  global uniqueness of spatially segregated travelling-wave solutions `(c, z, n, p)` across arbitrary
  `I ≥ 2` phenotypes (`segregated_travelling_wave_exists`, `segregated_travelling_wave_unique`),
  including singular dissipative phase-plane ODE existence and comparison on `(0, p̄]`, strict
  antitonicity of the rear boundary pressure `c ↦ p(0⁻)` (`rearTWProfile_zero_strictAnti_c`), and
  distributional Rankine–Hugoniot kink deduction across all interior interfaces
  (`hasPressureKinks_of_weakTW`).
- **Concrete growth law and baseline configurations (Sections 4.1 and 4.3)**: pressure-regulated
  arctangent net growth rate `arctanGrowth`, analytical wave-speed formula from `p(0)`
  (`IsSegregatedTravellingWave.waveSpeed_eq_sq_div`), and complete individual-based probability
  admissibility together with travelling-wave existence and uniqueness for the three-phenotype
  (`I = 3`) and four-phenotype (`I = 4`) baseline parameter sets.
- **Outside formalization scope**: empirical MATLAB simulation plots comparing numerical runs
  (Sections 4.2–4.3) and the finite-volume MUSCL discretization summary (Appendix C), which contain
  no mathematical theorems.

## Module Structure

| Module | Paper Sections | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_08535/ContinuumLimit.lean` | Sec. 1.2, 2.1, 2.2, 3, 4.1; App. A | `cellularPressure`, `divisionProb`, `deathProb`, `quiescenceProb`, `moveProb`, `stayProb`, `balanceUpdate`, `balanceUpdate_sub_self_eq`, `tendsto_balanceUpdate_continuumLimit`, `hasDerivAt_continuumLimit_of_balanceUpdate`, `strictMono_mobility_of_tendsto`, `gammaFromMobility`, `IsContinuumPDESolution`, `IsHeterogeneousCellPDESolution`, `IsTravellingWaveODESolution`, `isHeterogeneousCellPDESolution_travellingWave` |
| `Papers/arxiv_2412_08535/SingularFlux.lean` | Sec. 3 (Steps 1, 8); App. B | `IsSingularFluxSol`, `IsSingularFluxSolOn`, `eqOn_of_isSingularFluxSol`, `isSingularFluxSol_strictAnti_param`, `isSingularFluxSol_energy`, `isSingularFluxSol_le_linear` |
| `Papers/arxiv_2412_08535/SingularFluxExistence.lean` | Sec. 3 (Step 1) | `exists_isSingularFluxSol`, `singularFluxSol`, `singularFluxSol_pos`, `singularFluxSol_hasDerivAt`, `singularFluxSol_strictAnti_param` |
| `Papers/arxiv_2412_08535/PhasePlane.lean` | Sec. 3 (Steps 1, 8); App. B | `rearForcing`, `rearFlux`, `shootingDefect`, `rearFlux_strictAnti_c`, `shootingDefect_strictMono_p`, `shootingDefect_strictMono_c`, `continuousOn_shootingDefect`, `exists_shootingDefect_neg_of_small`, `exists_shootingDefect_pos_of_large` |
| `Papers/arxiv_2412_08535/RearProfile.lean` | Sec. 3 (Step 1) | `rearTimeOfFlight`, `rearPressure`, `strictAntiOn_rearPressure`, `tendsto_rearPressure_atBot`, `rearPressure_ode`, `hasDerivWithinAt_rearPressure_Iic_zero_of_shootingDefect_eq_zero` |
| `Papers/arxiv_2412_08535/RearUniqueness.lean` | Sec. 3 (Step 8); App. B | `IsRearTWProfile`, `isRearTWProfile_rearPressure`, `eq_rearPressure_of_isRearTWProfile`, `shootingDefect_zero_strictAnti_c`, `rearTWProfile_zero_strictAnti_c` |
| `Papers/arxiv_2412_08535/SegregatedSupport.lean` | Sec. 3 (Rem. 2, Rem. 4) | `segOpenInterval`, `segHalfOpenInterval`, `IsSegregatedDensity`, `IsClassicalTWOnOpen`, `IsWeakTWSolution`, `HasPressureKinks`, `HasPressureKinks.not_differentiableAt`, `HasPressureKinks.abs_derivWithin_Ioi_lt` |
| `Papers/arxiv_2412_08535/RightFront.lean` | Sec. 3 (Steps 1, 5–7); Sec. 4.3 | `tailMassSum`, `totalRightWeightedMass`, `interfacePressure`, `waveSpeed_eq_sq_div`, `interfaceGap`, `interfacePos`, `rightPressure`, `strictAntiOn_rightPressure`, `integral_rightPressure_on_seg` |
| `Papers/arxiv_2412_08535/RightFrontUniqueness.lean` | Sec. 3 (Steps 2–4, 6–7; Rem. 3) | `deriv_eq_neg_div_on_seg`, `eq_interfacePressure_and_interfacePos`, `leftDeriv_zero_eq_neg_div`, `hasPressureKinks_of_weakTW`, `interface_density_ratio` |
| `Papers/arxiv_2412_08535/CoupledShooting.lean` | Sec. 3 (Steps 1, 8) | `criticalWaveSpeed`, `coupledShootingDefect`, `existsUnique_coupledShootingDefect_zero`, `travellingWaveSpeed`, `travellingWaveSpeed_pos`, `eq_travellingWaveSpeed_of_coupledShootingDefect_zero` |
| `Papers/arxiv_2412_08535/TravellingWaveProfile.lean` | Sec. 3 (Steps 1–7) | `travellingWaveInterfaces`, `travellingWavePressure`, `travellingWaveDensity`, `continuous_travellingWavePressure`, `strictAntiOn_travellingWavePressure`, `isSegregatedDensity_travellingWaveDensity`, `integral_travellingWaveDensity`, `isClassicalTWOnOpen_travellingWave` |
| `Papers/arxiv_2412_08535/TravellingWave.lean` | Sec. 3 (Theorem 1, Steps 1–8) | `isTravellingWaveODESolution_travellingWave`, `isWeakTWSolution_travellingWave`, `hasPressureKinks_travellingWavePressure`, `IsSegregatedTravellingWave`, `segregated_travelling_wave_exists`, `segregated_travelling_wave_unique` |
| `Papers/arxiv_2412_08535/ArctanGrowth.lean` | Sec. 4.1, 4.3 | `arctanGrowth`, `IsSegregatedTravellingWave.waveSpeed_eq_sq_div`, `segregated_travelling_wave_exists_arctanGrowth`, `segregated_travelling_wave_unique_arctanGrowth`, `baseline_ibm_admissible_three`, `baseline_ibm_admissible_four`, `baseline_segregated_travelling_wave_three`, `baseline_segregated_travelling_wave_four` |
