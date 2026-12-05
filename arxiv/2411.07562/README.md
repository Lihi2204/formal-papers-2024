# Thermodynamic consistency and structure-preservation in summation by parts methods for the moist compressible Euler equations

Lean 4 formalization of **Kieran Ricardo, David Lee, and Kenneth Duru**, *"Thermodynamic consistency and structure-preservation in summation by parts methods for the moist compressible Euler equations"* (`arXiv:2411.07562v1`, https://arxiv.org/abs/2411.07562).

## Scope

All analytical definitions, constructions, lemmas, and theorems in Sections 2–5 and Appendices A–B of `arXiv:2411.07562v1` are formalized in `namespace Papers.arxiv_2411_07562` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on canonical tensor-product Gauss–Lobatto–Legendre (GLL) summation-by-parts (SBP) and discontinuous Galerkin spectral element (DG-SEM) carriers in `PaperLib.NumericalAnalysis.SummationByParts` (`Operator` and `CurvilinearTensor`) together with `Mathlib`.

Section 6 of `arXiv:2411.07562v1` reports numerical test-case simulations (rising thermal bubble, Robert smooth bubble, and moist gravity wave) rather than mathematical theorems or proofs and is therefore outside the scope of the Lean formalization.

## Module Structure

| Module | Paper Section(s) | Main Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2411_07562.lean`](Papers/arxiv_2411_07562/) | Umbrella | Re-exports all four formalization modules under `Papers.arxiv_2411_07562`. |
| [`Thermodynamics.lean`](Papers/arxiv_2411_07562/Thermodynamics.lean) | Sections 2.2, 3; Appendices A.1–A.3, B | Four-component moist thermodynamics (`MoistThermoConstants`, `standardMoistConstants`), Legendre duality (`dryInternalEnergy`, `vapourInternalEnergy`, `liquidInternalEnergy`, `iceInternalEnergy` and entropies/Gibbs potentials), combined equilibrium potential $u(\rho, \eta, q^d, q^v, q^l, q^i)$ and partial derivatives ($\partial u/\partial \eta = T$, $\partial u/\partial \rho = p/\rho^2$, $\partial u/\partial q^j = g^j$, constrained phase derivatives $g^l - g^v$, $g^i - g^v$), triple-point equilibrium (`triplePoint_temperature_iff`, `vapourGibbs_T0_eq_zero_iff`, `triplePoint_condensate_fractions`), and pressure-gradient decomposition (`pressure_grad_decomp`). |
| [`ContinuousEuler.lean`](Papers/arxiv_2411_07562/ContinuousEuler.lean) | Section 2 (Theorems 2.1 & 2.2) | 2D moist compressible Euler equations in pressure-gradient, skew-symmetric, and split skew-symmetric forms (`isPressureGradEulerSolution_iff_isSkewSymmetricEulerSolution`, `isSkewSymmetricEulerSolution_iff_isSplitSkewEulerSolution`), continuous energy conservation $\mathrm{d}\mathcal{E}/\mathrm{d}t = 0$ (`hasDerivAt_totalEnergy_eq_zero`, `totalEnergy_eq_of_nonneg`), and continuous entropy and water variance conservation $\mathrm{d}\mathcal{Y}/\mathrm{d}t = \mathrm{d}\mathcal{Z}/\mathrm{d}t = 0$ (`hasDerivAt_totalEntropyVariance_eq_zero`, `hasDerivAt_totalWaterVariance_eq_zero`). |
| [`DiscreteDG.lean`](Papers/arxiv_2411_07562/DiscreteDG.lean) | Section 4 (Lemma 4.1) | Curvilinear quadrilateral GLL elements (`CurvilinearElement2D`), discrete divergence/gradient/curl (`discreteDiv`, `discreteGrad`, `discreteCurl`), element-wise summation-by-parts (`elem_sbp_property`, Lemma 4.1), conforming multi-element boundary decomposition (`ConformingMesh2D`, `sum_facets_eq_wall_add_interior`, `sum_elemBoundaryInner_eq_wall_add_interior`), numerical interface and wall fluxes (`numFlux*`, `wallFlux*`), and strong-form semi-discrete DG-SEM equations (`IsSemiDiscreteDGSolution`). |
| [`DiscreteStability.lean`](Papers/arxiv_2411_07562/DiscreteStability.lean) | Section 5 (Theorems 5.1, 5.2, 5.3) | Semi-discrete conservation of total mass, entropy, and water (`globalMassRate_eq_zero`, `globalEntropyRate_eq_zero`, `globalWaterRate_eq_zero`, Theorem 5.1); semi-discrete energy rate identity, energy stability $\mathcal{E}_t \le 0$ for $\alpha, \gamma \ge 0$, and energy conservation $\mathcal{E}_t = 0$ for $\alpha = \gamma = 0$ (`globalEnergyRate_eq`, `globalEnergyRate_nonpos`, `globalEnergyRate_eq_zero`, Theorem 5.2); semi-discrete entropy and water variance stability $\mathcal{Y}_t, \mathcal{Z}_t \le 0$ for $\beta \ge 0$ and conservation for $\beta = 0$ (`globalEntropyVarianceRate_nonpos`, `globalWaterVarianceRate_nonpos`, Theorem 5.3); and a concrete 2-element $P = 1$ non-vacuity and strict-dissipation witness. |

## Source & Attribution

- **Title**: *Thermodynamic consistency and structure-preservation in summation by parts methods for the moist compressible Euler equations*
- **Author(s)**: Kieran Ricardo, David Lee, Kenneth Duru
- **Copyright**: Copyright © 2024 Kieran Ricardo, David Lee, Kenneth Duru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07562 (`arXiv:2411.07562v1`); arXiv physics.ao-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
