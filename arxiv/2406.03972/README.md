# Eigenpath Traversal by Poisson-Distributed Phase Randomisation (`arXiv:2406.03972`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Joseph
Cunningham and Jérémie Roland, *"Eigenpath traversal by Poisson-distributed phase randomisation"*
(`arXiv:2406.03972v1`, DOI: `10.4230/LIPIcs.TQC.2024.7`), proved unconditionally under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. Every
definition, algorithm, proposition, lemma, theorem, and corollary in the source paper
(`main.tex`, Sections 1–4 and Appendices A–C) is formalized in `namespace Papers.arxiv_2406_03972`
and exported through `Papers/arxiv_2406_03972.lean`, with one algebraic correction to Theorem 14's
printed query-complexity formula documented with a public counterexample in `## Formalization Notes`
below.

## Source & Attribution

- **Title**: *Eigenpath traversal by Poisson-distributed phase randomisation*
- **Author(s)**: Joseph Cunningham, Jérémie Roland
- **Copyright**: Copyright © 2024 Joseph Cunningham, Jérémie Roland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03972 (`arXiv:2406.03972v1`, 2024-06-06); DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical carriers and theorems from `Mathlib`, `TauCeti`,
and `CslibFrontier` without duplicating upstream definitions:

- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.Quantum.DensityMatrix` (`Cslib.Quantum.IsDensityMatrix`)
  - `CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing`
  - `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace` (`Matrix.PosSemidef.trace_mul_nonneg`)
  - `CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition`
- **`TauCeti`**:
  - `TauCeti.Analysis.Matrix.L2OpNorm`
  - `TauCeti.Analysis.Normed.Algebra.MatrixExponential`
  - `TauCeti.Analysis.Fourier.LpSpace`
  - `TauCeti.Analysis.Contour.Winding.Number.Circle.Basic`
  - `TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral`
- **`Mathlib`**: Hermitian spectral theorem (`Matrix.IsHermitian.spectral_theorem`), `ℓ²` operator
  norm (`Matrix.Norms.L2Operator`), trace norm (`Matrix.traceNorm`), unitary group
  (`Matrix.unitaryGroup`), matrix exponential (`NormedSpace.exp`), Chebyshev polynomials
  (`Polynomial.Chebyshev`), Fourier analysis, measure theory, and `intervalIntegral`/`ContDiffOn`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2406_03972.lean` | Public barrel re-exporting all 17 submodules |
| `Papers/arxiv_2406_03972/Defs.lean` | Orthogonal projectors, spectral eigenprojectors, trace/op-norm inequalities, `SpectralAssumptions` |
| `Papers/arxiv_2406_03972/ProjectorBounds.lean` | Riesz projector regularity and derivative bounds (Lemma 3, Appendix A) |
| `Papers/arxiv_2406_03972/PhaseRandomisationKernel.lean` | Windowed Sobolev/Gagliardo kernel giving the exact phase-randomisation constant `t₀ = 2.32132` |
| `Papers/arxiv_2406_03972/PhaseRandomisation.lean` | Phase-randomisation probability measure and dephasing channel (Proposition 1) |
| `Papers/arxiv_2406_03972/ErrorBound.lean` | Marginalized Poisson ODE (Algorithm 1), existence/uniqueness, Lemma 2, and sharp variation-of-constants bound |
| `Papers/arxiv_2406_03972/MainTheorems.lean` | Constant-rate and gap-adaptive eigenpath traversal (Theorems 4–5, Corollary 1) |
| `Papers/arxiv_2406_03972/LCU.lean` | Large-ancilla and two-qubit-ancilla LCU circuits (Lemmas 7–8) |
| `Papers/arxiv_2406_03972/EigenstateFiltering.lean` | Dolph–Chebyshev eigenstate filtering (Theorem 6) |
| `Papers/arxiv_2406_03972/Grover.lean` | Adiabatic Grover search gap integrals and complexities (Lemma 9, Appendix C.1) |
| `Papers/arxiv_2406_03972/QLSP.lean` | HHL dilation, QLSP Hamiltonian path, gap integrals, and complexities (Lemma 10, Appendix C.2) |
| `Papers/arxiv_2406_03972/MarkovLukacs.lean` | Block-encoding definitions, parity polynomials, and Markov–Lukács factorization |
| `Papers/arxiv_2406_03972/QSP.lean` | Complex/Real Quantum Signal Processing and Hermitian QSVT lifting |
| `Papers/arxiv_2406_03972/JacobiAnger.lean` | Bessel functions `J_k`, Stirling bound, and Jacobi–Anger truncation |
| `Papers/arxiv_2406_03972/BlockEncodingSim.lean` | Optimal block-encoded Hamiltonian simulation via QSVT + LCU + 1-step OAA (Proposition 11) |
| `Papers/arxiv_2406_03972/NoisyErrorBound.lean` | Noisy ODE error bound (Lemma 12), simulation error perturbation bound (Lemma 13), and contraction bound |
| `Papers/arxiv_2406_03972/CircuitModel.lean` | Algorithm 2 query complexity (Theorems 14–15, Corollary 2, and Theorem 14 query counterexample) |
| `Papers/arxiv_2406_03972/Witnesses.lean` | Six concrete non-degenerate intended-domain joint-hypothesis witnesses across all headline results |

## Claim-to-Lean Mapping

Every numbered claim in `main.tex` is mapped below:

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2406_03972` | Module |
| :--- | :--- | :--- |
| Standing assumptions (Section 1.1.2) | `SpectralAssumptions`, `eigenprojector`, `eigenprojectorCompl` | `Defs.lean` |
| Proposition 1 (Section 2) | `proposition_phaseRandomisation`, `phaseRandomisationMeasure`, `phaseRandomisationChannel` | `PhaseRandomisation.lean` |
| Algorithm 1 & Eq. (2) (Section 2) | `SatisfiesPhaseRandomisationODE`, `exists_unique_phaseRandomisationODE`, `expectedTime` | `ErrorBound.lean`, `Defs.lean` |
| Lemma 2 (Section 2.1) | `lemma_errorBound`, `infidelity_le_four_mul_integral_deriv_sq_div_rate` | `ErrorBound.lean` |
| Lemma 3 & Appendix A | `lemma_projectorDerivativeBounds`, `SpectralAssumptions.projector_deriv_norm_le_sharp` | `ProjectorBounds.lean` |
| Theorem 4 (Section 2.1.1) | `theorem_constantRate`, `constantRateBound` | `MainTheorems.lean` |
| Theorem 5 (Section 2.1.2) | `theorem_adaptiveRate`, `adaptiveRate`, `adaptiveRateConst` | `MainTheorems.lean` |
| Corollary 1 (Section 2.1.2) | `corollary_adaptiveRate` | `MainTheorems.lean` |
| Theorem 6 (Section 3) | `theorem_eigenstateFiltering`, `dolphChebyshevCoeff`, `dolphChebyshev_window_bound` | `EigenstateFiltering.lean` |
| Lemma 7 (Section 3) | `lemma_LCUlargeAncilla`, `lcuControlledExp_eq_prod_projectors` | `LCU.lean` |
| Lemma 8 (Section 3) | `lemma_LCUsmallAncilla` | `LCU.lean` |
| Lemma 9 & Grover search (Section 4.1, Appendix C.1) | `lemma_GroverLemma_gt_one`, `lemma_GroverLemma_one`, `lemma_GroverLemma_isBigO`, `groverHam_subspace_reduction`, `groverHam2D_spectralAssumptions`, `grover_constantRate_complexity`, `grover_adaptiveRate_complexity` | `Grover.lean` |
| Lemma 10 & QLSP (Section 4.2, Appendix C.2) | `hhlDilation_cond_and_solution`, `lemma_QLSP_gt_one`, `lemma_QLSP_one`, `lemma_QLSP_isBigO`, `qlspHam_spectralAssumptions`, `qlsp_constantRate_complexity`, `qlsp_adaptiveRate_complexity`, `qlsp_eigenstateFiltered_complexity` | `QLSP.lean` |
| Proposition 11 (Appendix B) | `proposition_optimalHamiltonianSimulation`, `IsBlockEncoding`, `UsesBlockEncodingQueries` | `BlockEncodingSim.lean`, `MarkovLukacs.lean` |
| Algorithm 2 & Query Cost (Appendix B) | `SatisfiesNoisyPhaseRandomisationODE`, `noisyPhaseRandomisationChannel`, `expectedQueries` | `NoisyErrorBound.lean`, `CircuitModel.lean` |
| Lemma 12 (Appendix B) | `lemma_errorBoundWithError`, `noisy_infidelity_variation_of_constants` | `NoisyErrorBound.lean` |
| Lemma 13 (Appendix B) | `lemma_simulationErrorLemma`, `lemma_simulationErrorLemma_posSemidef`, `lemma_simulationErrorLemma_contraction` | `NoisyErrorBound.lean` |
| Theorem 14 (Appendix B) | `theorem_constantRateWithError`, `theorem_constantRateWithError_literal_query_counterexample` | `CircuitModel.lean` |
| Theorem 15 (Appendix B) | `theorem_adaptiveRateWithError`, `adaptiveRateWithError`, `adaptiveSimError` | `CircuitModel.lean` |
| Corollary 2 (Appendix B) | `corollary_adaptiveRateWithError` | `CircuitModel.lean` |
| Non-vacuity witnesses | `witness_proposition_phaseRandomisation`, `witness_grover2D_constantRate_and_noisy`, `witness_grover2D_adaptiveRate_and_noisy`, `witness_eigenstateFiltering`, `witness_optimalHamiltonianSimulation`, `witness_qlsp_nondegenerate` | `Witnesses.lean` |

## Formalization Notes

- **Theorem 14 query-complexity algebraic factor (Appendix B, `arXiv:2406.03972v1`)**:
  In Appendix B (`main.tex:505`), the expected query count of Algorithm 2 is defined as
  $$Q = 3\int_0^1 \left(\frac{e\alpha t_0}{2\Delta(s)} + \log\!\left(\frac{2c}{\delta(s)}\right) + 1\right)\lambda(s)\,\mathrm{d}s.$$
  For constant $\lambda > 0$ and $\delta = \frac{4\epsilon}{27\lambda}$, expanding
  $\log(2c/\delta) = \log(27c / (2\epsilon)) + \log(\lambda)$ and distributing the leading factor
  of $3$ yields
  $$Q = \lambda\left(\frac{3}{2}e\alpha t_0 \int_0^1 \frac{1}{\Delta(s)}\,\mathrm{d}s + 3\log\!\left(\frac{27c}{2\epsilon}\right) + 3\log(\lambda) + 3\right).$$
  In `main.tex:542` and `main.tex:558`, the factor of $3$ was omitted on the trailing
  $\log(\lambda) + 1$ terms. The public counterexample
  `Papers.arxiv_2406_03972.theorem_constantRateWithError_literal_query_counterexample`
  (proved under standard Lean axioms) verifies that at $\alpha = 1$, $\Delta \equiv 1$,
  $\epsilon = 1$, $\lambda = 1$, the exact query integral `expectedQueries` strictly exceeds the
  printed expression (by $2$). The formalized theorem
  `Papers.arxiv_2406_03972.theorem_constantRateWithError` proves the fidelity bound
  $\mathrm{Re}\,\mathrm{Tr}(P(1)\rho(1)) \ge 1 - \epsilon$ together with the corrected exact
  query formula carrying $3\log(\lambda) + 3$ (the asymptotic scaling is unaffected, and Theorem
  15 and Corollary 2 are unaffected).
