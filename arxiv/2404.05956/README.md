# Distributed Tikhonov Regularization for Ill-Posed Inverse Problems from a Bayesian Perspective

Lean 4 formalization of Daniela Calvetti and Erkki Somersalo, *"Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian perspective"*, `arXiv:2404.05956v1` (2024), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

1. **Factor-of-four discrepancy inside the radical of the printed fixed-point map in Theorem 4.1 (`arXiv:2404.05956v1`, Section 4, `Napoli_2024_Article_4.tex`, line 380)**:
   - **Printed statement**: In Theorem 4.1 (`L = I_n`, singleton blocks `I_ℓ = {ℓ}`, `r = 1`, `η = β - 3/2 > 0`), the printed formula for the `j`-th component of the Phase II fixed-point map `f` writes
     $$f_j(z_j) = \vartheta_j \left( \frac{\eta}{2} + \sqrt{\frac{\eta^2}{4} + \frac{2 z_j^2}{\vartheta_j}} \right).$$
   - **Note**: From the Phase II optimality condition derived in Section 3 (`Napoli_2024_Article_4.tex`, lines 349–357) for `r = 1` with `λ_ℓ = θ_ℓ / ϑ_ℓ` and `t_ℓ = z_ℓ / √ϑ_ℓ`, the exact minimizer of `θ_j ↦ z_j^2 / (2 θ_j) + θ_j / ϑ_j - η log(θ_j / ϑ_j)` on `(0, ∞)` has `z_j^2 / (2 ϑ_j)` rather than `2 z_j^2 / ϑ_j` under the radical:
     $$f_j^{\mathrm{exact}}(z_j) = \vartheta_j \left( \frac{\eta}{2} + \sqrt{\frac{\eta^2}{4} + \frac{z_j^2}{2\vartheta_j}} \right).$$
     For any `z_j ≠ 0`, `theorem41PrintedMap` strictly overestimates the Phase II minimizer and therefore does not satisfy the stationary fixed-point condition of the joint MAP objective.
   - **Formal counterexample & repair**:
     - Counterexample: `Papers.arxiv_2404_05956.theorem41PrintedMap_not_isMinOn_counterexample` in [`ComputedExamples.lean`](Papers/arxiv_2404_05956/ComputedExamples.lean) instantiates `n = 1`, `ϑ = 1`, `η = 1` (`β = 5/2`), `z = 1`, where `theorem41PrintedMap 1 1 1 = 2` has strictly larger component objective value (`9/4 - log 2`) than both `θ = 1` (`3/2`) and the exact minimizer `phase2ExactMap 1 1 1 = (1 + √3)/2` (`√3 - log((1 + √3)/2)`).
     - Amended statement: `Papers.arxiv_2404_05956.existsUnique_globalMin_gammaSingleton` and `Papers.arxiv_2404_05956.tendsto_iasGammaSeq_singleton` in [`IASConvergence.lean`](Papers/arxiv_2404_05956/IASConvergence.lean) formalize Theorem 4.1 using `iasGammaFixedPointMap` (`f_j^{\mathrm{exact}}`).

## Source & Attribution

- **Title**: *Distributed Tikhonov regularization for ill-posed inverse problems from a Bayesian perspective*
- **Author(s)**: Daniela Calvetti, Erkki Somersalo
- **Copyright**: Copyright © 2024 Daniela Calvetti, Erkki Somersalo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05956 (`arXiv:2404.05956v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

All declarations live inside `namespace Papers.arxiv_2404_05956` and are re-exported by `Papers.arxiv_2404_05956` (`Papers/arxiv_2404_05956.lean`):

| Paper Section | Lean Module | Formalized Content |
|---|---|---|
| Sections 1–2 | `Papers.arxiv_2404_05956.HierarchicalModel` | Generalized Tikhonov equivalence (`tikhonovGenObj`), uniqueness and null-space orthogonality for standard form, block-partitioned distributed Tikhonov objective (`distributedTikhonovObj`), generalized gamma PDF (`genGammaPDF`) and moments, and reduced MAP objective (`reducedMapObjective`) in `z = L x`. |
| Section 3 | `Papers.arxiv_2404_05956.IASAlgorithm` | Iterative Alternating Sequential (IAS) algorithm: Phase I whitened least-squares update (`phaseOneXUpdate`) via orthogonal decomposition and augmented least squares, Phase II closed-form gamma (`gammaPhaseTwoSol`) and inverse-gamma (`invGammaPhaseTwoSol`) updates, implicit ODE characterization (`deriv_implicit_phaseTwo_ode`), and monotonic descent (`reducedMapObjective_iasGammaSeq_step_le`). |
| Section 4 (Thm 4.1) | `Papers.arxiv_2404_05956.IASConvergence` | Marginalized penalty (`gammaMarginalPenalty`), variational dominance, joint strict convexity (`reducedMapObjective_singleton_strictConvex`), coercivity, global uniqueness (`existsUnique_globalMin_gammaSingleton`), and convergence of IAS iterates (`tendsto_iasGammaSeq_singleton`) for `L = I_n`, `r = 1`, `η = β - 3/2 > 0`. |
| Section 4 & 4.1 (Thm 4.2) | `Papers.arxiv_2404_05956.SmallShapeHybrid` | Small-shape limit (`η → 0⁺`) of the gamma marginal penalty to `ℓ¹` Tikhonov regularization (`tendsto_mapEstimate_ellOne`), SNR exchangeability (`ellOnePenalty_snrExchangeable`), and hybrid gamma-to-inverse-gamma compatibility (`HybridCompatible`). |
| Section 5 | `Papers.arxiv_2404_05956.KrylovLanczos` | Projected Krylov subspace least-squares/CGLS formulation for underdetermined Phase I subproblems, Golub–Kahan bidiagonalization recurrence identities, and early-stopping residual/error bounds. |
| Section 6 & Formalization note | `Papers.arxiv_2404_05956.ComputedExamples` | Analytical SNR parameter-selection rule (`bayesianSNR_eq_iff_eq_snrScaleParam`), Volterra integration inverse (`inv_volterraQuadMatrix`), discrete second-difference positive definiteness (`neg_secondDiffMatrix_posDef`), Gaussian blur error-function identity, 2D tomography incidence matrix injectivity, and counterexample (`theorem41PrintedMap_not_isMinOn_counterexample`) to the printed factor-of-four discrepancy inside the radical of Theorem 4.1. |

### Scope Notes

- Empirical simulation figures and timing/reconstruction plots in Section 6 are not formalized; all analytical formulas, matrix/operator properties, convergence theorems, and the Section 6.1 SNR parameter-selection formula are formalized in full.
- Theorem 4.1 is formalized using the exact Phase II update map from Section 3 (`z_j^2 / (2 ϑ_j)` under the square root); the printed formula in Theorem 4.1 (`2 z_j^2 / ϑ_j`) is documented in `## Formalization Notes`.
