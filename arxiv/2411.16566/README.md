# Dampening Parameter Distributional Shifts Under Robust Control and Gain Scheduling (`arXiv:2411.16566v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammad S. Ramadan and Mihai Anitescu, *"Dampening parameter distributional shifts under robust control and gain scheduling"* (`arXiv:2411.16566v2`).

## Source & Attribution

- **Title**: *Dampening parameter distributional shifts under robust control and gain scheduling*
- **Author(s)**: Mohammad Ramadan, Mihai Anitescu
- **Copyright**: Copyright © 2026 Mohammad Ramadan, Mihai Anitescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.16566 (`arXiv:2411.16566v2`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Additional source notice*: The source manuscript notes support from the U.S. Department of Energy, Office of Science, Office of Advanced Scientific Computing Research (ASCR) under Contract DE-AC02-06CH11347 (UChicago Argonne, LLC), with a paid-up nonexclusive worldwide government license retained for the underlying article.

## Mathematical Scope

All formal definitions, matrix inequalities, Schur complement equivalences, Jeffreys divergence properties, corollaries, remarks, and nonlinear gain-scheduling benchmark witnesses are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms.

- **Scope note on numerical experiments**: The empirical Monte Carlo percentages in Table 1 (`0.0%`, `64.9%`, `94.8%` across 1,000 simulated 500-step trajectories) are stochastic simulation statistics in the preprint and are not re-executed as a pseudo-random number simulation; instead, the underlying 2-state, 1-input nonlinear dynamics, exact Fréchet Jacobians, Figure 1 parameter-shift bounds, and concrete SDP feasibility witnesses are formalized analytically.
- **Standing assumptions made explicit**:
  - In Corollary 1, comparing $\Sigma_\star$ against the steady-state vertex controllability Gramian $\Sigma_i = \sum_{k=0}^\infty (A_i + B_i K_\star)^k (B_i V B_i^\top + W) ((A_i + B_i K_\star)^\top)^k$ requires $A_i + B_i K_\star$ to be Schur stable so the infinite series converges and uniquely solves the discrete-time Lyapunov equation. We formalize both the general Schur-stable version (`corollary1_gramian_upper_bound`) and unconditional versions deriving Schur stability automatically from $W \succ 0$ (`corollary1_gramian_upper_bound_of_posDef_noise`) or stabilizability of $(A_i, -B_i)$ (`corollary1_gramian_upper_bound_of_isStabilizable`).
  - In the data-conforming SDP formulation, $\Gamma_{\mathrm{data}}$ is assumed positive definite (`spec.gammaData.PosDef`, which implies $\Sigma_{\mathrm{data}} \succ 0$) so $\Gamma_{\mathrm{data}}^{-1}$ and $\Sigma_{\mathrm{data}}^{-1}$ are well-defined.

## Modules & Correspondence

| Source Location (`arXiv:2411.16566v2`) | Lean Module | Key Declarations (`Papers.arxiv_2411_16566`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2411.16566.lean` | Imports all four formalization modules |
| Sec. 2–3, Assumption 1, difference inclusion and Jacobian vertices (Eqs. (3)–(4)) | `Papers/arxiv-2411.16566/RobustLQR.lean` | `PolytopicSystem`, `PolytopicSystem.uncertaintySet`, `jacobianVertexSystem`, `IsQuadraticallyStabilizing`, `quadratic_stability_convexHull`, `quadratic_stability_switching_tendsto_zero` |
| Sec. 3, vertex cost, Lyapunov equation, and Robust LQR SDP (Eqs. (5)–(8)) | `Papers/arxiv-2411.16566/RobustLQR.lean` | `vertexNoiseCov`, `vertexGramian`, `vertexGramian_eq_tsum`, `vertexGramian_lyapunov_eq`, `eq_vertexGramian_of_lyapunov_eq`, `vertexCost`, `lyapunovLMI`, `posSemidef_lyapunovLMI_iff`, `posSemidef_lyapunovLMI_convexHull`, `costEpigraphLMI`, `posSemidef_costEpigraphLMI_iff`, `RobustLQRSpec`, `IsValidRobustLQRSpec`, `RobustLQRPoint`, `IsRobustLQRFeasible`, `robustLQRObjective`, `closedLoopCost_le_robustLQRObjective`, `vertexCost_vertexGramian_le_robustLQRObjective` |
| Sec. 4.1, design covariance, epigraph LMI, and Jeffreys penalty (Eqs. (10)–(12)) | `Papers/arxiv-2411.16566/JeffreysDivergence.lean` | `designCov`, `posDef_designCov`, `designCovInvFormula`, `inv_designCov_eq`, `noiseBlock`, `stateInputCol`, `designCov_eq_factor_add_noiseBlock`, `designCovEpigraphLMI`, `posSemidef_designCovEpigraphLMI_iff`, `jeffreysReg`, `jeffreysReg_eq_toReal_jeffreysDiv`, `jeffreysReg_ge_self`, `jeffreysReg_eq_self_iff`, `convexOn_jeffreysReg`, `trace_gammaData_mul_inv_designCov_eq` |
| Sec. 4.1, data-conforming Robust LQR SDP (Eq. (13)), Corollaries 1–2 (unnumbered), Remark 2 | `Papers/arxiv-2411.16566/DataConformingLQR.lean` | `precisionEpigraphLMI`, `posSemidef_precisionEpigraphLMI_iff`, `crossGainEpigraphLMI`, `posSemidef_crossGainEpigraphLMI_iff`, `DataConformingLQRSpec`, `IsValidDataConformingLQRSpec`, `DataConformingLQRPoint`, `IsDataConformingLQRFeasible`, `dataConformingObjective`, `dataConformingObjective_ge_relaxed`, `corollary1_lyapunov_ineq`, `corollary1_gramian_upper_bound`, `corollary1_gramian_upper_bound_of_posDef_noise`, `corollary1_gramian_upper_bound_of_isStabilizable`, `corollary1_designCov_upper_bound`, `liftRobustToDataConforming`, `isDataConformingLQRFeasible_liftRobustToDataConforming`, `corollary2_feasibility_transfer`, `shiftedQuadraticForm`, `IsCertaintyEquivalenceMeanEq` |
| Sec. 5, nonlinear system and Jacobian vertices (Eqs. (14)–(15)), Fig. 1 | `Papers/arxiv-2411.16566/NonlinearExample.lean` | `exampleDrift`, `exampleDynamics`, `exampleStateJacobian`, `exampleInputJacobian`, `hasFDerivAt_exampleDrift_state`, `hasFDerivAt_exampleDrift_input`, `jacobianVertexSystem_exampleDrift_eq`, `exampleInputJacobian_entry_mem_Ioo`, `exampleStateJacobian_entry_mem_convexHull_iff`, `not_mem_uncertaintySet_of_state_shift`, `exampleOriginStateJacobian_isSchurStable`, `exampleDataConformingSpec`, `isValid_exampleDataConformingSpec`, `isRobustLQRFeasible_example`, `isDataConformingLQRFeasible_example`, `example_gramian_upper_bound` |
