# Optimal Control for Transport-Dominated Systems via Shifted POD (`arXiv:2412.18950v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tobias Breiten, Shubhaditya Burela, and Philipp Schulze, *"Optimal control for a class of linear transport-dominated systems via the shifted proper orthogonal decomposition"* (`arXiv:2412.18950v1`, 2024-12-25), formalized from `template.tex` (up to `\end{document}`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies observed when formalizing Tobias Breiten, Shubhaditya Burela, and Philipp Schulze, *"Optimal control for a class of linear transport-dominated systems via the shifted proper orthogonal decomposition"* (`arXiv:2412.18950v1`, 2024-12-25) from the compiled source file `template.tex`. Each note identifies the exact compiled location, states the mathematical discrepancy, describes the amended formulation, and points to the compiling counterexample verified in Lean 4 under standard Lean axioms.

---

### 1. Missing time derivative on `z_s` in the block matrix entry `E_{12}`

- **Compiled location**: `template.tex`, line `460` (inside the definition of `E_{12}` accompanying `\label{eq_def:sPOD_galerkin_linear_adjoint}`).
- **Printed statement**: The fifth term of `E_{12}` is printed as `- D_\mathrm{s}^\top M_{2, \mathrm{s}} (D_\mathrm{s}' z_\mathrm{s})` with un-dotted `z_\mathrm{s}`.
- **Note**: In the first adjoint equation `\label{eq_def:sPOD_galerkin_linear_adjoint_1}` (line `432`) and in the variational derivative `\mathcal{D}_{a_\mathrm{s}}\mathcal{L} h` (line `428`), the corresponding term inside `(...)^\top z_\mathrm{sa}` carries the shift velocity `\dot{z}_\mathrm{s}` (`- D_\mathrm{s}^\top M_{2, \mathrm{s}} (D_\mathrm{s}' \dot{z}_\mathrm{s})`). With un-dotted `z_\mathrm{s}`, any constant nonzero shift `z_\mathrm{s} \neq 0` (`\dot{z}_\mathrm{s} = 0`) introduces a spurious contribution to the adjoint equation and breaks amplitude stationarity of the FRTO Lagrangian.
- **Formalized repair and counterexample**:
  - Amended definition: `spodFrtoE12` in [`SpodFrtoOptimality.lean`](Papers/arxiv_2412_18950/SpodFrtoOptimality.lean), derived from parametric differentiation and integration by parts in `hasDerivAt_spodFrtoLagrangian_amp` ([`SpodFrtoVariational.lean`](Papers/arxiv_2412_18950/SpodFrtoVariational.lean)).
  - Printed formula and compiling counterexample: `spodFrtoE12Printed` and `spodFrtoE12_undotted_z_counterexample` in [`SpodCommutativity.lean`](Papers/arxiv_2412_18950/SpodCommutativity.lean). On the `C^2` isometric planar rotation carrier `(spodRotT, spodRotDT, spodRotDDT, spodRotU)` with nonzero constant shift `z_s(t) = ![1]` (`\dot{z}_s = 0`), `spodFrtoE12 = 0` and the repaired adjoint solution makes `D_{a_s} L = 0`, whereas `spodFrtoE12Printed` evaluates to `-1` at `⟨0, ⟨0, 0⟩⟩` and the solution `(a_sa_p, z_sa)` of the printed adjoint equation yields a nonzero amplitude directional derivative `1 / 6 ≠ 0`.

---

### 2. Typographical substitutions in the second FRTO adjoint equation

- **Compiled location**: `template.tex`, line `444`.
- **Printed statement**: Inside the `a_\mathrm{sa}` inner product, the first term is printed as `(N'_\mathrm{s} \dot{a}_\mathrm{s}) D_\mathrm{s}`; inside the `z_\mathrm{sa}` inner product, the first term is printed as `((D_\mathrm{s}^\top)' \mathrm{a}_\mathrm{s}) M_{2, \mathrm{s}} D_\mathrm{s}` (without the time-derivative dot on `a_\mathrm{s}`).
- **Note**: Comparing against the variational integrand on line `440` and the consolidated block definitions `E_{21}` (line `463`) and `E_{22}` (line `466`), these two terms should read `(N'_\mathrm{s} \dot{z}_\mathrm{s}) D_\mathrm{s}` and `((D_\mathrm{s}^\top)' \dot{a}_\mathrm{s}) M_{2, \mathrm{s}} D_\mathrm{s}`. In general (`r ≠ K`), `N'_\mathrm{s} \in \mathbb{R}^{r \times r \times K}` contracts on the shift dimension `K`, so `(N'_\mathrm{s} \dot{a}_\mathrm{s})` is only dimensionally conformable when `r = K`, and even for `r = K = 1` it produces a different tensor contraction when `\dot{a}_\mathrm{s} ≠ \dot{z}_\mathrm{s}`; similarly, replacing `\dot{a}_\mathrm{s}` by `a_\mathrm{s}` in `((D_\mathrm{s}^\top)' \dot{a}_\mathrm{s}) M_{2, \mathrm{s}} D_\mathrm{s}` violates shift stationarity when `a_\mathrm{s} ≠ 0` and `\dot{a}_\mathrm{s} = 0`.
- **Formalized repair and counterexample**:
  - Amended definition: `spodFrtoAdjoint2Lhs` via `spodFrtoE21` and `spodFrtoE22` in [`SpodFrtoOptimality.lean`](Papers/arxiv_2412_18950/SpodFrtoOptimality.lean), derived from parametric differentiation and integration by parts in `hasDerivAt_spodFrtoLagrangian_shift` ([`SpodFrtoShiftVariational.lean`](Papers/arxiv_2412_18950/SpodFrtoShiftVariational.lean)).
  - Compiling counterexample: `spodFrto_eq19_and_line428_typo_counterexample` in [`SpodCommutativity.lean`](Papers/arxiv_2412_18950/SpodCommutativity.lean) establishes both discrepancies: (i) on `(spodRotT, spodRotDT, spodRotDDT, spodRotU)` with `a_s = 1`, `\dot{a}_s = 0`, solving the adjoint ODE with un-dotted `a_s` yields `z_sa_p(t) = ![exp(1 - t) - 1]`, whose shift directional derivative along `h_z(t) = ![t]` (`h_z(0) = 0`) is `5 / 2 - exp 1 < 0` (`≠ 0`); and (ii) on the `C^2` affine-scaling carrier `T_aff _ z = [[1 + z, 0], [0, 1]]` along `a_aff(t) = ![1 + t]`, `z_s = 0`, `(N'_s \dot{z}_s) D_s = 0` while `(N'_s \dot{a}_s) D_s ≠ 0`.

---

### 3. Sign typo in the intermediate amplitude variation integral

- **Compiled location**: `template.tex`, line `428` (intermediate variational equation for `\mathcal{D}_{a_\mathrm{s}}\mathcal{L} h = 0`).
- **Printed statement**: The second bulk term is printed with a minus sign as `- \langle \dot{a}_\mathrm{sa}, M_{1, \mathrm{s}} h \rangle`.
- **Note**: In the first integration-by-parts identity on line `423`, the corresponding term in `\mathcal{L}` is `+ \langle \dot{a}_\mathrm{sa}, M_{1, \mathrm{s}} a_\mathrm{s} \rangle`, so its directional derivative with respect to `a_\mathrm{s}` in direction `h` is `+ \langle \dot{a}_\mathrm{sa}, M_{1, \mathrm{s}} h \rangle` (matching `+ M_{1, \mathrm{s}}^\top \dot{a}_\mathrm{sa}` in `\label{eq_def:sPOD_galerkin_linear_adjoint_1}`, line `432`).
- **Formalized repair and counterexample**:
  - Repaired variational identity: `spodFrto_amp_ibp_eq` and `hasDerivAt_spodFrtoLagrangian_amp` in [`SpodFrtoVariational.lean`](Papers/arxiv_2412_18950/SpodFrtoVariational.lean).
  - Compiling counterexample: `spodFrto_eq19_and_line428_typo_counterexample` in [`SpodCommutativity.lean`](Papers/arxiv_2412_18950/SpodCommutativity.lean) constructs an exact primal-dual solution `(a_s = 1, z_s = 0, a_sa₁(t) = ![1 - t], z_sa = 0)` for `q_d₀ = 0` where `D_{a_s} L = 0`, while the printed line-`428` integrand with `- \langle \dot{a}_{sa}, M_{1,s} h \rangle` along `h_a(t) = ![t]` evaluates to `1 ≠ 0`.

---

### 4. Multi-frame (`K ≥ 2`) initial condition in the FRTO and FOTR optimality systems

- **Compiled location**: `template.tex`, lines `482` and `497`.
- **Printed statement**: Both optimality systems write `a_\mathrm{s}(0) = V_\mathrm{s}(z_\mathrm{s}(0))^\top q_0`.
- **Note**: In Section 2.2 (`\label{eq_def:sPOD_galerkin}`, line `345`, and the accompanying remark on line `362`), the initial amplitude satisfies the Gram linear system `V_\mathrm{s}(z_\mathrm{s}(0))^\top V_\mathrm{s}(z_\mathrm{s}(0)) a_\mathrm{s}(0) = V_\mathrm{s}(z_\mathrm{s}(0))^\top q_0` (`M_{1,\mathrm{s}}(z_0) a_\mathrm{s}(0) = V_\mathrm{s}(z_0)^\top q_0`), because for `K ≥ 2` co-moving frames the concatenated basis `V_\mathrm{s}(z_0)` does not generally have orthonormal columns (`M_{1,\mathrm{s}}(z_0) ≠ I_r`). Using `V_\mathrm{s}(z_0)^\top q_0` without solving the Gram system violates the state initial condition of Section 2.2 whenever `M_{1,\mathrm{s}}(z_0) ≠ I_r` and can incur strictly positive tracking cost even when an exact `q_0` representation exists.
- **Formalized repair, sharp equivalence, and counterexamples**:
  - Amended definitions: `IsSpodGalerkinInit` ([`SpodGalerkin.lean`](Papers/arxiv_2412_18950/SpodGalerkin.lean)) in `IsSpodFrtoOptimality` ([`SpodFrtoOptimality.lean`](Papers/arxiv_2412_18950/SpodFrtoOptimality.lean)) and `IsSpodFotrOptimality` ([`SpodFotrOptimality.lean`](Papers/arxiv_2412_18950/SpodFotrOptimality.lean)).
  - Sharp single-frame (`K = 1`) equivalence: for `[Subsingleton κ]` with isometric shifts and orthonormal frame columns, `M_{1,\mathrm{s}}(z_0) = I_r` and the Gram condition is proved equivalent to `a_s(0) = V_s(z_s(0))ᵀ q₀` in `isSpodGalerkinInit_iff_eq_transpose_mulVec_of_subsingleton` ([`SpodGalerkin.lean`](Papers/arxiv_2412_18950/SpodGalerkin.lean)), `isSpodFrtoOptimality_iff_printed_init_of_subsingleton` ([`SpodFrtoOptimality.lean`](Papers/arxiv_2412_18950/SpodFrtoOptimality.lean)), and `isSpodFotrOptimality_iff_printed_init_of_subsingleton` ([`SpodFotrOptimality.lean`](Papers/arxiv_2412_18950/SpodFotrOptimality.lean)).
  - Multi-frame (`K = 2`) counterexamples: `two_frame_gram_non_orthonormal_witness` ([`SpodGalerkin.lean`](Papers/arxiv_2412_18950/SpodGalerkin.lean)), `spodFrto_two_frame_init_counterexample` ([`SpodCommutativity.lean`](Papers/arxiv_2412_18950/SpodCommutativity.lean)), and `spodFotr_two_frame_init_counterexample` ([`SpodFotrOptimality.lean`](Papers/arxiv_2412_18950/SpodFotrOptimality.lean)) exhibit two individually orthonormal frames (`U₀ = [1, 0]ᵀ`, `U₁ = [3/5, 4/5]ᵀ`) where the Gram-projected initial state achieves zero cost and uniquely solves both optimality systems, whereas `a_print(0) = V_s(z₀)ᵀ q₀` violates `IsSpodGalerkinInit`, fails both optimality systems, and incurs strictly positive tracking cost.

## Source & Attribution

- **Title**: *Optimal control for a class of linear transport-dominated systems via the shifted proper orthogonal decomposition*
- **Author(s)**: Tobias Breiten, Shubhaditya Burela, Philipp Schulze
- **Copyright**: Copyright © 2024 Tobias Breiten, Shubhaditya Burela, Philipp Schulze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.18950 (`arXiv:2412.18950v1`, version `arXiv:2412.18950v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized mathematical content**: All continuous, semi-discrete FOM, POD-Galerkin, and sPOD-Galerkin models, cost functionals, derivative 3-tensors, FRTO and FOTR adjoint and optimality systems, integration-by-parts derivations, variational stationarity and constrained local-minimum necessity theorems, subspace-commutativity and bidirectional non-commutativity theorems, non-degenerate rotation and multi-frame witnesses, two-way Armijo surrogate line-search guarantees, concrete FOM/POD-SVD 2-mode vs. 1-mode stagnation separation, `K = 1` equivariant shift invariance, piecewise-linear matrix interpolation error bounds, CFL/hyperparameter checks, and SVD tolerance mode-selection bounds from Sections 1–5 of `template.tex` are proved inside `namespace Papers.arxiv_2412_18950`.
- **Explicit hypotheses and scope boundaries**:
  - **Constrained variational necessity**: `hasDerivAt_spodCost_of_ode_curve` and `isSpodFrtoOptimality_of_isLocalMin` (`SpodFrtoNecessity.lean`) make explicit `C^2` regularity of the 1-parameter feasible state-control family and `C^2` dependence of the shift operators `T_bar`.
  - **Continuous advection operator**: `pdePeriodicC1Domain` and `pdeAdvectionOp` (`ContinuousControl.lean`) realize `-v ∂_x` on `C^1` periodic states in `L^2([0, ℓ])`.
  - **Source display-equation corrections**: Four typographical/display-equation discrepancies in Section 3.2 of `template.tex` (with adjusted formulations and compiling counterexamples) are documented in `## Formalization Notes`.
  - **Empirical experiments**: Plotted Python/RK4 simulation curves, contour snapshots (`ModesVsCost_{1..3}`, `Example_{1..3}_snapshots`, `J_vs_runtime_P{1..3}`), and measured wall-clock runtimes / empirical average mode counts (Section 5 Tables 2–3) are numerical experiments rather than mathematical theorems; the underlying mathematical configuration (discretization parameters, CFL time step, initial conditions `\label{eq_def:advection_init}`, Gaussian control shapes `\label{eq_def:mask_gaussian}`, and tolerance criterion `\label{eq_def:epsilon_criteria}`) is formalized and verified.

## Module Inventory

All declarations reside in `namespace Papers.arxiv_2412_18950` and are re-exported by [`Papers/arxiv_2412_18950.lean`](Papers/arxiv_2412_18950/):

| Module | Sections / Labels | Key Declarations |
|:--- |:--- |:--- |
| [`ContinuousControl.lean`](Papers/arxiv_2412_18950/ContinuousControl.lean) | §1 (`\label{eq_def:PDE_continuous}`–`PDE_adjoint_continuous`), §5 | `continuousTrackingCost`, `pdePeriodicC1Domain`, `pdeAdvectionOp`, `pdeAdvectionAdj`, `IsPdeOptimalitySystem`, `pde_first_order_necessity_iff`, `continuousTrackingCost_le_of_isPdeOptimalitySystem`, `gaussianControlShape`, `gaussianMaskControlOp`, `exists_nontrivial_pdeAdvection_optimality_witness` |
| [`FomControl.lean`](Papers/arxiv_2412_18950/FomControl.lean) | §1 (`C = \mathrm{diag}(...)`, `\label{eq_def:FOM_discrete}`–`OC_FOM_5`) | `trapezoidWeightMatrix`, `dotProduct_trapezoidWeightMatrix_eq_compositeTrapezoidal`, `fomCost`, `IsFomOptimalitySystem`, `exists_fomStateSol`, `fom_first_order_necessity_iff`, `fomCost_eq_optimal_iff`, `exists_nontrivial_fin2_fomOptimalitySystem` |
| [`PodGalerkin.lean`](Papers/arxiv_2412_18950/PodGalerkin.lean) | §2.1 | `podSnapshotMatrix`, `IsOrthonormalPodBasis`, `podSVDApprox`, `pod_eckartYoung_frobenius_le`, `isPodSVDApprox_exists`, `IsPodStateSol`, `isPodStateSol_iff_galerkin_residual` |
| [`PodOptimality.lean`](Papers/arxiv_2412_18950/PodOptimality.lean) | §3.1 (`\label{eq_def:OC_FRTO_PODG_1}`–`OC_FOTR_PODG_5`) | `podCost`, `IsPodFrtoOptimality`, `IsPodFotrOptimality`, `isPodFrtoOptimality_first_order_iff`, `isPodFrtoOptimality_global_min`, `isPodFotrOptimality_iff_isPodFrtoOptimality_of_eq`, `podFrtoOptimality_exists_nontrivial`, `isPodStateSol_exists_nontrivial`, `pod_noncommutativity_fin_two` |
| [`SpodAnsatz.lean`](Papers/arxiv_2412_18950/SpodAnsatz.lean) | §2.2 (`\label{eq_def:sPOD-decomposition-discrete}`–`sPOD_galerkin_sysmat`), Ex. 1 | `spodContinuousShift`, `spodSnapshotApprox`, `spodTruncatedSVD`, `cyclic_dirac_traveling_vs_pod_separation`, `spodBasisMatrix`, `spodDerivBasisMatrix`, `spodAmpBlockDiag`, `spodM1`, `spodM2`, `spodN`, `spodA1`, `spodA2`, `spodJacobian`, `spodMassMatrix`, `spodMassMatrix_posDef_iff_linearIndependent` |
| [`SpodGalerkin.lean`](Papers/arxiv_2412_18950/SpodGalerkin.lean) | §2.2 (`\label{eq_def:sPOD_galerkin}`, line 362) | `hasDerivAt_spodLift`, `IsSpodGalerkinODEAt`, `IsSpodGalerkinInit`, `IsSpodGalerkinSol`, `isSpodGalerkinODEAt_iff_residual_orthogonal`, `isSpodGalerkinInit_iff_isMin_initial_error`, `isSpodGalerkinInit_iff_eq_transpose_mulVec_of_subsingleton`, `two_frame_gram_non_orthonormal_witness`, `rotation_oneFrame_isSpodGalerkinSol_witness` |
| [`SpodTensorCalculus.lean`](Papers/arxiv_2412_18950/SpodTensorCalculus.lean) | Notation (lines 261–262), §3.2, Rem. 3.1 | `spodCost`, `spodCost_eq_fomCost_spodLift`, `spodTensorContractMid`, `spodTensorContractParam`, `spodSecondDerivBasisMatrix`, `spodAmpDerivTensor`–`spodA2DerivTensor`, `hasDerivAt_spodBilin_mulVec`, `hasDerivAt_spodM1_mulVec`–`hasDerivAt_spodDerivBasisMatrix_transpose_mulVec` |
| [`SpodFrtoOptimality.lean`](Papers/arxiv_2412_18950/SpodFrtoOptimality.lean) | §3.2 (`\label{eq_def:sPOD_galerkin_linear_Lagr}`–`OC_FRTO_sPODG_5`) | `spodFrtoLagrangian`, `spodFrtoLagrangian_ibp_eq`, `spodFrtoE11`–`spodFrtoE22`, `spodFrtoBlockE`, `spodFrtoAdjointMatrix`, `IsSpodFrtoAdjointODEAt`, `IsSpodFrtoAdjointTerminal`, `spodFrtoGrad`, `IsSpodFrtoOptimality`, `isSpodFrtoOptimality_iff_printed_init_of_subsingleton` |
| [`SpodFotrOptimality.lean`](Papers/arxiv_2412_18950/SpodFotrOptimality.lean) | §3.2 (`\label{eq_def:OC_FOTR_sPODG_1}`–`OC_FOTR_sPODG_5`) | `spodFotrA1`, `spodFotrA2`, `IsSpodFotrAdjointODEAt`, `IsSpodFotrAdjointSol`, `spodFotr_terminal_ampBlockDiag_eq_zero`, `not_isUnit_spodFotr_terminal_massMatrix`, `spodRegularizedMassMatrix`, `spodRegularizedMassMatrix_posDef_iff`, `spodFotrGrad`, `IsSpodFotrOptimality`, `spodFotr_two_frame_init_counterexample`, `exists_nontrivial_spodFotrOptimality_witness` |
| [`SpodCommutativity.lean`](Papers/arxiv_2412_18950/SpodCommutativity.lean) | §3.2 (Rem. 3.3, lines 428–517) | `spodRotT`, `spodRot3T`, `spodFrtoE12_undotted_z_counterexample`, `spodFrto_eq19_and_line428_typo_counterexample`, `spodFrto_two_frame_init_counterexample`, `exists_nontrivial_spodFrtoOptimality_witness`, `spod_frto_fotr_noncommutativity` |
| [`SpodFrtoShiftVariational.lean`](Papers/arxiv_2412_18950/SpodFrtoShiftVariational.lean) | §3.2 (`\label{eq_def:sPOD_galerkin_linear_adjoint_2}`, `adjoint_boundcond_2`, `dldu`) | `spodFrtoShiftBoundaryCancel`, `hasDerivAt_spodFrtoLagrangian_shift`, `spodFrto_shift_stationarity_iff`, `hasDerivAt_spodFrtoLagrangian_control`, `spodFrto_control_stationarity_iff` |
| [`SpodFrtoVariational.lean`](Papers/arxiv_2412_18950/SpodFrtoVariational.lean) | §3.2 (`\label{eq_def:sPOD_galerkin_linear_adjoint_1}`, `adjoint_boundcond_1`, `linear_adjoint`) | `spodFrtoAmpBoundaryCancel`, `spodFrtoConstrVal`, `spodFrto_amp_ibp_eq`, `hasDerivAt_spodFrtoLagrangian_amp`, `spodFrto_amp_stationarity_iff`, `spodFrto_lagrangian_stationarity_iff` |
| [`SpodFrtoNecessity.lean`](Papers/arxiv_2412_18950/SpodFrtoNecessity.lean) | §3.2 (`\label{eq_def:sPOD_galerkin_linear_Lagr}`–`OC_FRTO_sPODG_5`) | `hasDerivAt_spodCost_of_ode_curve`, `isSpodFrtoOptimality_of_isLocalMin` |
| [`PodModeStagnation.lean`](Papers/arxiv_2412_18950/PodModeStagnation.lean) | §4–5 (Rem. 4.4, Rem. 5.2) | `isPodSVDApprox_diagonal_fin2`, `podCost_sub_podCost_eq`, `satisfiesArmijo_iff_of_quad_sub`, `podStagnation_twoMode_vs_oneMode_cost_formulas` |
| [`SurrogateAlgorithms.lean`](Papers/arxiv_2412_18950/SurrogateAlgorithms.lean) | §4–5 (`\label{alg:FOTR}`, Rem. 4.1–4.5, 5.1–5.2) | `surrogateArmijoAccept_iff_satisfiesArmijo`, `surrogateArmijoAccept_exists_shrink`, `twoWayBacktrackExpandStep_last_accepted`, `fom_cost_lt_of_surrogateArmijoAccept`, `periodicAdvection_singleFrame_invariance`, `abs_piecewiseLinearMatrixInterp_sub_le_of_contDiffOn`, `stagnation_twoMode_vs_oneMode_witness` (FOM/POD-SVD 2-mode vs. 1-mode Armijo separation), `cflTimeStep_paper_params`, `paper_optimization_params_valid`, `matrixToleranceModeCount_eq_numericalRank`, `tendsto_frobenius_norm_sub_truncatedSVD_toleranceModeCount_zero` |

## Upstream Dependencies

This formalization reuses shared carriers and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:
- `PaperLib.NumericalAnalysis.Approximation.Trapezoidal` (`intervalIntegral.compositeTrapezoidal`)
- `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`
- `PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank` (`Matrix.numericalRank`, `Matrix.l2_opNorm_sub_truncatedSVD_numericalRank_le`)
- `PaperLib.Optimization.Control.MaximumPrinciple.Basic`
- `PaperLib.Optimization.FirstOrder.WolfeLineSearch` (`Optimization.SatisfiesArmijo`)
- `TauCeti.Analysis.Matrix.Frobenius`
- `TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung` (`Matrix.frobenius_norm_sub_truncatedSVD_sq`, `Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le`)

## Building and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2412_18950'
lake exe axioms --module 'Papers.arxiv_2412_18950'
```
