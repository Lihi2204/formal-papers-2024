# Quantum Algorithm for the Advection-Diffusion Equation by Direct Block Encoding of the Time-Marching Operator (`arXiv:2410.07909`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paul Over, Sergio Bengoechea, Peter Brearley, Sylvain Laizet, and
Thomas Rung, *Quantum Algorithm for the Advection-Diffusion Equation by Direct Block Encoding of
the Time-Marching Operator* (`arXiv:2410.07909`, DOI: `10.1103/d8hb-fv93`).

All definitions and theorems live in `namespace Papers.arxiv_2410_07909`, exported through
`Papers/arxiv_2410_07909.lean`, and are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Quantum Algorithm for the Advection-Diffusion Equation by Direct Block Encoding of the Time-Marching Operator*
- **Author(s)**: Paul Over, Sergio Bengoechea, Peter Brearley, Sylvain Laizet, Thomas Rung
- **Copyright**: Copyright © 2024 Paul Over, Sergio Bengoechea, Peter Brearley, Sylvain Laizet, Thomas Rung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07909 (`arXiv:2410.07909v3`); DOI: https://doi.org/10.1103/d8hb-fv93
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves all analytical, algebraic, spectral, complexity, boundary-condition, and
asymptotic convergence claims of `arXiv:2410.07909` (`main.tex`), from the introductory ODE and
four-unitary LCU limit through the 1D and `d`-dimensional direct (`α = 1`) block encodings,
Neumann/Dirichlet boundary treatments, Hamiltonian sparsity and complexity scaling, and the
analytical and discrete convergence properties of the two-dimensional Taylor–Green vortex.

The empirical state-vector simulation figures in Section IV (the 1400-step 15-qubit contour plots
in Figure 2 and the empirically reported `< 0.5%` numerical mean-squared error in Section IV) are
numerical simulation outputs rather than mathematical theorems and are not formalized; all
theoretical statements of Section IV (incompressibility, `v_rms = 1 / √2`, `Pe = 16 √2`, discrete
divergence-free mass conservation, convergence to `mean(φ(0))` and `1 / √N`, and convergence of the
cumulative success probability to `2 / 3`) are proved in full.

## Module Overview & Source Correspondence

| Source section / equation (`main.tex`) | Module | Main Lean declarations (`Papers.arxiv_2410_07909.*`) |
| :--- | :--- | :--- |
| Sec. I, Eq. (2) (`eq:ODEs`, L114) | `BlockEncoding.lean` | `ode_solution_eq_exp` |
| Sec. I, Eq. (3) (`eq:explicit_time_stepping`, L121) | `BlockEncoding.lean` | `eulerTimeMarchingOp`, `eulerTimeMarchingOp_mulVec`, `eulerTimeMarchingOp_pow_succ_mulVec` |
| Sec. I, Eq. (4) (`eq:block_encoding`, L126–140) | `BlockEncoding.lean` | `IsBlockEncoding`, `IsBlockEncoding.condState_apply`, `IsBlockEncoding.prob_ancilla_eq`, `IsBlockEncoding.postMeasure_eq`, `cumulative_prob_eq`, `cumulative_prob_direct`, `tendsto_subnorm_factor_zero` |
| Sec. I, Eq. (5) (`eq:general`, L144–147) | `BlockEncoding.lean` | `hermitianPart`, `skewHermitianPart`, `cartesian_decomp`, `fourUnitaryLCU`, `fourUnitaryLCU_terms_mem_unitaryGroup`, `tendsto_fourUnitaryLCU`, `tendsto_fourUnitarySubnorm_atTop` |
| General LCU framework (Sec. I, II.C, II.D) | `BlockEncoding.lean` | `selectUnitary`, `lcuUnitary`, `isBlockEncoding_lcuUnitary`, `isBlockEncoding_lcuUnitary_nested`, `exists_prepareUnitary` |
| Sec. II.B, Eqs. (12)–(14) (`sec:advection`, `eq:hamiltonian_simulation`, `eq:U_definition`, L206–231) | `HamiltonianAdvection.lean` | `advectionHamiltonian`, `advectionHamiltonian_isHermitian`, `neg_I_mul_advectionHamiltonian`, `exp_neg_I_advectionHamiltonian_mem_unitaryGroup`, `cosSqrtMul`, `sincSqrtMul`, `sincSqrtMul_eq_sin_mul_inv_sqrt`, `exp_advectionHamiltonian_eq_blocks`, `exp_advectionHamiltonian_eq_blocks_posDef`, `advectionBlockUnitary`, `isBlockEncoding_advectionBlockUnitary`, `norm_advectionBlock_sub_le`, `norm_cosSqrtMul_pi_div_two_le` |
| Sec. II & II.A, Eqs. (6)–(11) (`eq:time_marching_eq`, `eq:A_matrix`, `eq:A_decomp`, `eq:A_adv`, L154–199) | `OneDimensional.lean` | `shiftOp`, `shiftOp_eq_sum_single`, `shiftOp_mem_unitaryGroup`, `finiteDifference1D_iff_timeMarching`, `advectionDiffusionOp1D`, `advectionDiffusionOp1D_mulVec`, `advectionDiffusionOp1D_entries_of_three_le`, `advectionLikeOp1D`, `advectionDiffusionOp1D_decomp` |
| Sec. II.C, Eqs. (15)–(18) (`sec:lcu`, `eq:mapping_1d`, `eq:overall_probability`, `eq:continuous_probability`, L245–273) | `OneDimensional.lean` | `lcuKappa1D`, `sum_lcuKappa1D`, `lcuPrepare1D`, `lcuPrepare1D_mem_unitaryGroup`, `lcuIdeal1D_eq`, `lcuCircuit1D`, `lcuCircuit1D_isBlockEncoding`, `lcuCircuit1D_error_bound_pi_div_two`, `lcuCircuit1D_error_isBigO`, `norm_advectionDiffusionOp1D_le_one`, `tendsto_continuous_success_prob` |
| Sec. II.D, Eqs. (19)–(20) (`sec:generalization`, L278–291) | `MultiDimensional.lean` | `PeriodicGrid`, `shiftOpDim`, `advectionDiffusionOpMD`, `advectionLikeOpMD`, `advectionDiffusionOpMD_decomp`, `lcuAncillaCount`, `lcuKappaMD`, `sum_lcuKappaMD`, `exists_lcuPrepareMD`, `lcuIdealMD_eq`, `lcuCircuitMD`, `lcuCircuitMD_isBlockEncoding`, `lcuCircuitMD_const_error_bound_pi_div_two`, `norm_vonNeumannFactorMD_le_one`, `pureDiffusion_vonNeumann_iff` |
| Sec. III (Complexity, L302–310) | `MultiDimensional.lean` | `advectionHamiltonian_MD_row_sparsity_le`, `advectionHamiltonian_MD_maxNorm_eq_one`, `grid_rpow_two_div_dim`, `quantum_vs_classical_exponent_ratio`, `twoQubitGate_complexity_bound`, `expected_attempts_eq` |
| Sec. II.E (`sec:boundary`, L293–301) | `BoundaryConditions.lean` | `neumannDiffusionOp1D`, `dirichletDiffusionOp1D`, `neumannDiffusionOp1D_row_zero`, `reflectionUnitary`, `reflectionUnitary_mem_unitaryGroup`, `reflection_conjugate_exact`, `reflection_neumann_exact`, `reflection_dirichlet_exact`, `neumann_correction_unitaries_mem_unitaryGroup`, `neumann_eq_periodic_add_two_pairs`, `neumann_lcu_subnormalization` |
| Sec. IV (`sec:simulations`, L311–337) | `TaylorGreen.lean` | `taylorGreenVel`, `taylorGreenVel_div_zero`, `taylorGreenVel_rms_sq`, `taylorGreenVel_l1_le_one`, `taylorGreen_simulation_params`, `taylorGreenInit_continuous_steady_ratio`, `taylorGreen_discrete_div_zero`, `taylorGreenOpReal_row_sum`, `taylorGreenOpReal_col_sum`, `taylorGreenOpReal_converges_to_mean`, `taylorGreen_cumulative_prob_tendsto_two_thirds`, `taylorGreen_normalized_state_tendsto_uniform`, `nonvacuity_intended_domain_witness` |

## Implementation Notes

- **Hamiltonian max-entry norm in Section III (`main.tex:308`):** The diagonal entries of `Ahat_d`
  equal `1`, while its off-diagonal entries have magnitude `|(r_h + r_{a,j}(m)/2) / (1 - 2 d r_h)|`.
  Accordingly, `advectionHamiltonian_MD_maxNorm_eq_one` makes explicit the small-parameter regime
  condition `∀ j m, |(r_h + r_{a,j}(m)/2) / (1 - 2 d r_h)| ≤ 1` under which `‖H‖_max = 1` holds
  exactly (as in the Section IV simulation where `d = 2`, `r_h = 0.1`, `|r_{a,j}| ≤ 0.1`, giving
  off-diagonal magnitude at most `0.25 ≤ 1`).
- **Péclet number rounding in Section IV (`main.tex:336`):** With `v_rms = 1 / √2`, `64 × 64`
  points on `[0, 2π)²` (`Δx = π / 32`), and `max(r_a) = r_h = 0.1` (so `D = Δx = π / 32`), the
  exact Péclet number is `Pe = v_rms · π / D = 16 √2 ≈ 22.6274`, which rounds to the value `23`
  stated in Section IV (`taylorGreen_simulation_params`).
- **Functional calculus at singular values `0` in Eq. (14):** The block matrix formula
  `exp_advectionHamiltonian_eq_blocks` holds for all complex matrices `Ahat` via the continuously
  extended sinc functional calculus `sincSqrtMul`, and `sincSqrtMul_eq_sin_mul_inv_sqrt` /
  `exp_advectionHamiltonian_eq_blocks_posDef` identify it with the literal quotient
  `sin(√(Ahatᴴ Ahat) θ) (√(Ahatᴴ Ahat))⁻¹` whenever `Ahatᴴ Ahat` is positive definite (which
  holds unconditionally for every skew-Hermitian perturbation `Ahat = I + K` by
  `posDef_one_add_skewHermitian`).
