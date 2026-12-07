# Formalization of `arXiv:2411.08131v6`

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krzysztof Urbanowski, *"On some states minimizing uncertainty relations: A new look at these relations"* (`arXiv:2411.08131v6`), verified with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On some states minimizing uncertainty relations: A new look at these relations*
- **Author(s)**: Krzysztof Urbanowski
- **Copyright**: Copyright © 2026 Krzysztof Urbanowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08131 (`arXiv:2411.08131v6`); DOI: https://doi.org/10.1142/S0217732326501063; Modern Physics Letters A (MPLA), vol. 41, No 21, Article No. 2650106, (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

- **Canonical carriers**: Built directly over the complex inner-product-space quantum mechanics and multi-qubit operators in `PaperLib.LinearAlgebra.QuantumInformation` (`Defs`, `Basic`, `RobertsonSchrodinger`, `PauliGroup`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [../arxiv-2411.08131.lean](Papers/arxiv_2411_08131/) | Top-level paper export module |
| [Defs.lean](Papers/arxiv_2411_08131/Defs.lean) | Orthogonal fluctuations `orthFluctuation`, complex covariance `complexCovariance`, quantum Pearson coefficient `quantumPearsonCoeff`, intelligent states `IsIntelligentState`, and state sets `zeroCorrelationStates`, `classicalCorrelationStates`, `zeroRealCovarianceStates` |
| [Uncertainty.lean](Papers/arxiv_2411_08131/Uncertainty.lean) | Sections 1–2: HR and Robertson–Schrödinger derivations, precision comparison, Cauchy–Schwarz equality conditions, eigenstate vanishing, 3D obstruction and existence for orthogonal fluctuations, quantum Pearson coefficient, qubit separation, intelligent states (including saturation and single-qubit witness), and commutator-expectation characterization |
| [GellMannExamples.lean](Papers/arxiv_2411_08131/GellMannExamples.lean) | Section 3: Gell–Mann matrices $\lambda_3, \lambda_4, \lambda_5$ on `EuclideanSpace ℂ (Fin 3)`, $|\phi_1\rangle \in S_{\lambda_3\lambda_4}$ (including infinitude of $S_{\lambda_3\lambda_4}$), and $|\phi_2\rangle \in S_{[\lambda_3,\lambda_4]} \setminus S_{\lambda_3\lambda_4}$ |
| [SumUncertaintyAndSets.lean](Papers/arxiv_2411_08131/SumUncertaintyAndSets.lean) | Sections 4–5: two- and $n$-observable sum uncertainty relations, eigenvector and orthogonal-fluctuation collapses, state-set inclusions/identities (in both $\mathbb{C}^3$ and general $\dim \mathcal{H} \ge 3$), HR vs. Schrödinger sharpness, and the "two faces" equivalence |

## Source Correspondence

| Paper section / equation | Lean declaration(s) |
| :--- | :--- |
| Sec. 1, Eq. (`\ref{dF}`) | `stdDev_eq_sqrt_expectationValue_comp_sub_sq` |
| Sec. 1, Eqs. (`\ref{S}`), (`\ref{dAdB}`), equality (line 86) | `cauchy_schwarz_deviationOp`, `norm_inner_eq_mul_iff`, `norm_sq_complexCovariance_eq_iff` |
| Sec. 1, Eqs. (`\ref{R1a}`), (`\ref{Sch-1}`), (`\ref{R1+1}`), line 100 | `commutatorOp_deviationOp_eq`, `norm_sq_complexCovariance_eq_re_sq_add_im_sq`, `norm_sq_complexCovariance_eq_anticommutator_add_commutator` |
| Sec. 1, Eqs. (`\ref{Sch-2}`), (`\ref{Sch-3}`), (`\ref{R1}`), line 118 | `robertson_schrodinger_deviationOp`, `robertson_schrodinger_anticommutator`, `heisenberg_robertson_uncertainty`, `heisenberg_lower_bound_le_robertson_schrodinger` |
| Sec. 2, eigenstates (lines 127–135) | `eigenstate_right_vanishing`, `eigenstate_left_vanishing`, `eigenstate_uncertainty_sides_eq_zero` |
| Sec. 2, Eq. (`\ref{DA+DB}`), $\dim \mathcal{H} < 3$ vs. $\ge 3$ | `stdDev_smul_orthFluctuation`, `stdDev_eq_of_deviationOp_eq_smul_normalized`, `orthonormal_state_orthFluctuation`, `inner_orthFluctuation_eq_zero_iff`, `three_le_rank_of_orthogonal_deviations`, `not_exists_zeroCorrelationState_of_rank_lt_three`, `not_exists_zeroCorrelationState_of_finrank_lt_three`, `exists_noncommuting_zeroCorrelationState_of_three_le_rank`, `exists_noncommuting_zeroCorrelationState_of_three_le_finrank` |
| Sec. 2, Eqs. (`\ref{co1}`), (`\ref{co2}`), (`\ref{gen-ur}`), (`\ref{gen-ur1a}`) | `complexCovariance_eq_complexExpectation_comp_sub`, `complexCovariance_eq_zero_iff_comp_eq_mul`, `norm_complexCovariance_le_stdDev_mul`, `norm_complexExpectation_comp_sub_le_stdDev_mul` |
| Sec. 2, Eqs. (`\ref{r1}`), (`\ref{co3}`), (`\ref{r01}`), (`\ref{p1}`), (`\ref{p2}`) | `quantumPearsonCoeff_le_one`, `quantumPearsonCoeff_le_one_iff`, `complexCovariance_eq_stdDev_mul_inner_orthFluctuation`, `quantumPearsonCoeff_eq_norm_inner_orthFluctuation`, `quantumPearsonCoeff_sq_eq_norm_sq_inner_orthFluctuation`, `re_complexCovariance_eq_covariance`, `norm_sq_inner_orthFluctuation_eq_re_sq_add_im_sq` |
| Sec. 2, qubit $\mathrm{cov}=0 \ne \mathfrak{r}^2$ witness | `exists_zero_covariance_ne_zero_pearson` |
| Sec. 2, Eqs. (`\ref{cov3}`), (`\ref{r-2}`), (`\ref{i1}`), (`\ref{|z|}`) | `complexCovariance_self`, `complexCovariance_symm`, `complexCovariance_add_right`, `quantumPearsonCoeff_self`, `quantumPearsonCoeff_comm`, `quantumPearsonCoeff_eq_zero_iff_orthogonal`, `IsIntelligentState.norm_complexCovariance_eq`, `norm_complexCovariance_eq_iff`, `IsIntelligentState.robertson_schrodinger_eq`, `robertson_schrodinger_deviationOp_eq_iff`, `robertson_schrodinger_anticommutator_eq_iff`, `isIntelligentState_iff_quantumPearsonCoeff_eq_one`, `norm_eq_stdDev_div_of_deviationOp_eq_smul`, `exists_noncommuting_intelligentState` |
| Sec. 2, lines 251–259 | `inner_commutatorOp_eq_zero_iff_im_complexCovariance_eq_zero`, `inner_commutatorOp_eq_zero_of_complexCovariance_eq_zero` |
| Sec. 3, Eq. (18) (Gell–Mann $\lambda_3,\lambda_4,\lambda_5$) | `gellMann3Mat`, `gellMann4Mat`, `gellMann5Mat`, `isHermitian_gellMann3Mat`, `isHermitian_gellMann4Mat`, `isHermitian_gellMann5Mat`, `gellMann3Op`, `gellMann4Op`, `gellMann5Op`, `isSymmetric_gellMann3Op`, `isSymmetric_gellMann4Op`, `isSymmetric_gellMann5Op`, `commutatorOp_gellMann3Op_gellMann4Op`, `commutatorOp_gellMann3Op_gellMann4Op_ne_zero`, `heisenberg_robertson_gellMann3Op_gellMann4Op` |
| Sec. 3, Eqs. (`\ref{phi-l}`)–(`\ref{R2-la}`) ($|\phi_1\rangle$) | `phi1State`, `isNormalizedState_phi1State`, `deviationOp_gellMann3Op_phi1State`, `deviationOp_gellMann4Op_phi1State`, `stdDev_gellMann3Op_phi1State_pos`, `stdDev_gellMann4Op_phi1State_pos`, `complexCovariance_gellMann3Op_gellMann4Op_phi1State`, `phi1State_mem_zeroCorrelationStates`, `phi1State_mem_zeroRealCovarianceStates`, `infinite_zeroCorrelationStates_gellMann`, `stdDev_mul_ge_zero_phi1State` |
| Sec. 3, Eqs. (`\ref{phi-2-lambda}`)–(`\ref{dl-dl-2}`) ($|\phi_2\rangle$) | `phi2State`, `isNormalizedState_phi2State`, `complexExpectation_gellMann5Op_phi2State`, `inner_commutatorOp_gellMann3Op_gellMann4Op_phi2State`, `variance_gellMann3Op_phi2State`, `variance_gellMann4Op_phi2State`, `complexCovariance_gellMann3Op_gellMann4Op_phi2State`, `complexExpectation_gellMann3Op_comp_gellMann4Op_phi2State`, `quantumPearsonCoeff_gellMann3Op_gellMann4Op_phi2State_pos`, `exists_uncorrelated_and_correlated_states_gellMann`, `stdDev_mul_ge_one_third_phi2State`, `phi2State_mem_classicalCorrelationStates`, `phi2State_not_mem_zeroCorrelationStates`, `phi2State_not_mem_zeroRealCovarianceStates`, `phi2State_not_eigenvector` |
| Sec. 4, Eqs. (`\ref{n-t}`)–(`\ref{n-t4}`), collapses | `sum_uncertainty_stdDev`, `norm_sq_add_le_two_mul_add`, `sum_uncertainty_variance`, `sum_uncertainty_eigenstate_collapse`, `variance_add_eq_of_orthogonal_deviations`, `sum_uncertainty_orthogonal_collapse`, `sum_uncertainty_orthogonal_collapse_sq` |
| Sec. 4, Eqs. (`\ref{t-n}`), (`\ref{t-n1}`) | `norm_sum_le_sum_norm`, `sum_uncertainty_finset_stdDev`, `sum_uncertainty_fin_stdDev` |
| Sec. 5, two faces, $S_{AB}$, $S_{[A,B]}$, $S_{\{A,B\}}$, Eq. (`\ref{gen-ur3}`) | `uncertainty_two_faces`, `mem_classicalCorrelationStates_iff_commutator`, `classicalCorrelationStates_eq_commutator_zero`, `complexCovariance_eq_coe_covariance_of_mem_classicalCorrelationStates`, `zeroCorrelationStates_subset_classicalCorrelationStates`, `zeroCorrelationStates_eq_classical_inter_zeroReal`, `strict_subset_classicalCorrelationStates_gellMann`, `exists_noncommuting_strict_subset_classicalCorrelationStates_of_three_le_rank`, `stdDev_mul_ge_abs_covariance_of_mem_classicalCorrelationStates`, `heisenberg_lower_bound_eq_robertson_schrodinger_iff_mem_zeroReal`, `heisenberg_lower_bound_lt_robertson_schrodinger_of_not_mem_zeroReal`, `zero_lower_bound_on_zeroCorrelationStates`, `robertson_schrodinger_rhs_eq_zero_of_mem_zeroCorrelationStates`, `not_eigenvector_of_mem_zeroCorrelationStates` |
