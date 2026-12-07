# Maximum Principle Preserving Time Implicit DGSEM for Nonlinear Scalar Conservation Laws

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Florent Renac, *"Maximum principle preserving time implicit DGSEM for nonlinear scalar conservation laws"* (`arXiv:2406.14317v1`, June 2024).

All definitions, intermediate lemmas, main theorems, corollaries, and analytical remarks in Sections 1–5 are formalized in `namespace Papers.arxiv_2406_14317` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with reusable finite-volume and Tychonoff–Brouwer fixed-point foundations placed in `PaperLib`.

## Source & Attribution

- **Title:** Maximum principle preserving time implicit DGSEM for nonlinear scalar conservation laws
- **Author:** Florent Renac
- **Source:** [https://arxiv.org/abs/2406.14317](https://arxiv.org/abs/2406.14317) (`arXiv:2406.14317v1`, 2024-06-20)
- **Copyright:** © 2024 the author(s)
- **License:** [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer:** Per §5 of the CC BY 4.0 license, the original work and this adaptation are provided as-is, without warranties or conditions of any kind.
- **Adaptation & non-endorsement notice:** Adapted (AI-generated Lean 4 formalization) from `arXiv:2406.14317v1`; mathematical statements and proofs were translated and formalized in Lean 4. No endorsement by the original author is implied.

## Modules

### `PaperLib` Foundations
- `PaperLib.Topology.FixedPoint.TychonoffBox`: Coordinate boxes in product spaces `ι → ℝ` and the Tychonoff–Brouwer fixed-point theorem (`FixedPoint.exists_fixedPt_coordBox`, `FixedPoint.exists_fixedPt_pi_Icc`) via finite-dimensional Brouwer approximation.
- `PaperLib.NumericalAnalysis.FiniteVolume.ScalarRiemannEntropy`: Harten–Lax–van Leer Riemann-fan averages (`riemannFanAvg`), Godlewski–Raviart three-point monotone conservative schemes (`IsMonotoneConservativeFlux`, `threePointStep`, `kruzkovNumericalFlux`, `numericalEntropyFlux`), directional Godunov/Rusanov bridges, and CFL sharpness witnesses.

### `Papers.arxiv_2406_14317` Modules
- `Papers/arxiv-2406.14317/Defs.lean`: Physical flux Lipschitz predicate (`IsFluxLipschitzOn`), strictly convex `C²` entropies (`IsStrictConvexEntropy`), Tadmor EC spatial/temporal fluxes (`ecFlux`, `IsECFlux`, `ecTimeFlux`), monotone interface fluxes (`IsMonotoneInterfaceFlux`), curvilinear 2D DGSEM mesh (`DGSEMMesh`), discrete residual/graph-viscosity operators, and backward Euler / space-time scheme predicates.
- `Papers/arxiv-2406.14317/DGSEMAlgebra.lean`: Cell-average weights, GLL summation-by-parts (SBP) identities, skew-symmetric split residuals, Crandall–Tartar spatial contraction tools, and exponentially weighted `L¹` cell weights (`cellExpWeight`).
- `Papers/arxiv-2406.14317/FluxLemmas.lean`: Lemma 2.1 (`hec_over_fan_mpp`, `hec_over_fan_entropy`, `hec_over_fan_kruzkov`, `betaEC_pos_and_le_half`), Lemma 2.2 (`olEta_sub_le`), Remark 2.3 (`halfSq`, `betaEC_halfSq`, `ecFlux_halfSq_sub_le`), and Tadmor interface entropy comparisons.
- `Papers/arxiv-2406.14317/BackwardEulerCore.lean` & `BackwardEulerUniq.lean`: Fixed-point existence, convex-combination entropy stability, and exponentially weighted `L¹` uniqueness engine for backward Euler DGSEM.
- `Papers/arxiv-2406.14317/BackwardEuler.lean`: Section 3 results — cell-average conservation (`backwardEuler_cellAverage_eq`), Lemma 3.1 (`backwardEuler_noGV_entropy_ineq*`), Theorem 3.2 (`existsUnique_backwardEulerDGSEMSolution`), Corollary 3.3 (`backwardEulerDGSEMSolution_mem_Icc_of_sub`, `backwardEulerDGSEMSolution_min_max_fintype`), Theorem 3.4 (`backwardEulerDGSEMSolution_entropy_ineq*`), Kružkov inequalities (`backwardEulerDGSEMSolution_kruzkov_ineq*`), Remark `rk:square_entropy2` (`backwardEuler_squareEntropy_threshold`), and symmetric non-EC flux remarks (`backwardEuler_nonEC_symmFlux_existUnique_and_mp`, `backwardEuler_centralFlux_existUnique_and_es`).
- `Papers/arxiv-2406.14317/SpaceTimeExist.lean`, `SpaceTimeUniq.lean`, & `SpaceTime.lean`: Section 4 results — cell-average conservation (`spaceTime_cellAverage_eq`), Lemma 4.1 (`spaceTime_noGV_entropy_ineq*`), Theorem 4.2 (`exists_spaceTimeDGSEMSolution_mem_Icc`, `unique_spaceTimeDGSEMSolution_mem_Icc`, `existsUnique_spaceTimeDGSEMSolution`), Corollary 4.3 (`spaceTimeDGSEMSolution_mem_Icc_of_sub`, `spaceTimeDGSEMSolution_min_max_fintype`), Theorem 4.4 (`spaceTimeDGSEMSolution_entropy_ineq*`), Kružkov inequalities (`spaceTimeDGSEMSolution_kruzkov_ineq*`), square-entropy threshold (`spaceTime_squareEntropy_threshold`), sparse low-order operator identities (`rk:sparse_low_order`: `sparseStiffness*`, `sparseDiffMatrix*`), and 1D scaling-limiter equivalence (`scalingLimiter_1d_equiv`, `scalingLimiter_1d_tendsto_zero`).
- `Papers/arxiv-2406.14317/SparseDefs.lean`, `SparseBackwardEulerCore.lean`, `SparseBackwardEulerUniq.lean`, & `SparseBackwardEuler.lean`: Remark `rk:sparse_low_order` backward Euler formalization (`SparseDGSEMMesh`, `IsSparseBackwardEulerDGSEMSolution`, `sparseBackwardEuler_exist_uniq_mem_Icc`, `sparseBackwardEuler_mem_Icc_of_sub`, `sparseBackwardEuler_min_max_fintype`, `sparseBackwardEuler_entropy_ineq*`, `sparseBackwardEuler_kruzkov_ineq*`).
- `Papers/arxiv-2406.14317/SparseSpaceTimeAlgebra.lean`, `SparseSpaceTimeExist.lean`, `SparseSpaceTimeUniq.lean`, & `SparseSpaceTime.lean`: Remark `rk:sparse_low_order` space-time formalization (`IsSparseSpaceTimeDGSEMSolution`, `sparse_temporal_mmatrix_coercivity`, `exists_sparseSpaceTimeDGSEMSolution_mem_Icc`, `unique_sparseSpaceTimeDGSEMSolution_mem_Icc`, `existsUnique_sparseSpaceTimeDGSEMSolution`, `sparseSpaceTime_mem_Icc_of_sub`, `sparseSpaceTime_min_max_fintype`, `sparseSpaceTime_entropy_ineq*`, `sparseSpaceTime_kruzkov_ineq*`).
- `Papers/arxiv-2406.14317/Witnesses.lean`: Unconditional non-degenerate joint-hypothesis witnesses on a 2×2 periodic quadrilateral mesh (`periodicQuadMesh2x2` and `periodicQuadSparseMesh2x2`) for Burgers/Rusanov data (`nonvacuity_backwardEuler_exist_uniq_and_entropy`, `nonvacuity_spaceTime_exist_uniq_and_entropy`, `nonvacuity_sparse_backwardEuler`, `nonvacuity_sparse_spaceTime`), together with the Section 2.3.2 interface-flux CFL counterexample and sharp repair.
- `Papers/arxiv-2406.14317.lean`: Top-level umbrella module re-exporting all paper modules.

## Paper-to-Lean Correspondence

| Paper Item (`article_implicit_DGSEM_scalar_NL_eqn.tex`) | Lean Declaration(s) in `Papers.arxiv_2406_14317` |
|---|---|
| Eq `(1.4)` (`eq:flux_lipschitz_cst`, L193) | `IsFluxLipschitzOn`, `norm_flux_sub_le_of_isFluxLipschitzOn` |
| Eq `(1.7)` (`eq:sol_Riemann_pb`, L209–214) | `NumericalAnalysis.FiniteVolume.riemannFanAvg_mem_Icc`, `riemannFanAvg_entropy_le_*` |
| Lemma 2.1 (`th:hec_over_fan`, L456–475) | `hec_over_fan_mpp`, `hec_over_fan_entropy`, `hec_over_fan_kruzkov`, `betaEC_pos_and_le_half` |
| Lemma 2.2 (`th:ineq_oleta`, L500–506) | `olEta_sub_le` |
| Remark 2.3 (`rk:square_entropy1`, L520–522) | `halfSq`, `isStrictConvexEntropy_halfSq`, `betaEC_halfSq`, `ecFlux_halfSq_sub_le` |
| Eqs `(2.20)`–`(2.21)` (`eq:MPP_interface_flux`, `eq:ES_interface_flux`, L527–539) | `interfaceFlux_sharp_cfl_repair`, `interfaceFlux_cfl_alpha_ge_Lf_counterexample` |
| Eq `(3.2)` (`eq:DGSEM_cell_averaged_2d`, L569) | `backwardEuler_cellAverage_eq`, `backwardEuler_cellAverage_eq_of_isECFlux` |
| Lemma 3.1 (`th:ES_BE_DGSEM_noGV`, L577–583) | `backwardEuler_noGV_entropy_ineq`, `backwardEuler_noGV_entropy_ineq_global` |
| Theorem 3.2 (`th:exist_uniq_sol_BE_GV`, L591–599) | `exists_backwardEulerDGSEMSolution_mem_Icc`, `unique_backwardEulerDGSEMSolution_mem_Icc`, `existsUnique_backwardEulerDGSEMSolution` |
| Corollary 3.3 (`th:corollary_MP_BE_GV`, L750–757) | `backwardEulerDGSEMSolution_mem_Icc_of_sub`, `backwardEulerDGSEMSolution_min_max_fintype` |
| Theorem 3.4 (`th:ES_sol_BE_GV`, L764–772) | `backwardEulerDGSEMSolution_entropy_ineq`, `backwardEulerDGSEMSolution_entropy_ineq_global` |
| Non-EC symmetric flux remark (L797–799) | `backwardEuler_nonEC_symmFlux_existUnique_and_mp`, `backwardEuler_centralFlux_existUnique_and_es` |
| Remark (`rk:square_entropy2`, L802–804) | `maxOffDiagDiffRatio_eq_transpose_ratio`, `backwardEuler_squareEntropy_threshold` |
| Space-time cell average (L848) | `spaceTime_cellAverage_eq` |
| Lemma 4.1 (`th:ES_stDGSEM_noGV`, L854–861) | `spaceTime_noGV_entropy_ineq`, `spaceTime_noGV_entropy_ineq_global` |
| Theorem 4.2 (`th:exist_uniq_sol_stDGSEM_GV`, L878–886) | `exists_spaceTimeDGSEMSolution_mem_Icc`, `unique_spaceTimeDGSEMSolution_mem_Icc`, `existsUnique_spaceTimeDGSEMSolution` |
| Corollary 4.3 (`th:corollary_MP_st_DGSEM`, L965–971) | `spaceTimeDGSEMSolution_mem_Icc_of_sub`, `spaceTimeDGSEMSolution_min_max_fintype` |
| Theorem 4.4 (`th:ES_sol_st_DGSEM`, L974–982) | `spaceTimeDGSEMSolution_entropy_ineq`, `spaceTimeDGSEMSolution_entropy_ineq_global` |
| Kružkov entropies remark (L995–998) | `backwardEulerDGSEMSolution_kruzkov_ineq*`, `spaceTimeDGSEMSolution_kruzkov_ineq*` |
| Sparse low-order remark (`rk:sparse_low_order`, L1006–1009) | `sparseStiffness*`, `sparseDiffMatrix*`, `sparseDiffMatrix_satisfiesMetricIdentities_*`, `SparseDGSEMMesh`, `sparseBackwardEuler_exist_uniq_mem_Icc`, `sparseBackwardEuler_entropy_ineq*`, `existsUnique_sparseSpaceTimeDGSEMSolution`, `sparseSpaceTime_entropy_ineq*` |
| Section 5 1D scaling-limiter comparison (L1052–1055) | `scalingLimiter_1d_equiv`, `scalingLimiter_1d_tendsto_zero` |

## Formalization Notes

- **Interface-flux CFL threshold in Section 2.3.2 (`article_implicit_DGSEM_scalar_NL_eqn.tex:527-537`, `arXiv:2406.14317v1`):** The text states `L_1 + L_2 ≥ L_f` and writes `(2.20)`–`(2.21)` for `α ≥ L_f`. When `L_1 + L_2 > 2 L_f`, the weaker bound `α ≥ L_f` is insufficient for the three-point interface update to remain in `[m, M]`: `Papers.arxiv_2406_14317.interfaceFlux_cfl_alpha_ge_Lf_counterexample` and `Papers.arxiv_2406_14317.not_threePointStep_mem_Icc_of_alpha_ge_Lf` construct an explicit example (`f = 0`, `L_f = 0`, Rusanov interface flux with `L_1 = L_2 = 1/2`, `α = 1/4 ≥ L_f`) whose three-point update equals `-1 ∉ [0, 1]`. Under the sharp Godlewski–Raviart condition `α ≥ (L_1 + L_2) / 2`, both `(2.20)` and `(2.21)` hold (`Papers.arxiv_2406_14317.interfaceFlux_sharp_cfl_repair`). Because `α` is an internal auxiliary parameter in the proofs of Theorems 3.2, 3.4, 4.2, and 4.4, choosing `α ≥ max 1 ((L_1 + L_2) / 2)` inside those proofs leaves all downstream theorems verbatim intact.
- **Direct `ν = 0` space-time uniqueness (`article_implicit_DGSEM_scalar_NL_eqn.tex:889-960`, `arXiv:2406.14317v1`):** The proof of Theorem 4.2 (`th:exist_uniq_sol_stDGSEM_GV`) introduces a temporal regularization parameter `ν > 0` and passes to `ν → 0` via Jittorntrum's nonsmooth implicit function theorem. `Papers.arxiv_2406_14317.unique_spaceTimeDGSEMSolution_mem_Icc` establishes uniqueness directly at `ν = 0` by exploiting the M-matrix coercivity of the temporal summation-by-parts operator, without requiring an auxiliary continuation step.
- **Square-entropy threshold transpose symmetry (`rk:square_entropy2`, `article_implicit_DGSEM_scalar_NL_eqn.tex:802-804`, `arXiv:2406.14317v1`):** The paper writes `max_{k ≠ l} |D^p_{kl}| / ω_k` in `rk:square_entropy2` versus `max_{k ≠ l} |D^p_{kl}| / ω_l` in `(3.4)`. By the summation-by-parts identity `Q^p + (Q^p)ᵀ = diag(-1, 0, …, 0, 1)`, the two maxima are equal (`Papers.arxiv_2406_14317.maxOffDiagDiffRatio_eq_transpose_ratio`).
- **Scope note on Section 5 (`sec:num_xp`):** The empirical numerical simulations and plots in Section 5 (`fig:burgers`, `fig:bukley_leverett`, `tab:def_pbs`) are computational illustrations rather than proved mathematical claims; the analytical scaling-limiter equivalence and large-viscosity limit stated in Section 5 (L1052–1055) are formalized in `scalingLimiter_1d_equiv` and `scalingLimiter_1d_tendsto_zero`.
