# Tensor Train Solution to Uncertain Optimization Problems with Shared Sparsity Penalty

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Harbir Antil, Sergey Dolgov, and Akwum Onwunta**, *Tensor train solution to uncertain optimization problems with shared sparsity penalty*, `arXiv:2411.03989v2` (2025-09-17, `arXiv math.OC (2025)`).

## Scope

All mathematical definitions, constructions, intermediate identities, and Propositions 1–3 from Sections 1–4 and Appendix A of `arXiv:2411.03989v2` (2025-09-17) are formalized inside `namespace Papers.arxiv_2411_03989` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero unproved conjecture or preprint hypotheses. Numerical runtime, rank, and error tables and MATLAB benchmark figures in Sections 4.1–4.2 are empirical computations rather than theorem statements; all mathematical models, boundary conditions, operators, performance metrics, and rank bounds appearing in Sections 4.1–4.2 are formalized.

## Module Map

| Module | Paper Coverage | Main Definitions & Theorems |
|:--- |:--- |:--- |
| `SharedSparsityPenalty.lean` | Sections 1 & 2.1 (Eqs. (3), (4), (6), (10)) | `sharedSparsityPenalty`, `weightedDensityMeasure`, `monteCarloPenalty`, `contLagrangian`, `convexOn_sharedSparsityPenalty`, `lipschitzWith_sharedSparsityPenalty`, `sharedSparsityPenalty_sub_zero_le`, `sharedSparsityPenalty_zero_eps_eq_zero_iff`, `exists_memLp_not_integrable_sqrt_slice_sq_real` |
| `ReducedSparsity.lean` | Sections 2.3 & 2.5 (Eqs. (24), (25), Propositions 1 & 2) | `reducedSparsityObjective`, `reducedHalfSparsityObjective`, `strongConvexOn_reducedSparsityObjective`, `existsUnique_reducedSparsityMinimizer`, `existsUnique_pdeSubspaceReducedSparsityMinimizer_integral`, `norm_sq_minimizer_sub_le_prop2`, `norm_sq_pdeSubspaceMinimizer_sub_le` |
| `DiscretePenalty.lean` | Section 2.2 (Eqs. (14), (15)) | `blockDiagMatrix`, `weightKronecker`, `lqPenalty`, `lqPenaltyGrad`, `lqExactPenaltyHess`, `hasFDerivAt_lqPenalty`, `hasFDerivAt_lqPenaltyGrad`, `posSemidef_lqExactPenaltyHess`, `lqPenalty_mc`, `nodalLagrange_quadrature_penalty_eq` |
| `DiscreteKKT.lean` | Sections 2.1 & 2.3 | `lqDiscreteObjective`, `lqDiscreteLagrangian`, `lqGrad`, `lqExactHess`, `hasFDerivAt_lqDiscreteLagrangian`, `hasFDerivAt_lqGrad`, `IsDiscreteKKTPoint`, `isDiscreteKKTPoint_minimizes_feasible`, `lqDiscreteLagrangian_mc` |
| `ApproxNewton.lean` | Section 2.4 & Algorithm 1 (Eq. (20)) | `lqApproxPenaltyHess`, `posSemidef_lqApproxPenaltyHess_sub_exact`, `quadForm_lqApproxPenaltyHess_sub_exact_le`, `lqApproxPenaltyHess_sub_exact_diag_le`, `lqApproxHess`, `lqApproxHess_mulVec_sub_lqGrad`, `decoupledKKTMatrix`, `approxNewtonStep`, `approxNewtonStep_eq_self_iff_lqGrad_eq_zero`, `approxNewtonStep_beta_zero_exact`, `lqDiscreteReducedObjective_approxNewtonStep_le` |
| `TensorTrainQuadrature.lean` | Section 3.1 (Eq. (26)) & Section 4.1 quadrature | `ttQuadSuffixMat`, `ttExpectation`, `ttExpectation_eq_sum_prod`, `ttHadamardMul`, `ttHadamardSq`, `admitsTTWithRanks_sq`, `ttExpectation_ttHadamardSq`, `ttExpectation_gaussLegendre_factorized`, `ttExpectation_gaussLegendre_sum_factorized` |
| `BlockTensorTrain.lean` | Sections 3.1 & 3.2 (Eqs. (28), (29), (30), (41)) & Appendix A | `BlockTT`, `BlockTT.blockTTExpectation`, `BlockTT.fBlockTTEval`, `BlockTT.fBlockTTEval_pts_of_lagrange`, `SemiDiscreteBlockTT`, `SemiDiscreteBlockTT.add`, `SemiDiscreteBlockTT.stack3`, `SemiDiscreteBlockTT.sampleToBlockTT` |
| `BlockTTCross.lean` | Section 3.2 (Eqs. (32)–(35)) | `ttCrossLeftPrefix`, `ttCrossRightSuffix`, `ttCrossFrame`, `isUnit_ttCrossFrame_of_cartesian`, `ttCrossExpandLeft_maxvolCoeff_mul`, `ttCrossExpandRight_maxvolCoeff_mul`, `blockTTCrossFrame`, `truncateBlockCoreSVD`, `frobenius_norm_sub_truncateBlockCoreSVD_le_of_rank_le`, `truncateBlockCoreRightSVD` |
| `EllipticRankBound.lean` | Section 4.1 (Proposition 3) & Appendix A (parametric KKT system and Schur-complement splitting) | `ellipticKKTMat`, `irlsControlMat`, `lqGrad_eq_zero_iff_forall_ellipticKKTMat`, `ellipticSchur`, `isUnit_ellipticSchur`, `existsUnique_ellipticKKTMat_solution`, `ellipticLamTT`, `ellipticStackedTT_rank_le_seven_and_solves_kkt`, `ellipticSampledBlockTT_rank_le_seven`, `approxNewtonStep_elliptic_rank_le_seven` |
| `EllipticBenchmark.lean` | Section 4.1 1D (`d = 4`) & 2D (`d = 6`) Elliptic PDE (Eqs. (43)–(46)) | `elliptic1DViscosity`, `ellipticUniformDensity`, `elliptic1DTargetState`, `elliptic1DBenchmark_rank_le_seven`, `elliptic2DCorner1`, `elliptic2DEdgeLeft`, `elliptic2DEdge_corner_continuity`, `elliptic2DBilinearLift_matches_edges`, `elliptic2DBenchmark_rank_le_eleven` |
| `TopologyCompliance.lean` | Section 4.2 (compliance minimization, material/volume constraints, smoothed shared-sparsity penalty, and thresholded material standard deviation) | `discreteCompliance`, `hasDerivAt_discreteCompliance`, `helmholtzFilterMatrix`, `simpKleYoungModulus`, `sequentialVolBoxProj`, `meanInteriorTTRank`, `materialThresholdStd`, `variance_thresholdedMaterialIndicator`, `materialThresholdStd_le_half` |

## Formalization Notes

**Paper**: Harbir Antil, Sergey Dolgov, and Akwum Onwunta, *Tensor train solution to uncertain optimization problems with shared sparsity penalty* (`arXiv:2411.03989v2`, 2025-09-17).

- **Finite spatial measure in Proposition 1**: In Section 2.5 of the preprint, boundedness of the physical domain $D$ is stated explicitly in Proposition 2, while Proposition 1 (Eq. (25)) leaves finiteness of the spatial measure implicit (as is standard in PDE optimal control and in the cited source Li & Stadler 2019). The Lean formalization (`existsUnique_reducedSparsityMinimizer`, `existsUnique_pdeReducedSparsityMinimizer`, and `existsUnique_pdeSubspaceReducedSparsityMinimizer_integral` in `ReducedSparsity.lean`) explicitly includes `[IsFiniteMeasure μ_x]`. This hypothesis is required for finiteness and integrability of the shared-sparsity penalty $\mathcal{R}_\varepsilon$ on $L^2(\mu_x \times \mu_\xi)$, as witnessed on an infinite spatial measure space by `exists_memLp_not_integrable_sqrt_slice_sq_real` in `SharedSparsityPenalty.lean`.
- **Objective $1/2$-scaling convention in Propositions 1 and 2**: Section 2.3 defines the linear-quadratic objective with a $1/2$ factor ($\frac{1}{2}\|y - y_d\|^2 + \frac{\alpha}{2}\|u\|^2$, yielding strong convexity modulus $\alpha$), whereas Section 2.5, Eq. (25) omits the $1/2$ factor ($\|A^{-1}(Bu+f) - y_d\|^2 + \alpha\|u\|^2$, yielding strong convexity modulus $2\alpha$). `ReducedSparsity.lean` formalizes both objectives (`reducedHalfSparsityObjective` and `reducedSparsityObjective`): `norm_sq_halfMinimizer_sub_le` establishes the sharp Proposition 2 bound $\|u_\varepsilon - u_0\|^2 \le \varepsilon \beta \alpha^{-1} |D|$ for the $1/2$-scaled objective, and for the unscaled objective of Eq. (25) we prove both the tighter factor-of-$1/2$ bound (`norm_sq_minimizer_sub_le`) and the stated Proposition 2 bound (`norm_sq_minimizer_sub_le_prop2` and `norm_sq_pdeSubspaceMinimizer_sub_le`).

## Source & Attribution

- **Title**: *Tensor train solution to uncertain optimization problems with shared sparsity penalty*
- **Author(s)**: Harbir Antil, Sergey Dolgov, Akwum Onwunta
- **Copyright**: Copyright © 2025 Harbir Antil, Sergey Dolgov, Akwum Onwunta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03989 (`arXiv:2411.03989v2`, 2025-09-17); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
