# Formalization of arXiv:2403.03331 — *Verification of First-Order Methods for Parametric Quadratic Optimization*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Verification of first-order methods for parametric quadratic optimization*
- **Author(s)**: Vinit Ranjan, Bartolomeo Stellato
- **Copyright**: Copyright © 2025 Vinit Ranjan, Bartolomeo Stellato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03331 (`arXiv:2403.03331v2`); DOI: https://doi.org/10.1007/s10107-025-02261-w; *Mathematical Programming* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Paper**: Vinit Ranjan and Bartolomeo Stellato, *Verification of First-Order Methods for Parametric Quadratic Optimization* ([arXiv:2403.03331](https://arxiv.org/abs/2403.03331))
- **Source**: `perf_verify_qp.tex`
- **Root umbrella**: `Papers/arxiv_2403_03331.lean` (`Papers.arxiv_2403_03331`)
- **Reusable `PaperLib` Infrastructure Built**:
  - `PaperLib.Optimization.Conic.RankOneLift`
  - `PaperLib.Optimization.FirstOrder.GradientResidualContraction`
  - `PaperLib.Computability.Complexity.ZeroOneIP`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). All paper-specific declarations live in `namespace Papers.arxiv_2403_03331`.

## Highlights & Architectural Design

1. **Reusable Conic Lifting, First-Order Contraction, and Complexity Foundations**:
   - Developed `PaperLib.Optimization.Conic.RankOneLift` providing general Schur-complement rank-one lifting (`Matrix.rankOneLift`), trace relaxations bridged to `ProperCone.psdCone`, RLT box matrices with exact converse recovery theorems, Ehlers' PLANET secant and RLT trace cuts, and tight interval / Hölder-conjugate $\ell_p$-ball affine bound propagation (`Optimization.lpAffineUpper`).
   - Developed `PaperLib.Optimization.FirstOrder.GradientResidualContraction` proving coordinate-free arbitrary-step gradient contraction `max |1 - t m| |1 - t M|` (`Optimization.gradStepContraction`) on real inner product spaces and global uniqueness/optimality of the step size $t^\star = 2 / (m + M)$ for both distance contraction and consecutive fixed-point residuals.
   - Developed `PaperLib.Computability.Complexity.ZeroOneIP` formalizing canonical $0$-$1$ Integer Programming (`Computability.ZeroOneIPInstance`, `zeroOneIPLanguage`) with prefix-free unary encoding, $\mathrm{NP}$ membership, and Karp's polynomial-time reduction from 3-SAT (`zeroOneIPLanguage_isNPComplete`).
2. **Exact Verification Problem `(VP)`, PEP Invariance, and Unconditional $\mathrm{NP}$-Hardness (`Primitives.lean`, `UnconstrainedQP.lean`, `Complexity.lean`)**:
   - Formalized parametric convex QPs (`IsPQPFeasible`, `IsPQPOptimal`) over extended real boxes, operator-chain trajectories (`operatorChain`), worst-case residual optimization (`vpOptVal`, `IsVerifiedWithin`), and primitive affine and element-wise maximum steps.
   - Proved domain-translation and isometric/orthogonal invariance of PEP (`StrongConvexOn` + `TauCeti.HasLipschitzGrad`), closed-form unconstrained QP iterates, Yakubovich $\mathcal{S}$-lemma zero-gap equivalences (`sSup_uqpZOnlyObj_eq_sSup_sdp`, `sSup_uqpThetaOnlyObj_eq_sSup_sdp`), and `Fin 2` warm-start, parameter-asymmetry, and Hessian-rotation witnesses.
   - Proved Theorem 4.1 both at the continuous quadratic maximization level (`sSup_ereal_ipCenteredNormSq_eq_iff_hasSol`, `vpOptVal_ipVPOp_eq_iff_hasSol`) and as an unconditional polynomial-time Karp reduction (`affineVPLanguage_isNPHard : Computability.IsNPHard encodeAffineVP affineVPLanguage`).
3. **Semidefinite Relaxations and RLT / $\ell_p$-Propagation / PLANET Tightening (`Relaxations.lean`, `Tightening.lean`)**:
   - Formalized Lemma B.1 (`trace_mul_nonneg_of_mem_psdCone`), Propositions 4.1–4.6 (`vpObjExact_le_vpObjRelaxed`, `affineExactSet_subset_affineRelaxSet`, `maxExactSet_subset_maxRelaxSet`, `hypercubeExactSet_subset_hypercubeRelaxSet`, `polyhedraExactSet_subset_polyhedraRelaxSet`, `l2BallExactSet_subset_l2BallRelaxSet`), all Table 1 proximal operator lifts, inductive $K$-step interval and $\ell_p$ bound propagators (`propagateStepBounds`, `propagateStepBoundsLp`), and RLT/PLANET tightening cuts with machine-checked counterexamples and sharp repairs for degenerate equality boxes and varying parametric thresholds.
4. **End-to-End First-Order Method Benchmarks & Source Discrepancy Repairs (`NonnegativeLS.lean`, `NetworkUtility.lean`, `Lasso.lean`, `OptimalControl.lean`)**:
   - Formalized all four Section 5 benchmark families and their five algorithms: Projected Gradient Descent + Altschuler–Parrilo silver schedules + Appendix C $K = 2$ consensus VPSDP for NNLS; conic complementarity + Douglas–Rachford splitting + Mattingley–Boyd heuristic warm-start for Network Utility Maximization; ISTA + Beck–Teboulle FISTA + least-squares warm-start + global solver optimality gap for Lasso; and 2D vehicle rollout condensation + Banjac–Goulart–Stellato–Boyd OSQP-ADMM + receding-horizon shift warm-start + scalar vs diagonal $\rho$ comparison for Optimal Control.
   - Identified and formally proved compiling counterexamples and sharp repairs for source statement discrepancies (documented under `## Formalization Notes` below).

## Source-to-Lean Correspondence

All paper declarations below live in `namespace Papers.arxiv_2403_03331` (unless qualified by `PaperLib` modules).

| Paper Item (`arXiv:2403.03331`) | Primary Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1.1 (Eqs. (1)–(3): PQP, FOM iteration, verification condition) | `Primitives.lean` | `IsPQPFeasible`, `IsPQPOptimal`, `fixedPointResidual`, `IsFOMTrajectory`, `vpResidualSq` |
| Sec. 2 (Problem (VP), Eqs. (4)–(6): operator chain, affine and element-wise max steps) | `Primitives.lean` | `vpOptVal`, `IsVerifiedWithin`, `operatorChain`, `IsAffineStep`, `affineStepOp`, `eq_vecMax_param_iff`, `gradStepVec`, `nesterovMatA`, `IsCoordProxMin`, `IsSetProxMin` |
| Sec. 3 & App. A (Sec. 3.1, Proposition 3.1) | `GradientResidualContraction.lean`, `UnconstrainedQP.lean` | `strongConvexOn_comp_linearIsometryEquiv_iff`, `pep_two_param_radius_conservatism`, `uqpGradIter_eq_closedForm`, `norm_gradStepIter_sub_pred_le_and_optimal_step`, `sSup_uqpZOnlyObj_eq_sSup_sdp`, `sSup_uqpThetaOnlyObj_eq_sSup_sdp`, `fin2_initial_set_comparison`, `fin2_parameter_set_comparison`, `fin2_quadratic_rotation_comparison` |
| Sec. 4.1 & App. B.1 (Theorem 4.1, 0–1 IP to QP and (VP) reductions) | `ZeroOneIP.lean`, `Complexity.lean` | `ZeroOneIPInstance`, `zeroOneIPLanguage_isNPComplete`, `ipCenteredNormSq`, `sSup_ereal_ipCenteredNormSq_eq_iff_hasSol`, `vpOptVal_ipVPOp_eq_iff_hasSol`, `AffineVPInstance`, `zeroOneIPToAffineVP`, `affineVPLanguage_isNPHard` |
| Sec. 4.2–4.4 & App. B.2–B.7 (Lemma B.1, Propositions 4.1–4.6, Table 1) | `RankOneLift.lean`, `Primitives.lean`, `Relaxations.lean` | `trace_mul_nonneg_of_mem_psdCone`, `vpObjExact_le_vpObjRelaxed`, `vpOptVal_le_of_trajectory_sdp_lift`, `affineExactSet_subset_affineRelaxSet`, `maxExactSet_subset_maxRelaxSet`, `table1_quadProx_counterexample`, `isCoordProxMin_scaledQuad_iff_mulVec_eq`, `IsNonnegProxRelaxed`, `IsBoxProxRelaxed`, `IsL1ProxRelaxed2d`, `IsL1ProxRelaxed3d`, `hypercubeExactSet_subset_hypercubeRelaxSet`, `polyhedraExactSet_subset_polyhedraRelaxSet`, `l2BallExactSet_subset_l2BallRelaxSet` |
| Sec. 4.5 (Tightening: RLT Eq. (18), $\ell_p$ bound propagation Eq. (21), PLANET Eqs. (23) & (26)) | `RankOneLift.lean`, `Tightening.lean` | `IsRltRelaxedBox`, `rlt_degenerate_box_counterexample`, `mem_boxSet_of_isRltRelaxedBox_of_lt`, `mem_boxSet_of_isRltRelaxedBox_of_posSemidef_rankOneLift`, `lpAffine_strict_tighter_than_intervalAffine_fin_two`, `propagateStepBounds`, `propagateStepBoundsLp`, `planetRltLiftedExpr_nonneg`, `planet_varying_threshold_counterexample`, `jointPlanetRltLiftedExpr_nonneg` |
| Sec. 5, Sec. 5.1 & App. C (NNLS, Algorithm 1, $K=2$ consensus VPSDP) | `NonnegativeLS.lean` | `sampleMaxResidualSq_le_vpOptVal`, `isNnlsOptimal_iff_kkt`, `nnlsPgdStep`, `isFixedPt_nnlsPgdStep_iff_isNnlsOptimal`, `silverRatio`, `silverSchedule`, `nnls_silver_vs_constant_step_fin2`, `NnlsK2ConsensusVars`, `nnls_apxC_minimize_counterexample_fin2`, `vpOptVal_le_of_nnlsK2Consensus_le` |
| Sec. 5.2 (Network Utility Maximization, Algorithm 2, Fig. 6, Table 3) | `NetworkUtility.lean` | `IsRoutingMatrix`, `isPQPOptimal_numMatA_iff`, `isUnit_det_numSkewMat_add_one`, `isLpComplementarity_sumElim_iff_isQPKKT`, `drStepOp`, `isFixedPt_drStepOp_iff_isLpComplementarity`, `isNumFlowFeasible_numHeuristicAlpha`, `num_warm_cold_heuristic_comparison_fin2` |
| Sec. 5.3 (Lasso, ISTA & FISTA algorithms) | `Lasso.lean` | `isLassoOptimal_iff_isLassoSubgradOpt`, `isLassoOptimal_iff_isPQPOptimal_lassoEpigraph`, `istaStep`, `isFixedPt_istaStep_iff_isLassoOptimal`, `fistaBeta`, `fistaStep`, `exists_sdpLift_of_eq_fistaStep`, `isFixedPt_fistaStep_iff_isLassoOptimal`, `lassoLSWarmStart`, `lassoSolverOptGap`, `ista_vs_fista_comparison_fin2` |
| Sec. 5.4 (Optimal Control / MPC, Algorithm 5 OSQP-ADMM) | `OptimalControl.lean` | `vehMat_newton_euler_law`, `mpcStateRollout`, `posDef_mpcCondensedP`, `mpcControlObj_eq_qpObj_add_const`, `isMinOn_mpcControlObj_iff_isPQPOptimal`, `alg5_osqp_literal_counterexample`, `osqpStep`, `osqpStep_sdp_lift`, `exists_isFixedPt_osqpStep_iff_isPQPOptimal`, `isMpcInputFeasible_mpcShiftWarmStart`, `osqp_scalar_vs_diagonal_rho_fin2` |

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `PaperLib/Optimization/Conic/RankOneLift.lean` | 1,299 |
| `PaperLib/Optimization/FirstOrder/GradientResidualContraction.lean` | 993 |
| `PaperLib/Computability/Complexity/ZeroOneIP.lean` | 1,004 |
| `Papers/arxiv_2403_03331.lean` | 165 |
| `Papers/arxiv_2403_03331/Complexity.lean` | 1,446 |
| `Papers/arxiv_2403_03331/Lasso.lean` | 1,481 |
| `Papers/arxiv_2403_03331/NetworkUtility.lean` | 1,361 |
| `Papers/arxiv_2403_03331/NonnegativeLS.lean` | 1,293 |
| `Papers/arxiv_2403_03331/OptimalControl.lean` | 1,480 |
| `Papers/arxiv_2403_03331/Primitives.lean` | 1,122 |
| `Papers/arxiv_2403_03331/Relaxations.lean` | 1,381 |
| `Papers/arxiv_2403_03331/Tightening.lean` | 1,006 |
| `Papers/arxiv_2403_03331/UnconstrainedQP.lean` | 1,421 |
| **Total** | **15,452** |

## Formalization Notes

### 1. Quadratic Proximal Operator Formula and Constraint in Table 1 Row 1 (Section 4.3, lines 845–862; cf. Section 2.2, line 437)

1. **Source location**:
   - `perf_verify_qp.tex`, Table 1, Row 1, lines 845–862 (and Section 2.2, line 437).
2. **Counterexample explanation**:
   Section 2.2 (line 428) defines the proximal operator as
   $$
   \mathrm{prox}_{\lambda f}(v) = \arg\min_{x}\left(f(x) + \frac{1}{2\lambda}\|x - v\|_2^2\right)
   = \arg\min_{x}\left(\lambda f(x) + \frac{1}{2}\|x - v\|_2^2\right).
   $$
   Table 1 Row 1 sets $f(x) = x^\top A x + b^\top x$ (while Section 2.2 line 437 writes $f(x) = \tfrac{1}{2} x^\top A x + b^\top x$ for symmetric positive semidefinite $A \succeq 0$ and $\lambda > 0$) and asserts that $z = \mathrm{prox}_{\lambda f}(v) = (A + \lambda I)^{-1}(v - b)$ with linear optimality constraint $(A + \lambda I) z = v - b$.

   Differentiating $\lambda(x^\top A x + b^\top x) + \tfrac{1}{2}\|x - v\|_2^2$ gives $(I + 2\lambda A) z = v - \lambda b$, and differentiating $\lambda(\tfrac{1}{2}x^\top A x + b^\top x) + \tfrac{1}{2}\|x - v\|_2^2$ gives $(I + \lambda A) z = v - \lambda b$, equivalently $(A + \lambda^{-1} I) z = \lambda^{-1} v - b$. The paper's formula $(A + \lambda I) z = v - b$ omits the factor of $2$ (for $x^\top A x$) and places $\lambda$ on $I$ instead of $\lambda^{-1}$ (or omits $\lambda$ on $A$ and $b$). Explicitly, in dimension $d = 1$ (`Fin 1`) with $A = [1] \succeq 0$, $b = (1)$, $\lambda = 2 > 0$, and $v = (6)$, Table 1's formula gives $z = (1 + 2)^{-1}(6 - 1) = 5/3$, whereas the true proximal minimizers are $z = 4/5$ (for $f(x) = x^\top A x + b^\top x$, strictly beating $5/3$ at $x = 1$: $2(1 + 1) + \tfrac{1}{2}(1 - 6)^2 = 33/2 < 349/18$) and $z = 4/3$ (for $f(x) = \tfrac{1}{2} x^\top A x + b^\top x$, strictly beating $5/3$ at $x = 1$: $2(1/2 + 1) + \tfrac{1}{2}(1 - 6)^2 = 31/2 < 149/9$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2403_03331/Primitives.lean`):
   - `Papers.arxiv_2403_03331.table1_quadProx_counterexample` (proves $A \succeq 0$, $\lambda > 0$, $(A + \lambda I) z = v - b$, and simultaneous failure of `IsCoordProxMin` for both $\lambda(x^\top A x + b^\top x)$ and $\lambda(\tfrac{1}{2}x^\top A x + b^\top x)$).
4. **Sharp repaired theorems** (`Papers/arxiv_2403_03331/Primitives.lean`, `Papers/arxiv_2403_03331/Relaxations.lean`):
   - `Papers.arxiv_2403_03331.isCoordProxMin_quad_iff_mulVec_eq` (unscaled $\lambda = 1$ case)
   - `Papers.arxiv_2403_03331.isCoordProxMin_scaledQuad_iff_mulVec_eq` (`IsCoordProxMin (fun x ↦ λ * (x ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x)) v z ↔ (1 + (2 * λ) • A) *ᵥ z = v - λ • b`)
   - `Papers.arxiv_2403_03331.isCoordProxMin_scaledHalfQuad_iff_mulVec_eq` (`IsCoordProxMin (fun x ↦ λ * ((1/2) * (x ⬝ᵥ (A *ᵥ x)) + b ⬝ᵥ x)) v z ↔ (1 + λ • A) *ᵥ z = v - λ • b`)
   - `Papers.arxiv_2403_03331.isCoordProxMin_scaledHalfQuad_iff_inv_smul_mulVec_eq` (equivalent $(A + \lambda^{-1} I) z = \lambda^{-1} v - b$ form for $\lambda > 0$)
   - `Papers.arxiv_2403_03331.isQuadLinearLift_of_isCoordProxMin_scaledQuad` and `Papers.arxiv_2403_03331.isQuadLinearLift_of_isCoordProxMin_scaledHalfQuad` (soundness of the rank-one SDP lift for both repaired proximal systems, alongside `isQuadLinearLift_table1_literal` for the literal linear equation).

---

### 2. Incorrect Dual-Slack Update $v^{k+1}$ in Algorithm 5 OSQP-ADMM Without Over-Relaxation (Section 5.4, line 1579)

1. **Source location**:
   - `perf_verify_qp.tex`, Section 5.4, Algorithm 5, line 1579.
2. **Counterexample explanation**:
   Algorithm 5 writes OSQP without over-relaxation ($\alpha = 1$) in the two-variable form $z^k = (x^k, v^k)$ citing Banjac et al. (2019, Section 4.1):
   - Line 1577: $w^{k+1} = \Pi_{\mathcal{C}}(v^k)$ where $\mathcal{C} = [l(\theta), u(\theta)]$,
   - Line 1578: $(P + \sigma I + A^\top \rho A) x^{k+1} = \sigma x^k + A^\top \rho(2 w^{k+1} - v^k)$,
   - Line 1579: $v^{k+1} = \rho A x^{k+1} + (I + \rho I) v^k - (2\rho I + I) w^{k+1}$.

   In Banjac et al. (2019, Section 4.1), $v^k = \tilde{z}^k + \rho^{-1} y^k$ lies in the *primal constraint space* so that $w^{k+1} = \Pi_{\mathcal{C}}(v^k)$ is well-scaled and the dual-slack update at $\alpha = 1$ is $v^{k+1} = v^k + A x^{k+1} - w^{k+1}$. Line 1579 erroneously mixes $\rho$-scaled and unscaled terms: at any fixed point $(x, v)$ of lines 1577–1579, $0 = v - v = \rho A x + \rho v - (2\rho + I)\Pi_{\mathcal{C}}(v)$, which does **not** enforce primal feasibility $A x = \Pi_{\mathcal{C}}(v) \in [l, u]$. Explicitly, on `Fin 2` with $P = A = \rho = I$, $\sigma = 1 > 0$, $q = 0$, and $l = u = \mathbf{1} = (1, 1)^\top$, the unique feasible and optimal QP solution is $x^\star = \mathbf{1}$, yet the literal operator `osqpStepLiteral` has unique fixed point $(x, v) = (-\mathbf{1}, 4\mathbf{1})$ with $A x = -\mathbf{1} \notin [\mathbf{1}, \mathbf{1}]$ and fails to fix $(x^\star, v)$ for every $v \in \mathbb{R}^2$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2403_03331/OptimalControl.lean`):
   - `Papers.arxiv_2403_03331.alg5_osqp_literal_counterexample` (constructs the `Fin 2` instance satisfying `P.PosDef`, `0 < σ`, `∀ i, 0 < r i`, `l ≤ u`, and `IsPQPOptimal P q A l u x^\star`, and proves both that `osqpStepLiteral` has infeasible fixed point `(-1, 4)` and that `(x^\star, v)` is never a fixed point of `osqpStepLiteral`).
4. **Sharp repaired theorems** (`Papers/arxiv_2403_03331/OptimalControl.lean`):
   Using the exact Banjac–Goulart–Stellato–Boyd update $v^{k+1} = v^k + A x^{k+1} - w^{k+1}$ (`osqpStep`):
   - `Papers.arxiv_2403_03331.isOsqpStepRel_iff_eq_osqpStep` and `Papers.arxiv_2403_03331.osqpStep_sdp_lift` (primitive-step and SDP-relaxation decomposition)
   - `Papers.arxiv_2403_03331.isBoxQPKKT_of_isFixedPt_osqpStep` and `Papers.arxiv_2403_03331.isFixedPt_osqpStep_of_isBoxQPKKT` (exact KKT characterization for arbitrary positive diagonal $\rho = \mathrm{diag}(r)$)
   - `Papers.arxiv_2403_03331.exists_isFixedPt_osqpStep_iff_exists_isBoxQPKKT` and `Papers.arxiv_2403_03331.exists_isFixedPt_osqpStep_iff_isPQPOptimal` (exact fixed-point ↔ primal QP optimality equivalence).

---

### 3. Failure of Standalone RLT Converse Recovery on Degenerate Equality Boxes (Section 4.5, line 1085 vs Section 1.1, line 224)

1. **Source location**:
   - `perf_verify_qp.tex`, Section 4.5 (Tightening the relaxation), Eq. (18), line 1085 (compared against Section 1.1 line 224 and Section 5.1 line 1277).
2. **Counterexample explanation**:
   Line 1085 claims that the standalone RLT matrix inequalities (18):
   $$
   \overline{z}\overline{z}^\top - \overline{z} z^\top - z \overline{z}^\top + M \ge 0, \quad
   M - z\underline{z}^\top - \underline{z} z^\top + \underline{z}\underline{z}^\top \ge 0, \quad
   \overline{z} z^\top - \overline{z}\underline{z}^\top - M + z\underline{z}^\top \ge 0, \quad
   M \succeq 0
   $$
   imply the original box bounds $\underline{z} \le z \le \overline{z}$, citing Sherali and Tuncbilek (1995, Proposition 1). However, Sherali–Tuncbilek Proposition 1 requires strict interior width $\underline{z}_i < \overline{z}_i$, whereas Section 1.1 (line 224) and Section 5.1 (`z^0 = 0`) explicitly model singleton/equality constraints as degenerate boxes $\underline{z}_i = \overline{z}_i$. Whenever $\underline{z} = \overline{z} = 0$ and $M = 0 \succeq 0$, all three RLT matrices vanish identically for *every* $z \in \mathbb{R}^d$; in particular on `Fin 2`, $z = (1, 0)^\top \notin [0, 0]^2$ satisfies all four conditions of Eq. (18).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2403_03331/Tightening.lean`):
   - `Papers.arxiv_2403_03331.rlt_degenerate_box_counterexample` (exhibits `l = u = 0`, `z = ![1, 0]`, `M = 0` on `Fin 2` satisfying `l ≤ u` and `IsRltRelaxedBox l u z M` while `z ∉ Set.boxSet l u`).
4. **Sharp repaired theorems** (`Papers/arxiv_2403_03331/Tightening.lean`, `PaperLib/Optimization/Conic/RankOneLift.lean`):
   - **Strict-width converse**: `Papers.arxiv_2403_03331.mem_boxSet_of_isRltRelaxedBox_of_lt` and `Papers.arxiv_2403_03331.mem_boxSet_iff_exists_isRltRelaxedBox_of_lt` (adding `∀ i, l i < u i` recovers `z ∈ Set.boxSet l u` from `IsRltRelaxedBox l u z M` alone).
   - **Rank-one Schur-lift converse on arbitrary boxes `l ≤ u`**: `Papers.arxiv_2403_03331.mem_boxSet_of_isRltRelaxedBox_of_posSemidef_rankOneLift` and `Papers.arxiv_2403_03331.mem_boxSet_iff_exists_isRltRelaxedBox_and_posSemidef_rankOneLift` (coupling `IsRltRelaxedBox l u z M` with `(Matrix.rankOneLift M z).PosSemidef`, which is always present in VPSDP, recovers `z ∈ Set.boxSet l u` unconditionally for all `l ≤ u`, including equality boxes `l_i = u_i`).

---

### 4. Invalidity of the Single-Variable PLANET Triangle Cut for Varying Parametric Thresholds $l(\theta)$ (Section 4.5, lines 1153–1189)

1. **Source location**:
   - `perf_verify_qp.tex`, Section 4.5 (Tightening the relaxation), Eqs. (23)–(26), lines 1153–1189.
2. **Counterexample explanation**:
   Lines 1153–1162 consider a parametric element-wise maximum step $y = \max\{x, l(\theta)\}$ where $x \in [\underline{x}, \overline{x}]$, $l(\theta) \in [\underline{l}, \overline{l}]$, and precomputed $y$-bounds from Eq. (22) are $\underline{y} = \max\{\underline{x}, \underline{l}\}$ and $\overline{y} = \max\{\overline{x}, \overline{l}\}$. The text claims Ehlers' (2017) PLANET triangle inequality (Eq. (23))
   $$
   y_i \le \frac{\overline{y}_i - \underline{y}_i}{\overline{x}_i - \underline{x}_i}(x_i - \underline{x}_i) + \underline{y}_i
   $$
   holds on this box. Ehlers' secant cut is valid for the univariate convex function $x_i \mapsto \max\{x_i, c_i\}$ with a *fixed* threshold $c_i$ ($\underline{l}_i = \overline{l}_i$), where at $x_i = \underline{x}_i$ one has $y_i = \max\{\underline{x}_i, c_i\} = \underline{y}_i$. When $\underline{l}_i < \overline{l}_i$, setting $x_i = \underline{x}_i$ collapses the right-hand side to $\underline{y}_i = \max\{\underline{x}_i, \underline{l}_i\}$, whereas choosing $l_i(\theta) = \overline{l}_i$ gives $y_i = \max\{\underline{x}_i, \overline{l}_i\} > \underline{y}_i$ whenever $\overline{l}_i > \max\{\underline{x}_i, \underline{l}_i\}$. Explicitly, on `Fin 2` with $x \in [0, 1]^2$ and $l \in [0, 2]^2$, we have $\underline{y} = (0, 0)$ and $\overline{y} = (2, 2)$; at $x = (0, 0)$ and $l = (2, 0)$, coordinate $0$ satisfies $y_0 = \max\{0, 2\} = 2 > 0 = E_{00}(0 - 0) + 0$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2403_03331/Tightening.lean`):
   - `Papers.arxiv_2403_03331.planet_varying_threshold_counterexample` (proves all box and strict-denominator hypotheses `l_x < u_x`, `l_l ≤ u_l`, `x ∈ boxSet l_x u_x`, `l ∈ boxSet l_l u_l` on `Fin 2`, while refuting `vecMax x l ≤ planetDiagMat l_x u_x l_y u_y *ᵥ x + planetVecOffset l_x u_x l_y u_y`).
4. **Sharp repaired theorems** (`Papers/arxiv_2403_03331/Tightening.lean`):
   - **Exact constant-threshold case ($\underline{l} = \overline{l}$, e.g. ReLU $y = (x)_+$)**: `Papers.arxiv_2403_03331.planet_vec_le`, `Papers.arxiv_2403_03331.planet_vec_le_const`, and `Papers.arxiv_2403_03331.planetRltLiftedExpr_nonneg`.
   - **Conservative univariate repair**: `Papers.arxiv_2403_03331.planet_vec_le_conservative_varying` and `Papers.arxiv_2403_03331.planetRltLiftedExpr_nonneg_conservative_varying` (replacing $\underline{y}$ by $\max\{\underline{x}, \overline{l}\}$ restores validity on $x$-only coordinates).
   - **Joint difference-variable PLANET cut & $(3, 2)$-block RLT lift**: writing $\max\{x_i, l_i\} = l_i + \max\{x_i - l_i, 0\}$ over $d_i = x_i - l_i \in [\underline{x}_i - \overline{l}_i, \overline{x}_i - \underline{l}_i]$ yields a genuinely coupled $(x, l)$ linear cut and PSD RLT lift that strictly tightens the upper bound $\overline{y}$ when $\underline{l} < \overline{l}$:
     - `Papers.arxiv_2403_03331.jointPlanet_le`
     - `Papers.arxiv_2403_03331.jointPlanet_rlt_exact_eq_lifted`
     - `Papers.arxiv_2403_03331.jointPlanetRltLiftedExpr_nonneg`
     - `Papers.arxiv_2403_03331.jointPlanet_strict_tightening_witness_fin_two`.

---

### 5. Objective Sense (`minimize` vs `maximize`) in Appendix C `K = 2` NNLS Verification Problem and Consensus VPSDP (Appendix C, lines 2483 & 2540)

1. **Source location**:
   - `perf_verify_qp.tex`, Appendix C, $K = 2$ NNLS verification problem (line 2483) and full consensus VPSDP (line 2540).
2. **Counterexample explanation**:
   The general verification problem (VP) (Section 2, line 339) **maximizes** the squared fixed-point residual $\|z^K - z^{K-1}\|_2^2$ (and its SDP relaxation in Section 4.2 maximizes $\mathrm{tr}(\mathrm{diffSqMat} \cdot M)$) to certify a worst-case upper bound over the parameter set $\Theta$. In Appendix C, both the unrelaxed $K = 2$ NNLS verification problem (line 2483) and its lifted consensus-variable SDP (line 2540) erroneously write `minimize` instead of `maximize`. Minimizing $\|z^2 - z^1\|_2^2$ or $\mathrm{tr}(\mathrm{diffSqMat} \cdot M)$ produces a *lower* bound rather than an upper-bound certificate: on `Fin 2` with $A = I$, $t = 1/2$, $c = 0$, and $r = 1$ (so $b = 0$ lies in $\|b - c\|_2 \le 1$), minimizing achieves value $0$ at $V_0 = \mathrm{nnlsK2ConsensusLift}\;A\;t\;0$, whereas at $b_1 = (1, 0)^\top$ ($\|b_1 - c\|_2 = 1 \le 1$) the exact $K = 2$ residual from $z^0 = 0$ is $\|z^2 - z^1\|_2^2 = \|(3/4, 0) - (1/2, 0)\|_2^2 = 1/16 > 0$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2403_03331/NonnegativeLS.lean`):
   - `Papers.arxiv_2403_03331.nnls_apxC_minimize_counterexample_fin2` (proves `IsNnlsK2ConsensusFeasible A t c r V₀` and `nnlsK2ConsensusObj V₀ = 0` alongside `‖b₁ - c‖₂ ≤ r`, `vpResidualSq (nnlsPgdStep A t) 2 (0, b₁) = 1 / 16`, and `¬ IsVerifiedWithin (nnlsPgdStep A t) {0} {b | ‖b - c‖₂ ≤ r} 2 0`).
4. **Sharp repaired theorems** (`Papers/arxiv_2403_03331/NonnegativeLS.lean`):
   Maximizing `nnlsK2ConsensusObj` over `IsNnlsK2ConsensusFeasible` validly upper-bounds every exact $K = 2$ trajectory residual and `vpOptVal`:
   - `Papers.arxiv_2403_03331.isNnlsK2ConsensusFeasible_lift` and `Papers.arxiv_2403_03331.nnlsK2ConsensusObj_lift`
   - `Papers.arxiv_2403_03331.isVerifiedWithin_of_nnlsK2Consensus_le`
   - `Papers.arxiv_2403_03331.vpOptVal_le_of_nnlsK2Consensus_le`.

---

### 6. Matrix/Vector Dimension Mismatches and Condensed Optimal Control Linear Term

1. **Table 1 Row 4 `M_4` Dimension Conflict ($2d \times 2d$ vs $3d \times 3d$) in $\ell_1$ Soft-Thresholding Lift** (`perf_verify_qp.tex`, Table 1, lines 915–920 vs lines 936–941):
   - **Explanation**: Row 4 introduces $y = (v - \lambda\mathbf{1})_+$, $w = (-v - \lambda\mathbf{1})_+$, and $z = y - w \in \mathbb{R}^d$. Lines 915–920 write $M_3 = [I \; -I]\, M_4 \,[I; -I]$, requiring $M_4 \in \mathbb{S}^{2d \times 2d}$ (lifting $[y; w]$), whereas lines 936–941 write the PSD block with 3-block column $[z; y; w]$, requiring $M_4 \in \mathbb{S}^{3d \times 3d}$. For any nonempty index type $d$, $2|d| \neq 3|d|$.
   - **Lean witness & repairs** (`Papers/arxiv_2403_03331/Relaxations.lean`): `Papers.arxiv_2403_03331.table1_l1Prox_M4_dim_mismatch`, repaired by both consistent formulations `Papers.arxiv_2403_03331.IsL1ProxRelaxed2d` ($M_4 \in \mathbb{S}^{2d \times 2d}$ on $[y; w]$) and `Papers.arxiv_2403_03331.IsL1ProxRelaxed3d` ($M_4 \in \mathbb{S}^{3d \times 3d}$ on $[z; y; w]$ with $M_3 = [0 \; I \; -I]\,M_4\,[0; I; -I]$), connected via `isL1ProxRelaxed2d_of_isL1ProxRelaxed3d`, `exists_isL1ProxRelaxed2d_of_eq_softThresholdMax`, and `exists_isL1ProxRelaxed3d_of_eq_softThresholdMax`.

2. **Proposition 4.6 $\ell_2$-Ball Matrix Carrier Dimension Typo ($\mathbb{S}^{2d \times 2d}$ vs $\mathbb{S}^{d \times d}$)** (`perf_verify_qp.tex`, Proposition 4.6, line 1040):
   - **Explanation**: Line 1040 writes $F, G \subseteq \mathbb{R}^d \times \mathbb{S}^{2d \times 2d}$ while defining $M = z z^\top$, $\mathrm{tr}(M) - 2 c^\top z + c^\top c \le r^2$, and $\bigl[\begin{smallmatrix} M & z \\ z^\top & 1 \end{smallmatrix}\bigr] \succeq 0$ for $z \in \mathbb{R}^d$, which require $M \in \mathbb{S}^{d \times d}$ ($|d| \neq 2|d|$ for nonempty $d$).
   - **Lean witness & repairs** (`Papers/arxiv_2403_03331/Relaxations.lean`): `Papers.arxiv_2403_03331.prop7_l2Ball_M_dim_mismatch`, repaired with $M : \mathrm{Matrix}\; d\; d\; \mathbb{R}$ in `Papers.arxiv_2403_03331.l2BallExactSet`, `Papers.arxiv_2403_03331.l2BallRelaxSet`, `Papers.arxiv_2403_03331.l2BallExactSet_subset_l2BallRelaxSet`, and `Papers.arxiv_2403_03331.norm_sub_le_of_mem_l2BallRelaxSet`.

3. **Section 5.2 Network Utility Maximization Matrix Transpose and Capacity-Ball Dimension Typos** (`perf_verify_qp.tex`, Section 5.2, parametric LP formulation line 1358 and setup line 1414):
   - **Explanation**: Line 1358 writes $A^\top = [R^\top \; -I \; I] \in \mathbb{R}^{m \times n}$ with $m = p + 2n$, whereas $[R^\top \; -I \; I]$ has dimension $n \times m$ and $A$ has dimension $m \times n$. Line 1414 writes $\Theta = \{\theta \in \mathbb{R}^n \mid \|\theta - 10\mathbf{1}\|_2 \le 0.4\}$ after specifying $p = 10$ edges and $n = 5$ flows, whereas edge capacities $\theta$ belong to $\mathbb{R}^p$.
   - **Lean witness & repairs** (`Papers/arxiv_2403_03331/NetworkUtility.lean`): `Papers.arxiv_2403_03331.section52_dimension_mismatch_witness`, repaired by exact index-typed carriers `Papers.arxiv_2403_03331.numMatA`, `Papers.arxiv_2403_03331.numVecB`, and `Papers.arxiv_2403_03331.numCapacityBall` on `p → ℝ`.

4. **Section 5.4 Condensed Optimal Control Linear Cost Term $q(\bar{s}, y^{\mathrm{ref}})^\top x$** (`perf_verify_qp.tex`, Section 5.4, condensed optimal control QP line 1561 and Algorithm 5 line 1578):
   - **Explanation**: Substituting the affine rollout $s_{t+1} = A_{\mathrm{dyn}} s_t + B_{\mathrm{dyn}} u_t$ with initial state $s_1 = \bar{s}$ into the optimal control problem of Section 5.4 produces $\tfrac{1}{2} x^\top P x + q(\bar{s}, y^{\mathrm{ref}})^\top x + \mathrm{const}$, where $q(\bar{s}, y^{\mathrm{ref}})$ vanishes at $(\bar{s}, y^{\mathrm{ref}}) = (0, 0)$ (the zero-reference experiment of Section 5.4 when $\bar{s} = 0$) but is nonzero whenever $\bar{s}$ has nonzero observable tracking error (`controlQP_nonzero_init_linear_term_witness`). Accordingly, the OSQP linear system RHS in general includes $-q$ alongside $\sigma x^k + A^\top \rho(2 w^{k+1} - v^k)$.
   - **Lean witness & repairs** (`Papers/arxiv_2403_03331/OptimalControl.lean`): `Papers.arxiv_2403_03331.controlQP_nonzero_init_linear_term_witness`, `Papers.arxiv_2403_03331.mpcCondensedQ`, `Papers.arxiv_2403_03331.mpcCondensedQ_zero_zero`, `Papers.arxiv_2403_03331.mpcControlObj_eq_qpObj_add_const`, `Papers.arxiv_2403_03331.isMinOn_mpcControlObj_iff_isPQPOptimal`, and `Papers.arxiv_2403_03331.osqpStep` (parameterized for arbitrary $q$, specializing cleanly to $q = 0$).
