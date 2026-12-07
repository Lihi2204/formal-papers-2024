# A New Adaptive Balanced Augmented Lagrangian Method with Application to ISAC Beamforming Design

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2410.15358v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three statement and formula discrepancies identified during the Lean 4
formalization of `arXiv:2410.15358v1` (*A New Adaptive Balanced Augmented Lagrangian Method with
Application to ISAC Beamforming Design* by Jiageng Wu, Bo Jiang, Xinxin Li, Ya-Feng Liu, and
Jianhua Yuan), together with their counterexamples on the paper's domain and the corresponding
amended theorems proved under standard Lean axioms in
[`Papers/arxiv_2410_15358/CustomizedSubproblems.lean`](Papers/arxiv_2410_15358/CustomizedSubproblems.lean) and
[`Papers/arxiv_2410_15358/CustomizedABAL.lean`](Papers/arxiv_2410_15358/CustomizedABAL.lean).

---

### 1. Lemma 1 (Section III-C, Eq. (12)): Blockwise vs. Joint Simplex Projection onto $\mathcal{W}$

#### Source Location
- File: `CR_main_arxiv.tex`, Section III-A, Section III-B (Eq. (11)), and Section III-C (Lemma 1,
  Eq. (12); lines 335, 356, and 373–379) in `arXiv:2410.15358v1`.

#### Discrepancy Description
In Section III-A (line 335), the constraint set $\mathcal{W}$ for the stacked beamforming variable
$\mathbf{W} = [\mathbf{W}_1, \mathbf{W}_2, \ldots, \mathbf{W}_{K+1}]^\dagger$ is defined with a
single coupled trace constraint across all $K + 1$ positive semidefinite blocks:
$$\mathcal{W} = \left\{\mathbf{W} \in \mathbb{C}^{(K+1)N \times N} \;\middle|\; \sum_{k=1}^{K+1} \mathrm{tr}(\mathbf{W}_k) = P_T, \;\mathbf{W}_k \in \mathbb{H}_+^{N \times N}, \;k = 1, 2, \ldots, K+1\right\}.$$
In Section III-B (Eq. (11), line 356), the $\mathbf{W}$-update is the Euclidean
projection $\mathbf{W}^{t+1} = \mathrm{proj}_{\mathcal{W}}(\widetilde{\mathbf{W}}^t)$. In
Section III-C, Lemma 1 (Eq. (12), lines 373–379) writes this update blockwise for each
$k = 1, 2, \ldots, K + 1$ as
$$\mathbf{W}_k^{t+1} = \mathbf{U}_k \mathrm{Diag}\left(P_T \cdot \mathrm{proj}_{\Delta}\left(\frac{\mathrm{diag}(\boldsymbol{\Sigma}_k)}{P_T}\right)\right)\mathbf{U}_k^\dagger,$$
where $\Delta$ is stated to be the standard simplex in $\mathbb{R}^N$.

Because every vector in the standard simplex $\Delta \subset \mathbb{R}^N$ has coordinates summing
to $1$, applying $P_T \cdot \mathrm{proj}_{\Delta}(\cdot)$ independently to each block
$k \in \{1, \ldots, K + 1\}$ produces $\mathrm{tr}(\mathbf{W}_k^{t+1}) = P_T$ for each block $k$,
and therefore
$$\sum_{k=1}^{K+1} \mathrm{tr}(\mathbf{W}_k^{t+1}) = (K + 1) P_T.$$
For any positive number of users $K \ge 1$ and positive power budget $P_T > 0$, $(K + 1) P_T \neq P_T$,
so the resulting tuple $\mathbf{W}^{t+1}$ does not lie in $\mathcal{W}$. The Euclidean projection
onto $\mathcal{W}$ instead projects the concatenated vector of all $(K + 1)N$ eigenvalues
$(\mathrm{diag}(\boldsymbol{\Sigma}_1), \ldots, \mathrm{diag}(\boldsymbol{\Sigma}_{K+1})) / P_T$
jointly onto the standard simplex $\Delta_{(K+1)N} \subset \mathbb{R}^{(K+1)N}$.

#### Lean Counterexample and Amended Theorem
- **Counterexample to literal blockwise formula** (`CustomizedSubproblems.lean`):
  - `Papers.arxiv_2410_15358.totalPower_lemma1BlockwiseW`
  - `Papers.arxiv_2410_15358.lemma1_blockwise_not_mem_beamformingSetW`
  - `Papers.arxiv_2410_15358.lemma1_blockwise_counterexample_witness` (concrete $N = 2, K = 2, P_T = 2$ witness matching `beamformingWitnessW`)
- **Repaired joint simplex projection theorem** (`CustomizedSubproblems.lean` & `CustomizedABAL.lean`):
  - `Papers.arxiv_2410_15358.lemma1RepairedW_mem_beamformingSetW`
  - `Papers.arxiv_2410_15358.lemma1_repaired_jointSimplex_isMinOn_beamformingSetW`
  - `Papers.arxiv_2410_15358.lemma1_repaired_jointSimplex_unique`
  - `Papers.arxiv_2410_15358.projBeamformingSetW_isMinOn`
  - `Papers.arxiv_2410_15358.projBeamformingSetW_unique`
  - `Papers.arxiv_2410_15358.isProxPoint_beamformingVecObjW_iff_eq_projBeamformingSetW`

---

### 2. Appendix C (Eqs. (19)–(20)): Minimum vs. Maximum Channel Norm in the Stopping Tolerance Eq. (20)

#### Source Location
- File: `CR_main_arxiv.tex`, Appendix C (Eqs. (19) and (20); lines 645–663) in `arXiv:2410.15358v1`.

#### Discrepancy Description
In Appendix C, an approximate solution $(\mathbf{W}, \mathbf{Z})$ with $\mathbf{W} \in \mathcal{W}$
to the perturbed problem (with $\sigma_C^2$ replaced by $(1 + \epsilon)\sigma_C^2$) is required to
satisfy Eq. (19):
$$\max\left\{\big\|\mathcal{A}(\mathbf{W}, \mathbf{Z}) - (1 + \epsilon)\sigma_C^2 \mathbf{1}_K\big\|_{\mathsf{F}}, \;\big\|\mathcal{B}(\mathbf{W}, \mathbf{Z})\big\|_{\mathsf{F}}\right\} \le \mathrm{tol},$$
where Eq. (20) (line 653) defines
$$\mathrm{tol}:= \frac{\epsilon \sigma_C^2}{1 + \min_k \|\mathbf{h}_k\|^2}.$$
The derivation in lines 656–663 bounds the $k$-th SINR slack from below by
$$\rho_k \langle \mathbf{Q}_k, \mathbf{W}_k \rangle - \sum_{i=1}^{K+1} \langle \mathbf{Q}_k, \mathbf{W}_i \rangle - \sigma_C^2 \ge \epsilon \sigma_C^2 - (1 + \|\mathbf{h}_k\|^2)\mathrm{tol},$$
and concludes in line 662 that $\epsilon \sigma_C^2 - (1 + \|\mathbf{h}_k\|^2)\mathrm{tol} \ge 0$
for all $k \in \{1, \ldots, K\}$ by the definition of $\mathrm{tol}$ in Eq. (20).

When the channel norms $\|\mathbf{h}_k\|$ are not all equal, any user $k$ with
$\|\mathbf{h}_k\|^2 > \min_j \|\mathbf{h}_j\|^2$ satisfies
$$1 + \|\mathbf{h}_k\|^2 > 1 + \min_j \|\mathbf{h}_j\|^2,$$
so $(1 + \|\mathbf{h}_k\|^2)\mathrm{tol} > \epsilon \sigma_C^2$ and the lower bound
$\epsilon \sigma_C^2 - (1 + \|\mathbf{h}_k\|^2)\mathrm{tol}$ is strictly negative, allowing points
$(\mathbf{W}, \mathbf{Z})$ satisfying Eq. (19) to violate the $k$-th SINR
constraint of Problem (8). Replacing $\min_k \|\mathbf{h}_k\|^2$ in Eq. (20) by
$\max_k \|\mathbf{h}_k\|^2$, i.e.,
$$\mathrm{tol}_{\max} := \frac{\epsilon \sigma_C^2}{1 + \max_k \|\mathbf{h}_k\|^2},$$
ensures $(1 + \|\mathbf{h}_k\|^2)\mathrm{tol}_{\max} \le \epsilon \sigma_C^2$ for every
$k \in \{1, \ldots, K\}$, so that the derivation in lines 656–663 holds and any approximate solution
satisfying Eq. (19) with $\mathrm{tol} \le \mathrm{tol}_{\max}$ (or with
Eq. (20) when all channel norms $\|\mathbf{h}_k\|$ are equal) is feasible for Problem (8).

#### Lean Counterexample and Amended Theorem
- **Counterexample to Eq. (20) with unequal channel norms ($N = 2, K = 2$)** (`CustomizedSubproblems.lean`):
  - `Papers.arxiv_2410_15358.appendixC_minTol_counterexample` (using `appendixCWitnessChannel`,
    `appendixCWitnessW`, `appendixCWitnessZ`)
- **Repaired feasibility theorem with $\max_k \|\mathbf{h}_k\|^2$ (and coincidence under equal channel norms)** (`CustomizedSubproblems.lean`):
  - `Papers.arxiv_2410_15358.paperTolMin_eq_repairedTolMax_of_const_norm`
  - `Papers.arxiv_2410_15358.appendixC_sinrLHS_sub_σC2_ge`
  - `Papers.arxiv_2410_15358.appendixC_repaired_isBeamformingFeasible`

---

### 3. Section III-B (Eq. (11)): Customized ABAL Update Discrepancies Relative to Appendix B (Eq. (18))

#### Source Location
- File: `CR_main_arxiv.tex`, Section III-B (Eq. (11); lines 357, 363, 364), compared against
  Appendix B (Eq. (15) and Eq. (18); lines 367, 481–492, 543–555, and 611–638) in
  `arXiv:2410.15358v1`.

#### Discrepancy Description
1. **Numerator scalar in $\boldsymbol{\mu}^{t+1}$ (line 363)**: From the block Schur-complement
   inverse in Eq. (18) (line 488), solving
   $(\mathbf{A}\mathbf{A}^\dagger + \mathbf{B}\mathbf{B}^\dagger + \theta^2\mathbf{I})(\boldsymbol{\lambda}^{t+1} - \boldsymbol{\lambda}^t) = \tau_t^{-1} [\mathbf{r}^{t+1}; \mathrm{vec}(\mathbf{R}^{t+1})]$
   yields
   $$\boldsymbol{\mu}^{t+1} = \boldsymbol{\mu}^t + \frac{\mathbf{L}^{-1}\big((K + 2 + \theta^2)\mathbf{r}^{t+1} - \mathrm{diag}(\mathbf{H}^\dagger \mathbf{R}^{t+1} \mathbf{H}) \odot (\boldsymbol{\rho} + \mathbf{1})\big)}{\tau_t (K + 2 + \theta^2)}.$$
   Line 363 of Eq. (11) prints $\tau_t \mathbf{r}^{t+1}$ in place of
   $(K + 2 + \theta^2)\mathbf{r}^{t+1}$, which disagrees with Eq. (4) and
   Eq. (18) whenever $\tau_t \neq K + 2 + \theta^2$ and $\mathbf{r}^{t+1} \neq \mathbf{0}$.
2. **Adjoint placement on $\mathbf{H}$ (lines 357 and 364)**: With
   $\mathbf{H} = [\mathbf{h}_1, \ldots, \mathbf{h}_K] \in \mathbb{C}^{N \times K}$ (line 367) and
   $\mathbf{Q}_k = \mathbf{h}_k \mathbf{h}_k^\dagger \in \mathbb{C}^{N \times N}$, the weighted sum
   $\sum_{k=1}^K \mu_k \mathbf{Q}_k = -\mathrm{mat}(\mathbf{B}_1^\dagger \boldsymbol{\mu})$ equals
   $\mathbf{H}\mathrm{Diag}(\boldsymbol{\mu})\mathbf{H}^\dagger \in \mathbb{C}^{N \times N}$.
   Lines 357 and 364 print $\mathbf{H}^\dagger \mathrm{Diag}(\cdot) \mathbf{H}$, which has size
   $K \times K$ in general and even when $N = K$ disagrees with
   $\mathbf{H}\mathrm{Diag}(\cdot)\mathbf{H}^\dagger$ whenever $\mathbf{H}$ is non-Hermitian.

#### Lean Counterexamples and Amended Theorems
- **Counterexamples** (`CustomizedABAL.lean`):
  - `Papers.arxiv_2410_15358.eq11_mu_update_literal_counterexample` ($N = K = 2$, $\theta = 1$,
    $\tau_t = 1 \neq 5 = K + 2 + \theta^2$, $\mathbf{r}^{t+1} = \mathbf{1}$,
    $\mathbf{R}^{t+1} = \mathbf{0}$)
  - `Papers.arxiv_2410_15358.eq11_H_adjoint_literal_counterexample` ($N = K = 2$,
    $\mathbf{H} = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$, $\boldsymbol{\mu} = (0, 1)$)
- **Repaired equivalence theorems** (`CustomizedABAL.lean`):
  - `Papers.arxiv_2410_15358.dualSys_iff_schur`
  - `Papers.arxiv_2410_15358.isCustomizedABALStep_iff_isABALStep`
  - `Papers.arxiv_2410_15358.isCustomizedABALStep_closedForm_iff_isABALStep`

## Source & Attribution

- **Title**: *A New Adaptive Balanced Augmented Lagrangian Method with Application to ISAC Beamforming Design*
- **Author(s)**: Jiageng Wu, Bo Jiang, Xinxin Li, Ya-Feng Liu, Jianhua Yuan
- **Copyright**: Copyright © 2024 Jiageng Wu, Bo Jiang, Xinxin Li, Ya-Feng Liu, Jianhua Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15358 (`arXiv:2410.15358v1`); arXiv eess.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, problem formulations, algorithms, lemmas,
theorems, and appendix derivations in `arXiv:2410.15358v1` under standard Lean axioms (Section IV
reports empirical Monte-Carlo timing tables comparing numerical solvers):

1. **Section I & Section II-A (`BalancedALM.lean`)**:
   - Complex linear-equality constrained convex programming Problem (1) on
     $\mathbb{C}^n$ (`EuclideanSpace ℂ (Fin n)`), subdifferential and indicator functions on
     canonical `Optimization.erealSubdifferential` / `Optimization.erealIndicator`, proximal
     mapping $\mathrm{prox}_{\tau f}$ bridged to `TauCeti.moreauYosidaResolvent` and
     `TauCeti.proximalMap` (existence, uniqueness, and variational `argmin` equivalence for proper
     closed convex $f$), KKT optimality conditions, and classical augmented Lagrangian method (2).
   - Balanced Augmented Lagrangian (BAL) method (3), Hermitian positive
     definiteness and invertibility of $\mathbf{D}\mathbf{D}^\dagger + \theta^2 \mathbf{I}$ for
     $\theta \neq 0$, equivalence of the dual update with the linear equation (4),
     and coincidence of BAL fixed points with KKT pairs.
   - Lifted Problem (5) and splitting formulation (6),
     explicit orthogonal projection onto the lifted affine subspace
     $\{(\mathbf{u}, \mathbf{v}) \mid \mathbf{D}\mathbf{u} + \theta\mathbf{v} = \mathbf{b}\}$, and
     equivalence of the zero-sum monotone inclusion
     $\mathbf{0} \in (\partial h + \partial g)(\mathbf{u}^*, \mathbf{0})$ (Eq. (7))
     with KKT optimality of Problem (1).
2. **Section II-B (`AdaptiveBAL.lean`)**:
   - Proposed Adaptive Balanced Augmented Lagrangian (ABAL) method (Algorithm 1)
     with interval-projected adaptive ratio
     $\eta_t \in [\underline{\eta}, \overline{\eta}]$, relaxation multiplier
     $\kappa_t = 1 - \omega_t + \omega_t \eta_t$, and stepsize update
     $\tau_t = \kappa_t \tau_{t-1}$.
   - Exact coordinate equivalence between Algorithm 1 and non-stationary Douglas–Rachford splitting
     on the lifted Problem (6), plus existence and uniqueness of ABAL
     trajectories from arbitrary initial data for proper closed convex $f$.
   - One-step multiplicative quasi-Fejér Lyapunov identity and inequality, convergence of adaptive
     stepsizes $\tau_t \to \tau_\infty > 0$ under $\sum_{t=0}^\infty \omega_t < \infty$, asymptotic
     regularity, **Theorem 1** establishing convergence of the primal and
     dual sequences generated by Algorithm 1 to a KKT optimal pair of Problem (1), and a
     non-degenerate non-stationary converging trajectory witness (`abal_convergence_witness`).
3. **Section III-A, Section III-B (Eq. (10)), & Appendix A (`BeamformingFormulation.lean`)**:
   - Integrated sensing and communications (ISAC) Cramér–Rao bound beamforming design Problem (8)
     over $K + 1$ Hermitian positive semidefinite matrices
     $\mathbf{W}_1, \ldots, \mathbf{W}_{K+1} \in \mathbb{H}_+^{N \times N}$ with explicit problem
     parameters $(\mathbf{h}, \boldsymbol{\Gamma}, \sigma_C^2, P_T)$.
   - Existence of optimal solutions from feasibility (`exists_isBeamformingOptimal_of_exists_feasible`)
     and complete two-step proof of **Theorem 2** (Appendix A): Step 1 proving by radial scaling
     that every optimal solution of Problem (8) satisfies
     $\sum_{k=1}^{K+1} \mathrm{tr}(\mathbf{W}_k^*) = P_T$, and Step 2
     constructing a reallocated optimal solution $\widehat{\mathbf{W}}^*$ that preserves total
     covariance $\sum_{k=1}^{K+1} \mathbf{W}_k^*$ and satisfies all SINR and power budget constraints
     with equality (`thm_conv`).
   - Equivalence between Problem (8), the equality-constrained Problem (9),
     and the auxiliary-variable splitting Problem (10) with linear operators
     $\mathcal{A}$ and $\mathcal{B}$, plus an explicit optimal witness
     (`beamformingWitness_isBeamformingOptimal`).
4. **Section III-C & Appendix C (`CustomizedSubproblems.lean`)**:
   - **Lemma 1** (Eq. (12)): spectral reduction and constructive joint-simplex projection
     onto $\mathcal{W}$ via canonical `BoxProjection.boxSimplexProj` for arbitrary Hermitian inputs
     (`projBeamformingSetW_isMinOn`, `projBeamformingSetW_unique`), plus counterexample to the
     literal block-independent simplex formula for $K \ge 1, P_T > 0$.
   - **Lemma 2**: existence and uniqueness of the positive root $z_i^* > 0$ of
     $x^3 - \Sigma_{ii} x^2 - \tau_{t-1} = 0$, and global non-commuting matrix proximal optimality
     and uniqueness over all positive definite matrices $\mathbf{Z} \succ \mathbf{0}$ for arbitrary
     Hermitian $\widetilde{\mathbf{Z}}$ (`lemma2_global_prox_traceInv`,
     `proxTraceInv_isMinOn_posDef`, `proxTraceInv_unique`, `lemma2_noncommuting_witness`).
   - **Appendix C** (Eqs. (19)–(20)): counterexample to the literal minimum-channel-norm
     tolerance Eq. (20) when channel norms differ (`appendixC_minTol_counterexample`), and
     proof of the repaired feasibility guarantee using $\max_k \|\mathbf{h}_k\|^2$
     (`appendixC_repaired_isBeamformingFeasible`).
5. **Section III-B (Eq. (11)) & Appendix B (`CustomizedABALMatrix.lean`,
   `CustomizedABAL.lean`)**:
   - Column-major vectorization isometries and explicit block operators
     $\mathbf{A}, \mathbf{B}, \mathbf{D} = [\mathbf{A}, \mathbf{B}]$ and right-hand side
     $\mathbf{b}$ (Eqs. (14)–(15)).
   - Block normal matrix decomposition of
     $\mathbf{A}\mathbf{A}^\dagger + \mathbf{B}\mathbf{B}^\dagger + \theta^2 \mathbf{I}_{K + N^2}$,
     identification of the $K \times K$ Schur complement $\mathbf{L}$ with canonical
     `Matrix.schurComplement`, strict positive definiteness and block inverse Eq. (18),
     and exact equivalence with the coupled dual linear system (`dualSys_iff_schur`).
   - Equivalence of vectorized Problem (10) with Problem (1)
     (`isLinearEqOptimal_beamformingVecObj_iff_isProb2Optimal`), closed-form proximal bridges to
     Lemma 1 (`isProxPoint_beamformingVecObjW_iff_eq_projBeamformingSetW`) and Lemma 2
     (`isProxPoint_beamformingVecObjZ_iff_eq_proxTraceInv`), end-to-end equivalence of the 10-line
     customized ABAL step with `IsABALStep` (`isCustomizedABALStep_iff_isABALStep`,
     `isCustomizedABALStep_closedForm_iff_isABALStep`), and counterexamples to the two literal
     formula discrepancies in Eq. (11) (`eq11_mu_update_literal_counterexample`,
     `eq11_H_adjoint_literal_counterexample`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I: Problem (1), $\mathrm{prox}_{\tau f}$, Eq. (2) | [`Papers/arxiv_2410_15358/BalancedALM.lean`](Papers/arxiv_2410_15358/BalancedALM.lean) | `linearEqFeasibleSet`, `IsLinearEqOptimal`, `IsKKTPair`, `IsProxPoint`, `isProxPoint_iff_isMin_proximalObjective`, `existsUnique_isProxPoint`, `augLagrangian`, `IsAugLagSaddle`, `IsALMUpdate` |
| Section II-A: BAL method Eq. (3), Eq. (4) | [`Papers/arxiv_2410_15358/BalancedALM.lean`](Papers/arxiv_2410_15358/BalancedALM.lean) | `balNormalMat`, `posDef_balNormalMat`, `balNormalSolve`, `matVec_balNormalMat_eq_iff`, `IsBALStep`, `isBALStep_fixedPoint_iff_isKKTPair` |
| Section II-B: Lifted problem Eqs. (5)–(7) | [`Papers/arxiv_2410_15358/BalancedALM.lean`](Papers/arxiv_2410_15358/BalancedALM.lean) | `liftedFeasibleSet`, `IsLiftedOptimal`, `liftedH`, `liftedG`, `liftedAffineProj`, `zero_in_liftedSubdiff_sum_iff_exists_isKKTPair` |
| Section II-B: Algorithm 1 & Theorem 1 | [`Papers/arxiv_2410_15358/AdaptiveBAL.lean`](Papers/arxiv_2410_15358/AdaptiveBAL.lean) | `abalEta`, `abalKappa`, `abalResidual`, `abalLamNext`, `IsABALStep`, `IsABALTrajectory`, `existsUnique_abalTrajectory`, `abal_lifted_drs_identity`, `abalLyapunov_step_le`, `thm_NDRS_conv`, `thm_NDRS_conv_primal`, `thm_NDRS_conv_from_init`, `abal_convergence_witness` |
| Section III-A & Appendix A: Problem (8), Theorem 2, Problem (9) | [`Papers/arxiv_2410_15358/BeamformingFormulation.lean`](Papers/arxiv_2410_15358/BeamformingFormulation.lean) | `IsBeamformingFeasible`, `IsBeamformingOptimal`, `totalPower_eq_PT_of_isBeamformingOptimal`, `reallocateBeamforming`, `thm_conv_exists_all_equalities`, `exists_isBeamformingOptimal_of_exists_feasible`, `thm_conv`, `beamformingSetW`, `IsProbEqFeasible`, `IsProbEqOptimal`, `beamformingWitness_isBeamformingOptimal` |
| Section III-B: Splitting Problem (10) | [`Papers/arxiv_2410_15358/BeamformingFormulation.lean`](Papers/arxiv_2410_15358/BeamformingFormulation.lean) | `opA`, `opB`, `traceInvObj`, `IsProb2Feasible`, `IsProb2Optimal`, `isProb2Feasible_iff`, `isProb2Optimal_iff` |
| Section III-C: Lemma 1 (Eq. (12)) & Lemma 2 | [`Papers/arxiv_2410_15358/CustomizedSubproblems.lean`](Papers/arxiv_2410_15358/CustomizedSubproblems.lean) | `lemma1_blockwise_not_mem_beamformingSetW`, `lemma1_repaired_jointSimplex_isMinOn_beamformingSetW`, `projBeamformingSetW_isMinOn`, `projBeamformingSetW_unique`, `existsUnique_pos_root_proxCubic`, `lemma2_global_prox_traceInv`, `proxTraceInv_isMinOn_posDef`, `proxTraceInv_unique`, `lemma2_noncommuting_witness` |
| Appendix C: Perturbed stopping criterion Eqs. (19)–(20) | [`Papers/arxiv_2410_15358/CustomizedSubproblems.lean`](Papers/arxiv_2410_15358/CustomizedSubproblems.lean) | `SatisfiesAppendixCCriterion`, `paperTolMin`, `repairedTolMax`, `appendixC_minTol_counterexample`, `appendixC_repaired_isBeamformingFeasible` |
| Appendix B: Vectorization & block operators Eqs. (14)–(15) | [`Papers/arxiv_2410_15358/CustomizedABALMatrix.lean`](Papers/arxiv_2410_15358/CustomizedABALMatrix.lean) | `vecMat`, `vecW`, `vecPrimal`, `vecDual`, `channelStack`, `blockA`, `blockB`, `blockD`, `blockRHS`, `matVec_blockD_vecPrimal`, `matAdjVec_blockD_vecDual_W`, `matAdjVec_blockD_vecDual_Z` |
| Section III-B & Appendix B: Customized ABAL Eq. (11), Eq. (18) | [`Papers/arxiv_2410_15358/CustomizedABAL.lean`](Papers/arxiv_2410_15358/CustomizedABAL.lean) | `balNormalMat_blockD_eq_fromBlocks`, `schurMat`, `schurMat_ofReal_eq_matrix_schurComplement`, `posDef_schurMat`, `dualSys_iff_schur`, `isLinearEqOptimal_beamformingVecObj_iff_isProb2Optimal`, `isProxPoint_beamformingVecObjW_iff_eq_projBeamformingSetW`, `isProxPoint_beamformingVecObjZ_iff_eq_proxTraceInv`, `IsCustomizedABALStep`, `isCustomizedABALStep_iff_isABALStep`, `isCustomizedABALStep_closedForm_iff_isABALStep`, `eq11_mu_update_literal_counterexample`, `eq11_H_adjoint_literal_counterexample` |
