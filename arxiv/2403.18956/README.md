# Characterizing Controllability and Observability for Systems with Locality, Communication, and Actuation Constraints

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lauren Conger, Yiheng Lin, Adam Wierman, and Eric Mazumdar, *Characterizing Controllability and Observability for Systems with Locality, Communication, and Actuation Constraints* (`arXiv:2403.18956v2`).

## Formalization Notes

The following technical adjustments relative to the source preprint (`arXiv:2403.18956v2`) were identified during formalization and resolved in the Lean development:

### 1. Invertibility Hypothesis in Theorem 4 (Section 4.1)

- **Source statement**: Theorem 4 states that when $S_u = 0$ and $S_x = 0$, $Y_c^2 = V_c$ for all $A \in \mathbb{R}^{N_x \times N_x}$ and $B \in \mathbb{R}^{N_x \times N_u}$, where $Y_c = \operatorname{volume}\{A^T x_0 : h_c(x_0) \le 1\}$ and $V_c = \det W_c$.
- **Note**: In the proof of Theorem 4, the change of variables $y = A^T x_0$ maps $\{x_0 : h_c(x_0) \le 1\}$ onto $\{y : \|D^\dagger y\|_2^2 \le 1\}$ only when $A^T$ (equivalently $A$) is invertible. If $A$ is singular while $V_c > 0$, then $A^T$ maps $\mathbb{R}^{N_x}$ into a proper subspace of Lebesgue measure zero, so $Y_c = 0 \ne V_c$.
- **Counterexample**: Take $N_x = 1$, $N_u = 1$, $T = 1$, $A = [0]$, $B = [1]$, and $S_x = 0, S_u = 0$ (formalized in `Papers.arxiv_2403_18956.erratum_thm1_singular_A_counterexample` in `Papers/arxiv_2403_18956/PowerGridSwing.lean`). Here $W_c = B B^\top = [1]$, so $V_c = 1$, whereas $A^1 x_0 = 0$ for every $x_0 \in \mathbb{R}$, giving $Y_c = 0$ and $Y_c^2 = 0 \ne 1 = V_c$.
- **Resolution**: `Papers.arxiv_2403_18956.constrainedControllability_zero_zero_sq` (and its observability dual `constrainedObservability_zero_zero_sq`) assumes `IsUnit A` and establishes $Y_c^2 = V_c$ for all $B$ (both controllable and uncontrollable).

### 2. Absolute Value of Determinant Prefactor in Algorithm 1 and Proposition 6 (Section 4.2)

- **Source statement**: Step 5 of Algorithm 1 returns $\det(A^T) / \sqrt{\det((-M M^\dagger N + N)^\top (-M M^\dagger N + N))}$ as the constrained controllability volume $Y_c$.
- **Note**: Under the linear change of variables $y = A^T x_0$, Lebesgue volume scales by $|\det(A^T)|$ rather than the signed determinant $\det(A^T)$. When $\det(A^T) < 0$, the signed formula is negative whereas $Y_c > 0$. In addition, finiteness of the preimage ellipsoid volume requires feasibility of the constrained SLS problem and invertibility of $A^T$.
- **Counterexample**: Take $N_x = 1$, $N_u = 1$, $T = 1$, $A = [-1]$, $B = [1]$, and $S_x = 0, S_u = 0$ (formalized in `Papers.arxiv_2403_18956.erratum_alg1_negative_det_counterexample` in `Papers/arxiv_2403_18956/PowerGridSwing.lean`). Here $\det(A^1) = -1 < 0$, while $Y_c = 1 = |\det(A^1)| > 0$.
- **Resolution**: `Papers.arxiv_2403_18956.algVolume` uses `|(A ^ T).det|` in the numerator, and `constrainedControllability_eq_algVolume` proves $Y_c = \mathrm{algVolume}$ under `IsSLSInputFeasible`.

### 3. Nonzero Initial State and Positive Ambient Dimension in Lemma 7 and Theorem 9 (Section 4.3)

- **Source statement**: Lemma 7 states $\dim \mathcal{S}(x_0) = \operatorname{rank}(Z_h)$ without excluding $x_0 = 0$, and Theorem 9 states $\mathcal{S}(x_0) = \mathcal{T}(x_0)$ for almost every $x_0$ without noting $N_x \ge 1$.
- **Note**: Under the paper's alternative parameterization $\{[x_0[1] I, \dots, x_0[N_x] I]\vec{\phi} : Z_{AB0}\phi = [I; 0]\}$, at $x_0 = 0$ the block matrix $[x_0[1] I, \dots, x_0[N_x] I]$ is zero rather than full row rank, so that image collapses to $\{0\}$ of dimension $0$ even when $\operatorname{rank}(Z_h) > 0$ (whereas for $x_0 \ne 0$, which holds for Lebesgue-almost-every $x_0 \in \mathbb{R}^{N_x}$ whenever $N_x \ge 1$, it agrees with $\{\mathbf{s} : Z_{AB0}\mathbf{s} = [x_0; 0]\}$ and has dimension $\operatorname{rank}(Z_h)$).
- **Resolution**: `Papers.arxiv_2403_18956.dim_unconstrainedTrajectorySet` states the affine subspace and dimension identity directly on $\mathcal{S}(x_0) = \{\mathbf{s} : Z_{AB0}\mathbf{s} = [x_0; 0]\} = Z_p x_0 + \operatorname{range}(Z_h)$ for every $x_0 \in \mathbb{R}^{N_x}$, and `constrainedTrajectorySet_eq_unconstrainedTrajectorySet_of_coord_ne_zero` / `ae_constrainedTrajectorySet_eq_unconstrainedTrajectorySet` establish $\mathcal{T}(x_0) = \mathcal{S}(x_0)$ for every $x_0$ with all coordinates nonzero (hence almost everywhere for any $N_x \in \mathbb{N}$).

### 4. Minor Display Conventions

- In Section 3 (the unnumbered display following Equation (6)), the schematic block expressions for $(v_1, D_1)$ omit the $t = 0$ block $S_x[0] \vec{I}$, write $S_x[1] \vec{I}$ in place of $S_x[1] \hat{A} \vec{I}$, and omit the leading $S_x[T - 1]$ factor on the final $\hat{B}$ block of $D_1$. `slsConstraintMatrix` and `slsConstraintVector` in `Papers/arxiv_2403_18956/SLSConstraints.lean` implement the exact unrolled identity $S_x \vec{\phi}_x = v_1 + D_1 \vec{\phi}_u$ for the closed-loop rollout $\phi_x$.
- In Section 4.3, prose following the display of $Z_{AB0}$ writes $\mathbb{R}^{N_x T \times (N_x + N_u) T}$ for the block matrix with $T + 1$ block rows (one initial-state block $\phi_x(0) = I$ plus $T$ step/terminal blocks); `slsDynamicsMatrix` uses row index `Fin (T + 1) × Fin N_x`.

## Source & Attribution

- **Title**: *Characterizing Controllability and Observability for Systems with Locality, Communication, and Actuation Constraints*
- **Author(s)**: Lauren Conger, Yiheng Lin, Adam Wierman, Eric Mazumdar
- **Copyright**: Copyright © 2024 Lauren Conger, Yiheng Lin, Adam Wierman, Eric Mazumdar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18956 (`arXiv:2403.18956v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, benchmark models, and counterexamples are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

- **Formalized content**: Classical finite-horizon controllability and observability Gramian determinants ($V_c, V_o$) and transpose duality (Section 2.1); System Level Synthesis (SLS) closed-loop rollout parameterization and time-varying state-feedback equivalence (Section 2.2); vectorization lift $\hat{M}$, single-entry-per-row selector matrices (`IsRowSelector`), directed state-influence graph geodesics, and actuation-delay, communication-speed, and locality constraints (Section 3); constrained controllability and observability ellipsoids and volumes ($Y_c, h_c, Y_o, h_o$, Section 3); reduction to classical controllability and observability when $S_x = 0, S_u = 0$ and $A$ is invertible (Theorem 4, Section 4.1); column-wise constraint independence and decomposition (Lemma 5 and Algorithm 1 Step 1) and closed-form ellipsoid volume formula (Algorithm 1 and Proposition 6, Section 4.2); dimension formulas for unconstrained and constrained trajectory spaces $\mathcal{S}(x_0)$ and $\mathcal{T}(x_0)$ (Lemmas 7–8, Section 4.3 and Appendices A–B); zero-loss optimality theorem and sufficient rank condition $\operatorname{rank}(Z_h) = \operatorname{rank}(Z_h H)$ (Theorem 9 and Corollary 10, Section 4.3); tridiagonal quadratic objective separability (Remark 1); and the linearized discretized power-grid swing-equation model with exact feasibility/volume/delay witnesses (Section 5.1).
- **Unformalized empirical plots**: Runtime timing benchmarks comparing wall-clock execution speed across random trials (Section 5.2, Figure 2) are empirical timing plots rather than mathematical statements and are not formalized.

## Module Structure

| Source Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Sections 3–4 (geometry) | `Papers/arxiv_2403_18956/EllipsoidGeometry.lean` | `normalizedVolume`, `normalizedVolume_quadraticEllipsoid_zero`, `normalizedVolume_pinv_sublevel_of_surjective`, `posDef_transpose_mul_self_and_normalizedVolume_image`, `sInf_dotProduct_add_mulVec_eq`, `pinv_blockDiagonal'`, `nullSpaceProj_blockDiagonal'`, `rank_colBlockConcat_smul` |
| Section 2.1–2.2 | `Papers/arxiv_2403_18956/SLSParameterization.lean` | `classicalControllability`, `classicalObservability`, `classicalObservability_eq_classicalControllability_transpose`, `horizonControllabilityMatrix`, `IsSLSClosedLoop`, `slsRolloutState`, `slsTerminalState`, `isSLSClosedLoop_iff_eq_slsRolloutState`, `slsFeedbackGain`, `existsUnique_isSLSClosedLoop_of_feedback` |
| Sections 1, 2.2, 3 | `Papers/arxiv_2403_18956/NetworkConstraints.lean` | `hatMul`, `hatMul_mulVec_vec`, `IsRowSelector`, `selectorMatrix`, `dynamicsAdjMatrix`, `influenceDist`, `actuationDelaySupport`, `commSpeedStateSupport`, `commSpeedInputSupport`, `localityStateSupport`, `localityInputSupport` |
| Sections 3, 4.2, 4.3 | `Papers/arxiv_2403_18956/SLSConstraints.lean` | `slsDynamicsMatrix` ($Z_{AB0}$), `slsDynamicsMatrix_mul_fromRows_eq_iff`, `slsConstraintMatrix` ($S_c$), `slsConstraintVector` ($C_c$), `slsObsConstraintMatrix` ($S_o$), `slsObsConstraintVector` ($C_o$), `slsConstraintMatrix_independent_columns` (Lemma 5), `slsColConstraintMatrix` ($S_i$), `slsColConstraintVector` ($C_i$), `slsConstraintMatrix_mulVec_add_eq_zero_iff_forall_col` |
| Sections 3, 4.1–4.2 | `Papers/arxiv_2403_18956/ConstrainedVolume.lean` | `constrainedControllabilityCost` ($h_c$), `exists_minimizer_constrainedControllabilityCost`, `constrainedControllability` ($Y_c$), `constrainedObservability` ($Y_o$), `constrainedControllability_zero_zero_sq` (Theorem 4), `constrainedObservability_zero_zero_sq`, `algMatrixM`, `algMatrixN`, `algResidualMatrix`, `algVolume` (Algorithm 1), `constrainedControllability_eq_algVolume` (Proposition 6) |
| Section 4.3, Appendices A–B | `Papers/arxiv_2403_18956/RankCondition.lean` | `slsParticularOperator` ($Z_p$), `slsHomogeneousOperator` ($Z_h$), `slsRankConditionMatrix` ($Z_h H$), `dim_unconstrainedTrajectorySet` (Lemma 7), `constrainedTrajectorySet_eq_affine_range_and_dim` (Lemma 8), `ae_constrainedTrajectorySet_eq_unconstrainedTrajectorySet` (Theorem 9), `sInf_cost_constrainedTrajectorySet_eq_unconstrained`, `constrainedControllability_sq_eq_classical_of_rank_eq` (Corollary 10), `sum_sq_mulVec_tridiagonal` (Remark 1) |
| Section 5.1 & `## Formalization Notes` | `Papers/arxiv_2403_18956/PowerGridSwing.lean` | `swingDiagBlock`, `swingOffDiagBlock`, `swingActuatorBlock`, `swingStateMatrix`, `swingInputMatrix`, `gridAdj`, `twoNodeSwing_locality_feasible_and_preserves_controllability`, `twoNodeSwing_actuationDelay_infeasible`, `erratum_thm1_singular_A_counterexample`, `erratum_alg1_negative_det_counterexample` |
| Root export | `Papers/arxiv_2403_18956.lean` | Re-exports all modules above |
