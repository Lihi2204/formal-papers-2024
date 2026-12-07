# Convergence Result for the Gradient-Push Algorithm and Application to Push-DIGing (`arXiv:2407.13564v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement and proof discrepancies observed in `Gradient_push_v33.tex` (`arXiv:2407.13564v1`, submitted 2024-07-18) during Lean 4 formalization, together with the mathematically equivalent repairs and concrete Lean counterexamples formalized in `Papers/arxiv_2407_13564/SpectralMixing.lean` and `Papers/arxiv_2407_13564/Witnesses.lean`.

### 1. Strong Connectivity Remark in Assumption 1 (`arXiv:2407.13564v1`, lines 162–164)

- **Source statement**: Assumption 1 states: *"Graph $G$ is strongly connected. When $G$ is strongly connected, then it contains directed edge $(i,j) \in V \times V$ for all $i,j$"*.
- **Note**: Strong connectivity means that there exists a directed *path* between every ordered pair of vertices $(i, j)$, not that every single directed edge $(i, j)$ is present (which would require $G$ to be the complete digraph). In the Perron–Frobenius theory used throughout the paper (`IsMixingMatrix`), only irreducibility of $W$ (strong connectivity of $G$) and positive diagonal weights $W_{ii} > 0$ are needed.
- **Formalization & counterexample**: `IsMixingMatrix` in `Papers/arxiv_2407_13564/Defs.lean` requires column-stochasticity, irreducibility (`Matrix.IsIrreducible`), and $W_{ii} > 0$. `threeCycle_missing_edge_witness` in `Papers/arxiv_2407_13564/Witnesses.lean` constructs the $3 \times 3$ lazy directed cycle $W$ ($W_{ii} = 1/2$, $W_{i+1, i} = 1/2$, and $W_{01} = 0$), proving `IsMixingMatrix W ∧ W 0 1 = 0`.

### 2. Spectral Radius $\rho \in (0, 1)$ and Norm Notation in Section 2 (`arXiv:2407.13564v1`, Theorem 2.1 and Remark 2.2, lines 357–370)

- **Source statement**: Line 359 states *"we have $\rho \in (0,1)$ when Assumption 1 holds true"*, where $\rho := |||W - W^\infty|||_\pi$, and Remark 2.2 / Equation (2.3) (line 369) divides by $\rho$. Additionally, Equation (2.2) (line 362) writes $\|1_n - n\pi\|_{\pi \otimes 1_d}$ for an $n$-vector in $\mathbb{R}^n$.
- **Note**: When $W = \pi \mathbf{1}_n^\top$ (for example, the uniform doubly stochastic matrix $W_{ij} = 1/n$ for $n \ge 2$), $W - W^\infty = 0$ and $\rho = 0 \notin (0, 1)$, so division by $\rho$ in Equation (2.3) requires $\rho > 0$. Moreover, $1_n - n\pi \in \mathbb{R}^n$ is normed in $\|\cdot\|_\pi$ (`piNorm`) rather than $\|\cdot\|_{\pi \otimes 1_d}$.
- **Formalization & counterexample**: `piOpNorm_sub_wInfty_lt_one` (`SpectralMixing.lean`) establishes $0 \le \rho < 1$, and `remark_eq_2_10` assumes `0 < ρ` explicitly (using `piNorm` in `priorCKY2StepBound`). `unifTwo_mixing_rho_eq_zero` (`SpectralMixing.lean`) verifies that the $2 \times 2$ uniform mixing matrix $W_{ij} = 1/2$ satisfies `IsMixingMatrix W` while $\rho = 0$.

### 3. Agent Count and Gradient Initialization in Algorithm 1 (`arXiv:2407.13564v1`, lines 307 and 314)

- **Source statement**: Line 307 of Algorithm 1 initializes $y_i(0) = 1$ for $i \in \{1, \dots, m\}$, and line 314 sets $\mathbf{v}_i(0) = \nabla f(z_i(GP_{iterate}))$ at the transition from Phase 1 (gradient-push) to Phase 2 (Push-DIGing).
- **Note**: Throughout the paper the number of agents is $n$ (not $m$), and in Push-DIGing (Equation (1.3)) each agent $i$ tracks its *local* gradient $\nabla f_i$ so that $\sum_{i=1}^n \mathbf{v}_i(t) = \sum_{i=1}^n \nabla f_i(\mathbf{z}_i(t))$ is preserved at every step; initializing with the global gradient $\nabla f = \sum_{k=1}^n \nabla f_k$ multiplies the gradient-tracker sum by $n$.
- **Formalization & counterexample**: `hybridZ` and `hybridPhase2V` in `Papers/arxiv_2407_13564/PushDiging.lean` index agents over `Fin n` and initialize Phase 2 with $\mathbf{v}_i(0) = \nabla f_i(z_i(k_{GP}))$, verified by `sum_hybridPhase2V_eq_sum_grad` and `hybrid_algorithm_phase_witness` (`Witnesses.lean`). `hybrid_globalGrad_breaks_tracking_witness` (`Witnesses.lean`) confirms on `asymTwoMat` ($n = 2$) that initializing with the global gradient violates $\sum_i \mathbf{v}_i(0) = \sum_i \nabla f_i(\mathbf{z}_i(0))$.

### 4. Strict Positivity of Contraction Constant $\eta_\varepsilon$ in Theorem 2.3 Case 2 (`arXiv:2407.13564v1`, line 416)

- **Source statement**: Theorem 2.3 Case 2 states *"$\eta_\varepsilon > 0$ for Case 2 denotes the contraction constant of $T_{\alpha_0}$ which will be verified to be $\eta_\varepsilon \in (0,1)$"*.
- **Note**: When $W_{ij} = 1/n$ and $A_k = I_d$ with $\varepsilon = 1$, we have $\pi_k = 1/n$, $L_k = 1$, $\alpha_0 = \frac{2n(1/n)}{1 + 1} = 1$, and $T_{\alpha_0}(w) = (W \otimes I_d)(w - w) = 0$ identically, so the sharp contraction factor is $\eta_\varepsilon = 0 \notin (0, 1)$. Replacing $\eta_\varepsilon$ by $\max(\eta_{\mathrm{raw}}, 1/2) \in (0, 1)$ keeps $C = (1 - \eta_\varepsilon)/\alpha_0 > 0$ valid for all admissible instances.
- **Formalization & counterexample**: `gradPushOp_contraction_case2` (`QuadraticCase.lean`) produces $\eta \in (0, 1)$ satisfying Equation (2.9), and `unifTwo_case2_eta_zero_witness` (`Witnesses.lean`) constructs the $2 \times 2$ instance where $T_{\alpha_0} \equiv 0$ and the sharp contraction constant is $0$.

### 5. Lower Summation Index in Theorem 2.6 (`arXiv:2407.13564v1`, line 468)

- **Source statement**: Theorem 2.6 writes $\sqrt{\sum_{k=0}^n \frac{1}{\pi_k}}$ in the upper bound for $\|w^\alpha - n\pi \otimes x_*\|_{\pi \otimes 1_d}$.
- **Note**: Agents are indexed $1 \le k \le n$ ($\pi_1, \dots, \pi_n$), and $\pi_0$ is undefined; Lemma 5.4 (line 1039) writes the intended sum $\sqrt{\sum_{k=1}^n \frac{1}{\pi_k}}$.
- **Formalization**: `piVecNorm_fixedPoint_sub_kronVec_opt_le` (`DistanceEstimates.lean`) and `fixedPoint_sub_kronVec_opt_le_case1` / `fixedPoint_sub_kronVec_opt_le_case2` (`ConvergenceBounds.lean`) sum over `k : Fin n` (corresponding to $1 \le k \le n$).

### 6. Stepsize Bound $\alpha/n \le 2/(\mu + \bar{L})$ in Lemma 5.3 Proof (`arXiv:2407.13564v1`, lines 1024–1029)

- **Source statement**: In the proof of Lemma 5.3, Lemma 3.3 (which invokes Lemma 3.2 at stepsize $\alpha/n$ and requires $\alpha/n \le 2/(\mu + \bar{L})$) is applied for all $\alpha \in (0, \alpha_0]$ (while line 1024 also writes $-\frac{\alpha}{n}\sum_{i=1}^n \nabla f_i(\bar{w}^\alpha) = -\alpha \nabla f_{\mathrm{avg}}(\bar{w}^\alpha)$).
- **Note**: For Case 1, $\alpha_0/n \le 2/(\mu + \bar{L})$ holds for all $n \ge 1$ (`case1StepBound_div_n_le_avg`), and for Case 2 it holds whenever $n \ge 2$ (`quadStepBound_div_n_le_avg`). However, when $n = 1$ in Case 2 (for instance $W = I_1$, $A_0 = I_1$, $\mu = 1$, $\varepsilon = 1/2$), $\alpha_0 = 2 / (1 + 1/2) = 4/3 > 1 = 2/(\mu + \bar{L})$, so $\alpha_0 / n \le 2/(\mu + \bar{L})$ fails at $\alpha = \alpha_0$ (and the unscaled step $\alpha_0$ itself already exceeds $2/(\mu + \bar{L})$ for $n = 2$ on $W_{ij} = 1/2, A_k = I_2$). Lemma 5.3's conclusion nevertheless remains unconditionally true at $n = 1$ because $\bar{w}^\alpha = w_1^\alpha$ forces $\nabla f_1(\bar{w}^\alpha) = 0$ and hence $\bar{w}^\alpha = x_*$ (`blockAvg_sub_opt_eq_zero_of_subsingleton`).
- **Formalization & counterexamples**: `blockAvg_sub_opt_le` (`DistanceEstimates.lean`) handles $n = 1$ and $n \ge 2$ separately so Lemma 5.3 holds for all $n \ge 1$; `oneAgent_case2_step_exceeds_avg_witness` and `unifTwo_case2_unscaled_step_witness` (`Witnesses.lean`) verify the $n = 1$ and $n = 2$ stepsize inequalities $\alpha_0 = 4/3 > 1 = 2/(\mu + \bar{L})$.

### 7. Sign Typo in Proof of Theorem 2.4 (`arXiv:2407.13564v1`, line 830)

- **Source statement**: Line 830 writes *"Now we use $u(0) = 0 \in \mathbb{R}^{nd}$ and $u(1) = \alpha J(\nabla F(0))$ to find $\|w^\alpha\|_{\pi \otimes 1_d} \le \frac{1}{C}\|J(\nabla F(0))\|_{\pi \otimes 1_d}$"*.
- **Note**: By definition (Equation (2.6)), $u(1) = T_\alpha(0) = -\alpha J(\nabla F(0))$. Since $\|{-}\alpha J(\nabla F(0))\|_{\pi \otimes 1_d} = \alpha \|J(\nabla F(0))\|_{\pi \otimes 1_d}$, the resulting norm bound is unaffected.
- **Formalization & counterexample**: `existsUnique_fixedPoint_and_norm_le` (`FixedPoint.lean`) proves `piVecNorm π (gradPushOp W π g α 0) = α * piVecNorm π (mixOp W (fun j ↦ g j 0))` directly from `gradPushOp_apply`, and `asymTwo_gradPushOp_zero_sign_witness` (`Witnesses.lean`) verifies $T_1(0) = -J(\nabla F(0)) \neq J(\nabla F(0))$ on `asymTwoMat`.

## Source & Attribution

- **Title**: *Convergence result for the gradient-push algorithm and its application to boost up the Push-DIging algorithm*
- **Author(s)**: Hyogi Choi, Woocheol Choi, Gwangil Kim
- **Copyright**: Copyright © 2024 Hyogi Choi, Woocheol Choi, Gwangil Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.13564 (`arXiv:2407.13564v1`, submitted 2024-07-18); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, algorithms, intermediate lemmas, propositions, and convergence theorems in Sections 1–5 of `Gradient_push_v33.tex` (`arXiv:2407.13564v1`, submitted 2024-07-18), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 6 of the preprint presents numerical experiments and plots (`Figures 1–6`) rather than mathematical theorems; concrete multi-agent witnesses on non-doubly-stochastic networks and formal counterexamples documenting minor discrepancies in the preprint are included in `Papers/arxiv_2407_13564/Witnesses.lean`.

All declarations are isolated inside `namespace Papers.arxiv_2407_13564` and built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.colStochastic`, `Matrix.IsIrreducible`, Perron–Frobenius theory, `Matrix.kronIdMap`, `Matrix.weightedNorm`, `StrongConvexOn`, `TauCeti.HasLipschitzGrad`, and `Matrix.PosSemidef` / `Matrix.PosDef`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2407_13564.lean` | Root umbrella re-exporting all 15 leaf modules |
| `Papers/arxiv_2407_13564/Defs.lean` | Mixing matrices `IsMixingMatrix` (Assumptions 1–2), limit matrix $W^\infty = \pi \mathbf{1}_n^\top$, weighted norms `piInner`, `piNorm`, `piVecNorm`, Kronecker mixing operator `mixOp`, and block average `blockAvg` |
| `Papers/arxiv_2407_13564/Algorithms.lean` | Gradient-push iterations Equation (1.2) (`gpX12`, `gpW12`, `gpZ12`) and Equations (2.4), (2.6)–(2.8) (`gradPushOp` $T_\alpha$, `gpW`, `gpZ`, `pertOp` $P_t$), equivalence bridge, and critical stepsize threshold $\alpha_{GP}$ (Definition 1.1) |
| `Papers/arxiv_2407_13564/PushDiging.lean` | Push-DIGing algorithm Equation (1.3) (`pdX`, `pdY`, `pdZ`, `pdV`), gradient-tracking sum invariants, Algorithm 1 (`hybridZ`, `hybridPhase2V`), and threshold $\alpha_{PD}$ (Definition 1.3) |
| `Papers/arxiv_2407_13564/PerronVec.lean` | Existence and uniqueness of the positive Perron right eigenvector $\pi$ (`IsMixingMatrix.perronVec`) and weighted non-expansiveness of $J = W \otimes I_d$ (Lemma 3.4) |
| `Papers/arxiv_2407_13564/SpectralMixing.lean` | Induced matrix norm identity `|||A ⊗ I_d|||_{π ⊗ 1_d} = |||A|||_π` (Lemma 5.2), spectral gap $\rho < 1$, push-sum weight bounds Equation (2.5) (`gpYInvSup`, `exists_inv_gpY_sub_le_mul_pow`), and comparison statement for `[CKY2]` (Theorem 2.1, Remark 2.2 / Equation (2.3)) |
| `Papers/arxiv_2407_13564/Case1Contraction.lean` | Descent and strong-convexity coercivity bounds (Lemmas 3.1, 3.2, 3.3) and contraction of $T_\alpha$ for strongly convex smooth local costs (Theorem 2.3 Case 1) |
| `Papers/arxiv_2407_13564/QuadraticProps.lean` | Quadratic spectral contraction (Lemma 3.5), maximum Hessian eigenvalue `quadHessianMaxEig`, stepsize threshold `quadStepBound`, and aggregate strong convexity |
| `Papers/arxiv_2407_13564/QuadraticCase.lean` | Contraction of $T_\alpha$ for convex quadratic local costs with strongly convex aggregate (Theorem 2.3 Case 2) |
| `Papers/arxiv_2407_13564/FixedPoint.lean` | Contraction fixed-point existence, uniqueness, and uniform bound $R = \frac{1}{C}\|J(\nabla F(0))\|_{\pi \otimes 1_d}$ (`existsUnique_fixedPoint_and_norm_le`, `fixedPointOp`), plus minimizer uniqueness |
| `Papers/arxiv_2407_13564/Perturbation.lean` | Exponential decay of $P_t(w)$ (Lemma 4.1: `pertOp_piVecNorm_le`, `pertOp_piVecNorm_le_of_isMixingMatrix`), infinite product $V_\alpha$ bound (Lemma 4.2: `vAlpha_le_exp`), and perturbed contraction recurrence |
| `Papers/arxiv_2407_13564/FixedPointConvergence.lean` | Perturbed sequence convergence estimate $\mathcal{R}(t)$ (`gpRemainder`, `seq_sub_fixedPoint_le`, `gpW_sub_fixedPoint_le`, `gpW12_succ_sub_fixedPoint_le`) and asymptotic $O(\alpha)$ bounds |
| `Papers/arxiv_2407_13564/DistanceEstimates.lean` | Fixed-point distance decomposition (Lemma 5.1: `piVecNorm_sub_kronVec_le`), consensus-point error bound (Lemma 5.3: `blockAvg_sub_opt_le`), Cauchy–Schwarz weighted estimate (Lemma 5.4: `sum_blockAvg_sub_scaled_le`), and consensus residual bound (`fixedPoint_consensus_error_le`) |
| `Papers/arxiv_2407_13564/ConvergenceBounds.lean` | Standalone Case 1 and Case 2 theorems for unique fixed points (Theorem 2.4), sharp finite-time perturbed convergence rates (Theorem 2.5), consensus residual (Proposition 5.5), and optimality bias (Theorem 2.6) |
| `Papers/arxiv_2407_13564/MainTheorem.lean` | Linear convergence of gradient-push iterates to an $O(\alpha)$-neighborhood of $x_*$ for $\alpha \in (0, \alpha_0]$ in both Case 1 and Case 2, and lower bounds on $\alpha_{GP}$ (Theorem 1.2) |
| `Papers/arxiv_2407_13564/Witnesses.lean` | Joint non-vacuity witnesses on asymmetric networks (`asymTwoMat`), Algorithm 1 phase conservation witness, and formal counterexamples for `## Formalization Notes` |

## Source Correspondence

| Preprint Item (`Gradient_push_v33.tex`, `arXiv:2407.13564v1`) | Lean Declaration(s) in `Papers.arxiv_2407_13564` |
|:--- |:--- |
| Assumptions 1–2 | `IsMixingMatrix`, `IsMixingMatrix.existsUnique_perronVec`, `IsMixingMatrix.perronVec` |
| Equations (1.2), (2.4)–(2.8) | `gpX12`, `gpW12`, `gpZ12`, `gradPushOp`, `gpW`, `gpZ`, `pertOp`, `gpYInvSup`, `exists_inv_gpY_sub_le_mul_pow` |
| Definition 1.1 ($\alpha_{GP}$) & Definition 1.3 ($\alpha_{PD}$) | `IsAdmissibleGPStepBound`, `alphaGP`, `IsAdmissiblePDStepBound`, `alphaPD` |
| Theorem 1.2 (Cases 1 & 2) | `gpW_linear_convergence_case1`, `gpZ_linear_convergence_case1`, `gpZ12_linear_convergence_case1`, `case1StepBound_isAdmissible`, `gpW_linear_convergence_case2`, `gpZ_linear_convergence_case2`, `gpZ12_linear_convergence_case2`, `quadStepBound_isAdmissible` |
| Equation (1.3) & Algorithm 1 | `pdX`, `pdY`, `pdZ`, `pdV`, `hybridZ`, `hybridPhase2V`, `sum_hybridPhase2V_eq_sum_grad` |
| Theorem 2.1 (cited `[CKY2]`) & Remark 2.2 / Equation (2.3) | `priorCKY2StepBound`, `PriorCKY2Statement`, `remark_eq_2_10` |
| Theorem 2.3 (Cases 1 & 2) | `gradPushOp_contraction_case1`, `gradPushOp_contraction_case2_of_posDef`, `gradPushOp_contraction_case2` |
| Theorem 2.4 | `existsUnique_fixedPoint_and_norm_le`, `fixedPointOp`, `piVecNorm_fixedPointOp_le`, `existsUnique_fixedPoint_case1`, `existsUnique_fixedPoint_case2` |
| Theorem 2.5 | `gpRemainder`, `gpW_sub_fixedPoint_le`, `gpW12_succ_sub_fixedPoint_le`, `gpW_sub_fixedPoint_le_case1`, `gpW12_succ_sub_fixedPoint_le_case1`, `gpW_sub_fixedPoint_le_case2`, `gpW12_succ_sub_fixedPoint_le_case2` |
| Theorem 2.6 | `piVecNorm_fixedPoint_sub_kronVec_opt_le`, `fixedPoint_sub_kronVec_opt_le_case1`, `fixedPoint_sub_kronVec_opt_le_case2` |
| Lemmas 3.1, 3.2, 3.3, 3.4, 3.5 | `nesterov_interpolation`, `gradStep_contraction_nesterov`, `blockGradStep_contraction`, `piVecNorm_mixOp_le`, `piVecNorm_sq_sub_mixOp_sq`, `piVecNorm_mixOp_eq_iff`, `symm_posSemidef_sub_mul_contraction`, `symm_posSemidef_sub_mul_eq_iff` |
| Lemmas 4.1, 4.2 | `pertOp_piVecNorm_le`, `pertOp_piVecNorm_le_of_isMixingMatrix`, `vAlpha`, `vAlpha_le_exp` |
| Lemmas 5.1, 5.2, 5.3, 5.4, Proposition 5.5 | `piVecNorm_sub_kronVec_le`, `piVecOpNorm_eq_piOpNorm`, `blockAvg_sub_opt_le`, `blockAvg_sub_opt_le_case1`, `blockAvg_sub_opt_le_case2`, `sum_blockAvg_sub_scaled_le`, `fixedPoint_consensus_error_le`, `fixedPoint_consensus_error_le_case1`, `fixedPoint_consensus_error_le_case2` |
