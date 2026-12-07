# Quantifying Maximum Actuator Degradation for a Given $\mathcal{H}_2/\mathcal{H}_\infty$ Performance with Full-State Feedback Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of **arXiv:2403.01333v1**:

- **Title**: *Quantifying Maximum Actuator Degradation for a Given $\mathcal{H}_2/\mathcal{H}_\infty$ Performance with Full-State Feedback Control*
- **Authors**: Hrishav Das, Eliot Nychka, and Raktim Bhattacharya (Aerospace Engineering, Texas A&M University)
- **Preprint**: `arXiv:2403.01333v1` (submitted 2 March 2024), https://arxiv.org/abs/2403.01333

---

## Source & Attribution

- **Source Work**: *"Quantifying Maximum Actuator Degradation for a Given $H_2/H_{\infty}$ Performance with Full-State Feedback Control"* (`arXiv:2403.01333v1`), https://arxiv.org/abs/2403.01333
- **Creators / Attribution Parties**: Hrishav Das, Eliot Nychka, Raktim Bhattacharya
- **Copyright Notice**: Copyright © 2024 Hrishav Das, Eliot Nychka, Raktim Bhattacharya (retained under the Creative Commons license).
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  - Canonical license summary: https://creativecommons.org/licenses/by/4.0/
  - Full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is provided on an "as-is" and "as-available" basis without warranties or conditions of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv-2403.01333.lean` and `Papers/arxiv-2403.01333/*.lean`) and companion documentation (`Papers/arxiv-2403.01333/README.md`) are an AI-generated formalization adapted from `arXiv:2403.01333v1`. All mathematical definitions, equations, theorems, proofs, and numerical F-16 longitudinal flight control benchmarks from the preprint have been translated into Lean 4 (`v4.36.0`).
- **Non-Endorsement Notice**: Nothing in this adaptation constitutes or implies permission to assert or imply that the original authors or attribution parties endorse this formalization or its use.

---

## Mathematical Overview & Scope

All theorems and lemmas in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2403_01333`, with zero external megatheorem axioms or open-conjecture hypotheses.

The paper studies full-state feedback control $\boldsymbol{u}(t) = \boldsymbol{K}\boldsymbol{x}(t)$ for a continuous-time linear time-invariant (LTI) plant subject to actuator degradation modeled by a first-order filter with cutoff frequency vector $\boldsymbol{\omega}_c \in \mathbb{R}_{++}^{n_u}$ and additive actuator noise $\boldsymbol{w}_a = \boldsymbol{W}_a \bar{\boldsymbol{w}}_a$ with $\boldsymbol{W}_a = \mathrm{diag}(1/\sqrt{\boldsymbol{\kappa}_a})$:
$$\dot{\boldsymbol{x}}_F(t) = -\mathrm{diag}(\boldsymbol{\omega}_c)(\boldsymbol{x}_F(t) - \boldsymbol{u}(t)), \qquad \hat{\boldsymbol{u}}(t) = \boldsymbol{x}_F(t) + \boldsymbol{w}_a(t).$$
Using the auxiliary gain change of variables $\boldsymbol{V} := \mathrm{diag}(\boldsymbol{\omega}_c)\boldsymbol{K}$ and the block-diagonal Lyapunov matrix $\boldsymbol{X} := \mathrm{diag}(\boldsymbol{Y}, \boldsymbol{I}_{n_u})$ with $\boldsymbol{Y} \in \mathbb{S}_{++}^{n_x}$, the product
$$\boldsymbol{P} = \boldsymbol{X}\boldsymbol{M}_{11} = \begin{bmatrix} \boldsymbol{Y}\boldsymbol{A} & \boldsymbol{Y}\boldsymbol{B}_u \\ \boldsymbol{V} & -\mathrm{diag}(\boldsymbol{\omega}_c) \end{bmatrix}$$
becomes jointly linear in the decision variables $(\boldsymbol{Y}, \boldsymbol{V}, \boldsymbol{\omega}_c)$. Combining this structured Lyapunov parameterization with congruence transformations and Schur complements yields convex Linear Matrix Inequality (LMI) programs that simultaneously synthesize the controller gain $\boldsymbol{K} = \mathrm{diag}(\boldsymbol{\omega}_c)^{-1}\boldsymbol{V}$ and quantify maximum permissible actuator degradation under closed-loop $\mathcal{H}_\infty$ (Theorem 1) and $\mathcal{H}_2$ (Theorem 2) performance bounds.

---

## Module Structure & Section Mapping

| Source Section | Lean 4 Module | Key Formalized Contents |
| :--- | :--- | :--- |
| **Section II**: Core Definitions (`preliminaries.tex`, Figs. 1–2, Eqs. (1)–(4)) | `Papers/arxiv-2403.01333/Defs.lean` | Fault filter (`scalarFaultFilterTransfer`, `faultyControl`, `filterVectorField`, `IsFilterTrajectory`), open-loop LTI plant (`OpenLoopLTISystem`, `controlledOutput`, `openLoopVectorField`, `IsOpenLoopTrajectory`), gain recovery (`stateFeedbackControl`, `auxGainMatrix`, `recoverGainMatrix`), closed-loop realization (`closedLoopA`, `closedLoopB`, `closedLoopC`, `weightedClosedLoopB`, `closedLoopTransferMatrix`, `closedLoopFreqResponse`, `IsClosedLoopTrajectory`), and structured Lyapunov product (`structuredLyapunov`, `linearizedLyapunovProd`). |
| **Section II**: Preliminaries & Remark 2 (`preliminaries.tex`, Eqs. (1)–(5), Remarks 1–2) | `Papers/arxiv-2403.01333/Preliminaries.lean` | Filter DC gain and $-3\text{ dB}$ cutoff modulus, multi-input diagonal transfer matrix, total stuck/floating actuator invariance (`isFilterTrajectory_const_of_cutoff_zero`), two-sided gain bijection, coupled ODE equivalence (`isClosedLoopTrajectory_iff`, `isClosedLoopTrajectory_weighted_iff`), and necessity of open-loop Lyapunov and Hurwitz stability (`openLoop_lyapunov_negSemidef_of_linearizedLyapunovProd`, `openLoop_isHurwitzStable_of_posDef_linearizedLyapunovProd`, `not_posDef_neg_linearizedLyapunovProd_of_not_isHurwitzStable`). |
| **Section III**: Actuator Bounds & Remark 3 (`technical_results.tex`) | `Papers/arxiv-2403.01333/ActuatorBounds.lean` | Actuator magnitude LMI (`actuatorGainLMIMat`, `posSemidef_actuatorGainLMIMat_iff`, `posDef_actuatorGainLMIMat_iff`, `exists_actuatorGainLMIMat_iff`), actuator noise weight (`actuatorNoiseWeight`, `antitoneOn_actuatorNoiseScale`, `norm_actuatorNoiseWeight_mulVec_le`), convex objective (`degradationObjective`, `degradationObjectiveLp`, `convexOn_degradationObjectiveLp`), passive feedback decoupling (`passiveFeedbackV`), and actuator channel DC gain / $\mathcal{H}_\infty$ norm (`actuatorChannelFreqResponse_hInftyNorm_eq_dcGain`). |
| **Section III**: BRL Bridge (`technical_results.tex`, Eq. (6)) | `Papers/arxiv-2403.01333/HInftyFrequencyBridge.lean` | Bounded Real Lemma block matrix (`brlMatrix`), diagonal congruence to `Matrix.brlThreeBlockMatrix` (`posDef_neg_brlMatrix_iff_brlThreeBlockMatrix`), algebraic quadratic dissipation (`brlMatrix_quadratic_dissipation`), finite-horizon time-domain $\mathcal{L}_2$-gain bound (`brlMatrix_trajectory_l2_gain`), and frequency-domain `RobustControl.hInftyNorm` + Hurwitz stability bounds (`hInftyNorm_freqResponse_le_of_posSemidef_brlMatrix`, `isHurwitzStable_and_hInftyNorm_lt_of_posDef_brlMatrix`). |
| **Section III**: Theorem 1 (`technical_results.tex`, lines 10–107) | `Papers/arxiv-2403.01333/HInftyTheorem.lean` | Repaired LMI `hInftyLMIMat`, disproofs of the un-negated printed display (`hInftyLMIMatUnnegated`, `not_negSemidef_hInftyLMIMatUnnegated_of_pos`, `not_negSemidef_hInftyLMIMatUnnegated_of_C_z_ne_zero`), block congruence (`posSemidef_neg_hInftyLMIMat_iff_brlMatrix`), Schur complements (`posSemidef_neg_hInftyLMIMat_iff_schur`, `posDef_neg_hInftyLMIMat_iff_schur`), convexity (`convex_isHInftyFeasible`, `convexOn_degradationObjective_on_isHInftyFeasible`), and guarantees (`IsHInftyFeasible`, `hInfty_performance_guarantee`, `hInfty_strict_performance_guarantee`). |
| **Section III**: Theorem 2 (`technical_results.tex`, lines 110–152) | `Papers/arxiv-2403.01333/H2Theorem.lean` | Lyapunov and output LMIs (`h2LyapunovLMIMat`, `h2OutputLMIMat`), Schur equivalences (`posSemidef_neg_h2LyapunovLMIMat_iff_schur`, `posSemidef_h2OutputLMIMat_iff_of_posDef_Y`, `posSemidef_h2OutputLMIMat_iff_of_posDef_Q`), convexity (`convex_isH2Feasible`, `convexOn_degradationObjectiveLp_on_isH2Feasible`), performance guarantees (`IsH2Feasible`, `h2_performance_guarantee`, `h2_strict_performance_guarantee`, `h2_norm_performance_guarantee`), and counterexample `h2_printed_norm_bound_counterexample`. |
| **Section III**: Re-export Umbrella | `Papers/arxiv-2403.01333/TechnicalResults.lean` | Re-exports `ActuatorBounds`, `HInftyFrequencyBridge`, `HInftyTheorem`, and `H2Theorem`. |
| **Section IV**: Examples — F-16 Flight Control (`main.tex`, lines 50–137, Table 1, Figs. 3–5) | `Papers/arxiv-2403.01333/F16Application.lean` | 4-state, 3-actuator, 1-disturbance, 2-output F-16 longitudinal model (`f16System`, `f16Wd`, `f16Gamma`), Table 1 and Figs. 3–5 benchmarks and comparative ordering theorems (`f16Table1Cutoff_ordering`, `f16Table1Gain_ordering`, `f16Table1Noise_ordering`, `f16_h2_vs_hInfty_tradeoff`), rational Lyapunov certificate `f16LyapunovY` (`f16_openLoop_lyapunov_stable`, `f16_exists_isHInftyFeasible`, `f16_hInfty_closedLoop_guarantee`, `f16_exists_isH2Feasible`, `f16_h2_closedLoop_guarantee`), and `f16_not_negSemidef_hInftyLMIMatUnnegated`. |
| **Umbrella Export** | `Papers/arxiv-2403.01333.lean` | Re-exports `Preliminaries`, `TechnicalResults`, and `F16Application`. |

---

## Formalization Notes

Three mathematical/typographical discrepancies in the displayed statements of `arXiv:2403.01333v1` were identified, formally proved false as printed, and repaired in Lean 4 alongside their downstream consequences:

1. **Theorem 1 (`technical_results.tex:15-19`, `arXiv:2403.01333v1`) — Omitted minus signs on $(2,2)$ and $(3,3)$ diagonal LMI blocks**:
   - In the displayed statement of Theorem 1 (`technical_results.tex:17-18`), the $(2,2)$ and $(3,3)$ diagonal blocks of the LMI $\le 0$ are printed as $+\gamma\,\mathrm{blkdiag}(\boldsymbol{W}_d^{-2}, \mathrm{diag}(\boldsymbol{\kappa}_a))$ and $+\gamma\boldsymbol{I}$, omitting the minus signs present in the Bounded Real Lemma derivation (`technical_results.tex:55-57`, `85-86`) and companion MATLAB script (`matlab/F16New.m:86-88`).
   - With $+\gamma\boldsymbol{I}$ in the $(3,3)$ block, the un-negated inequality is infeasible whenever $\gamma > 0$ and $n_z$ is nonempty (and even at $\gamma = 0$ whenever $\boldsymbol{C}_z \neq \boldsymbol{0}$).
   - **Formal counterexamples**: `Papers.arxiv_2403_01333.not_negSemidef_hInftyLMIMatUnnegated_of_pos`, `Papers.arxiv_2403_01333.not_negSemidef_hInftyLMIMatUnnegated_of_C_z_ne_zero`, and `Papers.arxiv_2403_01333.f16_not_negSemidef_hInftyLMIMatUnnegated`.
   - **Sharp repair & downstream proofs**: `Papers.arxiv_2403_01333.hInftyLMIMat`, `Papers.arxiv_2403_01333.hInfty_performance_guarantee`, `Papers.arxiv_2403_01333.hInfty_strict_performance_guarantee`, `Papers.arxiv_2403_01333.f16_exists_isHInftyFeasible`, and `Papers.arxiv_2403_01333.f16_hInfty_closedLoop_guarantee`.

2. **Theorem 1 (`technical_results.tex:24`, `arXiv:2403.01333v1`) — Dimension subscript $\boldsymbol{Q} \in \mathbb{S}_+^{n_z}$ vs $\boldsymbol{Q} \in \mathbb{S}_+^{n_x}$**:
   - Line 24 of `technical_results.tex` writes $\boldsymbol{Q} \in \mathbb{S}_+^{n_z}$ in $\begin{bmatrix} \boldsymbol{Q} & \boldsymbol{V}^{\mathrm{T}} \\ \boldsymbol{V} & \boldsymbol{I} \end{bmatrix} \ge 0$, whereas $\boldsymbol{V} \in \mathbb{R}^{n_u \times n_x}$ requires $\boldsymbol{Q} \in \mathbb{S}_+^{n_x}$ for block conformability and the Schur complement $\boldsymbol{Q} - \boldsymbol{V}^{\mathrm{T}}\boldsymbol{V} \ge 0$ (`technical_results.tex:95-100`; in Section IV F-16, $n_x = 4 \neq 2 = n_z$), matching Theorem 2 (`technical_results.tex:128`) and `matlab/F16New.m:139`.
   - **Formalization**: `Papers.arxiv_2403_01333.actuatorGainLMIMat` and `Papers.arxiv_2403_01333.posSemidef_actuatorGainLMIMat_iff` type $\boldsymbol{Q} \in \mathbb{R}^{n_x \times n_x}$.

3. **Theorem 2 (`technical_results.tex:111,127,139`, `arXiv:2403.01333v1`) — Trace bound $\mathrm{tr}[\boldsymbol{Q}_1] \le \gamma$ bounds $\|\boldsymbol{G}\|_2^2 \le \gamma$, not $\|\boldsymbol{G}\|_2 \le \gamma$**:
   - Theorem 2 (`technical_results.tex:111,127`) states that $\mathrm{tr}[\boldsymbol{Q}_1] \le \gamma$ guarantees $\|\boldsymbol{G}\|_2 \le \gamma$ (while the proof at `technical_results.tex:139`, citing Feron et al. 1992, writes $\mathrm{tr}[\boldsymbol{M}_{21}\boldsymbol{X}^{-1}\boldsymbol{M}_{21}^{\mathrm{T}}] \le \gamma$). Because $\mathrm{tr}[\boldsymbol{M}_{21}\boldsymbol{P}_c\boldsymbol{M}_{21}^{\mathrm{T}}] = \|\boldsymbol{G}\|_2^2$, the LMI with $\mathrm{tr}[\boldsymbol{Q}_1] \le \gamma$ certifies $\|\boldsymbol{G}\|_2^2 \le \gamma$ (equivalently $\|\boldsymbol{G}\|_2 \le \sqrt{\gamma}$), which strictly exceeds $\gamma$ whenever $\gamma^2 < \|\boldsymbol{G}\|_2^2 \le \gamma$ for $0 < \gamma < 1$ (including $\gamma = 0.5$ used in Table 1).
   - **Formal counterexample**: `Papers.arxiv_2403_01333.h2_printed_norm_bound_counterexample` constructs an open-loop Hurwitz-stable $1 \times 1$ plant at $\gamma = 1/2$ satisfying `IsH2Feasible`, strict LMI feasibility, $\boldsymbol{Y}, \boldsymbol{Q}_1, \boldsymbol{Q}_2 > 0$, and $\boldsymbol{K} \neq \boldsymbol{0}$, with $\|\boldsymbol{G}\|_2^2 = 41/136 \le 1/2 = \gamma$ yet $\gamma^2 = 1/4 < 41/136$ and $\neg(\|\boldsymbol{G}\|_2 \le 1/2)$.
   - **Sharp repairs & downstream proofs**: `Papers.arxiv_2403_01333.h2_performance_guarantee` and `Papers.arxiv_2403_01333.h2_strict_performance_guarantee` establish $\|\boldsymbol{G}\|_2^2 \le \gamma$ (and $\|\boldsymbol{G}\|_2 \le \sqrt{\gamma}$) under $\mathrm{tr}[\boldsymbol{Q}_1] \le \gamma$ (applied to the F-16 model in `f16_h2_closedLoop_guarantee`), while `Papers.arxiv_2403_01333.h2_norm_performance_guarantee` establishes $\|\boldsymbol{G}\|_2 \le \gamma$ under the squared trace constraint $\mathrm{tr}[\boldsymbol{Q}_1] \le \gamma^2$ ($\gamma \ge 0$).

4. **Additional minor conventions**:
   - `technical_results.tex:23,127` write $\boldsymbol{\kappa} \in \mathbb{R}_+^{n_u}$ for $\boldsymbol{\kappa}_a \in \mathbb{R}_+^{n_u}$; `technical_results.tex:114` writes $\|\boldsymbol{\omega}_c\|_p$ while the proof (`technical_results.tex:151`) uses $\|\boldsymbol{\omega}_c\|_2$ (both are covered by `degradationObjectiveLp` and `degradationObjective`).
   - Theorems 1 and 2 (`technical_results.tex:11,111`) informally refer to the map from $[\boldsymbol{d}; \boldsymbol{w}_a] \to \boldsymbol{z}$ while the LMI proofs (`technical_results.tex:37-52,139`) operate on the normalized exogenous signals $[\bar{\boldsymbol{d}}; \bar{\boldsymbol{w}}_a] \to \boldsymbol{z}$ via $\boldsymbol{d} = \boldsymbol{W}_d\bar{\boldsymbol{d}}$ and $\boldsymbol{w}_a = \boldsymbol{W}_a\bar{\boldsymbol{w}}_a$ (`weightedClosedLoopB`, `closedLoopTransferMatrix`).
   - Figure 6 (`main.tex:122-126`, `\flab{trsp}`) depicts empirical time-domain simulation curves generated in MATLAB with stochastic Gaussian white noise (`matlab/paper_plots.m`); the deterministic F-16 state-space model, Table 1 benchmarks (Figs. 3–5), and closed-loop $\mathcal{H}_2/\mathcal{H}_\infty$ feasibility certificates are formalized in `F16Application.lean`.
