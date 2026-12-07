# Data-Driven Distributionally Robust System Level Synthesis (`arXiv:2405.18142v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, remarks, theorems, and extensions in *Data-Driven Distributionally Robust System Level Synthesis* by Francesco Micheli, Anastasios Tsiamis, and John Lygeros (`arXiv:2405.18142v1`).

## Formalization Notes

### 1. Regime threshold denominator in Equation (23) (`sections/SLS_distribution_shift.tex`, lines 102–103)

- **Source location**: `sections/SLS_distribution_shift.tex`, lines 99–105 (Equation (23)), immediately preceding Theorem 2:
  ```latex
  \kappa(\eta,N) := \left\{ \begin{array}{cc}
       \left(\frac{\log(\mathsf{c}_1/\eta)}{\mathsf{c}_2N}\right)^{\frac{1}{nT}} & \text{if } N \ge \frac{\log(\mathsf{c}_1/\eta)}{\mathsf{c}_2N}  \\
        \left(\frac{\log(\mathsf{c}_1/\eta)}{\mathsf{c}_2N}\right)^{\frac{1}{a}} & \text{if } N < \frac{\log(\mathsf{c}_1/\eta)}{\mathsf{c}_2N}
  \end{array}\right.
  ```
- **Observation**: Solving $c_1 \exp(-c_2 N \kappa^{n T}) = \eta$ for $\kappa \le 1$ in Lemma 3 requires $\frac{\log(c_1/\eta)}{c_2 N} \le 1$, i.e., $N \ge \frac{\log(c_1/\eta)}{c_2}$ (equivalently $1 \ge \frac{\log(c_1/\eta)}{c_2 N}$). The compiled display in Equation (23) includes an extra factor of $N$ in the denominator of the branch condition ($N \ge \frac{\log(c_1/\eta)}{c_2 N}$, i.e., $N^2 \ge \frac{\log(c_1/\eta)}{c_2}$). When $\frac{\log(c_1/\eta)}{c_2} \in (N, N^2]$, the literal condition selects the $(n T)$-th root branch instead of the $a$-th root branch even though $\frac{\log(c_1/\eta)}{c_2 N} > 1$.
- **Formal verification in Lean 4**:
  1. `Papers.arxiv_2405_18142.literalKappaConfidence_hypotheses_nonempty` (`Papers/arxiv_2405_18142/FiniteSample.lean`) exhibits a concrete 3-state LTI instance ($n = 3$, $m = 1$, $T = 1$, $n T = 3 > 2$, $a = 2$, $b = 1$, $\mathscr{E}_{a,b} = 2$) confirming joint non-vacuity of all hypotheses of Theorem 2.
  2. `Papers.arxiv_2405_18142.not_finiteSample_guarantees_of_literalKappaConfidence` (`Papers/arxiv_2405_18142/FiniteSample.lean`) proves that for *every* pair of positive constants $c_1, c_2 > 0$, choosing $N = \lceil M^3 \rceil$ and $\eta = c_1 \exp(-c_2 N^2) \in (0, 1)$ gives $\kappa_{\mathrm{lit}}(\eta, N) = N^{1/3}$ under the literal branch condition `Papers.arxiv_2405_18142.literalKappaConfidence`, whereas a two-point disturbance distribution satisfying Assumption 2 with $\mathscr{E}_{2,1} \le 2$ violates the out-of-sample cost guarantee $\mathbb{P}^N\{J(\tilde{\pi}) \le \hat{J}^{DR}(\tilde{\pi})\} \ge 1 - \eta$.
  3. Replacing the branch threshold by $\frac{\log(c_1/\eta)}{c_2} \le N$ in `Papers.arxiv_2405_18142.kappaConfidence` (matching `MeasureTheory.fournierGuillinCalibrationRadius`) restores exact inversion of Lemma 3 across both regimes; `Papers.arxiv_2405_18142.finiteSample_guarantees` (Theorem 2) and `Papers.arxiv_2405_18142.tractable_worst_case_reformulation` (Theorem 3) are proved in full using `kappaConfidence`.

## Source & Attribution

- **Title**: *Data-Driven Distributionally Robust System Level Synthesis*
- **Author(s)**: Francesco Micheli, Anastasios Tsiamis, John Lygeros
- **Copyright**: Copyright © 2024 Francesco Micheli, Anastasios Tsiamis, John Lygeros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18142 (`arXiv:2405.18142v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2405_18142.lean`: Umbrella module re-exporting all leaf modules under `namespace Papers.arxiv_2405_18142`.
- `Papers/arxiv_2405_18142/Defs.lean`: Sections I.B and II — $\ell_1$ trajectory spaces (`L1Space`), induced $\ell_1$ matrix operator norm (`Matrix.l1OpNorm`), finite-horizon LTI batch dynamics (`ltiDynamics_iff_batch`), nominal SLS achievability (`IsNominalSLSAchievable`, `slsAchievable_iff_matrix_eq`), model-mismatch operator $\Delta\mathcal{M}$ (`modelMismatchMatrix`), closed-loop resolvent $R_\Phi = (I + \Phi Z \Delta\mathcal{M})^{-1}$ (`slsResolvent`), Footnote 1 push-through identity (`slsResolvent_mul_slsResponse_eq`) and closed-loop trajectory realization (`closedLoopTrajectory_eq_slsResolvent`), 1-Wasserstein metric (`wassersteinDist1`), $\mathrm{CVaR}_{1-\beta}$ (`cvar1Sub`), reconstructed disturbances (`reconstructedDisturbance`), predictive empirical law $\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}}$ (`predictiveEmpiricalLaw`), empirical closed-loop law $\bar{\mathbb{P}}_\pi^{\mathcal{M}}$ (`empiricalClosedLoopLaw`), the SAA problem (`saaCost`, `IsSAAFeasible`), and DR Problem (17) (`wassersteinBall`, `drWorstCaseCost`, `IsDRFeasible`).
- `Papers/arxiv_2405_18142/DistributionShift.lean`: Section III (first half) and Appendices A–B — **Lemma 1** (`model_mismatch_bound`), **Remark 2** (`planned_sub_collected_eq_of_old_controller`), column-exclusion identity $Z Z^\top \delta = \delta$ (`blockDownshift_mul_transpose_mulVec_of_zero_init`), **Lemma 2** (`disturbance_uncertainty_bound`), Wasserstein triangle inequality (`wassersteinDist1_predictive_closedLoop_le_add`), and **Theorem 1** (`distribution_shift_bound`).
- `Papers/arxiv_2405_18142/FiniteSample.lean`: Section III (second half) — Assumption 2 (`lightTailMoment`, `hasFiniteMoment_one_of_lightTail`), **Lemma 3** (`fournier_guillin_disturbance_rate`), repaired Equation (23) confidence radius (`kappaConfidence`), counterexample and non-vacuity check on the literal Equation (23) threshold typo (`not_finiteSample_guarantees_of_literalKappaConfidence`, `literalKappaConfidence_hypotheses_nonempty`; see `## Formalization Notes`), and **Theorem 2** (`finiteSample_guarantees`).
- `Papers/arxiv_2405_18142/TractableReformulation.lean`: Section IV, Appendices C–D, and Section VI — $\ell_1$ model-mismatch and Neumann/resolvent norm bounds (`modelMismatchMatrix_l1OpNorm_le`, `slsResolvent_l1OpNorm_le`), **Lemma 4** (`small_gain_bound`), piecewise-affine dual worst-case expectation identities (`drWorstCaseCost_piecewiseAffine_eq`, `drWorstCaseCost_posPart_piecewiseAffine_eq`), doubly robust LP Problem (26) (`doublyRobustObj`, `IsDoublyRobustFeasible`, `doublyRobustOptimalValue`), conservative DR inner-approximation (`isDRFeasible_and_cost_le_of_doublyRobustFeasible`), **Theorem 3** (`tractable_worst_case_reformulation`), and Section VI concrete matrix mismatch norms (`sectionVI_example_modelMismatch_norms`).
- `Papers/arxiv_2405_18142/Extensions.lean`: Section V — Subsection V-A arbitrary dataset initial conditions (`initConditionShift`, `arbitraryInitPredictedTrajectory`, `arbitraryInitPredictiveEmpiricalLaw`, `arbitraryInitEmpiricalClosedLoopLaw`, `shiftedTrueEmpiricalDisturbanceLaw`, `arbitraryInit_model_mismatch_bound`, `arbitraryInit_disturbance_uncertainty_bound`, `arbitraryInit_distribution_shift_bound`, and **Lemma 5** `small_gain_arbitrary_init`) and Subsection V-B causal affine SLS reductions (`affine_feedback_eq_linear_of_init_ne_zero` and `augmented_linear_sls_realizes_affine_feedback`).

## Correspondence Table (Source TeX ↔ Lean 4)

| Paper item (`arXiv:2405.18142`) | Lean declaration(s) (`Papers.arxiv_2405_18142`) |
| --- | --- |
| Section I.B, Eq. (1): $\ell_1$ vector & induced matrix norms, CVaR, $d_W$ (`main.tex:128–157`) | `L1Space`, `Matrix.l1OpNorm`, `cvar1Sub`, `wassersteinDist1` |
| Section II: LTI dynamics, batch matrices, causal SLS parametrization (`SLS_fomulation.tex:5–59`) | `ltiDynamics_iff_batch`, `IsNominalSLSAchievable`, `slsAchievable_iff_matrix_eq` |
| Section II & Footnote 1: $\Delta\mathcal{M}$, resolvent $R_\Phi$, push-through identity (`SLS_fomulation.tex:94–154`) | `modelMismatchMatrix`, `slsResolvent`, `slsResolvent_mul_slsResponse_eq`, `closedLoopTrajectory_eq_slsResolvent` |
| Section II (through DR Problem (17)), Assumption 1, Remark 1: reconstructed disturbances, predictive empirical law, SAA & DR problems (`SLS_fomulation.tex:160–239`) | `reconstructedDisturbance`, `predictiveEmpiricalLaw`, `saaCost`, `IsSAAFeasible`, `wassersteinBall`, `drWorstCaseCost`, `IsDRFeasible` |
| Assumption 2 (`SLS_fomulation.tex:241–244`) | `lightTailMoment`, `hasFiniteMoment_one_of_lightTail` |
| Section III, **Theorem 1** (`SLS_distribution_shift.tex:15–42`) | `empiricalClosedLoopLaw`, `wassersteinDist1_predictive_closedLoop_le_add`, `distribution_shift_bound` |
| **Remark 2** (`SLS_distribution_shift.tex:47–55`) | `planned_sub_collected_eq_of_old_controller` |
| **Lemma 1** (`SLS_distribution_shift.tex:61–69`, `appendix.tex:2–22`) | `predicted_sub_empiricalClosedLoop_eq`, `model_mismatch_bound` |
| **Lemma 2** (`SLS_distribution_shift.tex:71–76`, `appendix.tex:25–38`) | `blockDownshift_mul_transpose_mulVec_of_zero_init`, `disturbance_uncertainty_bound` |
| **Lemma 3** (`SLS_distribution_shift.tex:81–90`) | `fournier_guillin_disturbance_rate` |
| Eq. (23) (`SLS_distribution_shift.tex:99–105`) | `kappaConfidence`, `literalKappaConfidence`, `not_finiteSample_guarantees_of_literalKappaConfidence`, `literalKappaConfidence_hypotheses_nonempty` |
| **Theorem 2** (`SLS_distribution_shift.tex:93–123`) | `closedLoopLaw_mem_wassersteinBall_and_guarantees_of_le`, `finiteSample_guarantees` |
| Section IV, **Lemma 4** (`SLS_tractable_ref.tex:15–23`, `appendix.tex:40–70`) | `slsResolvent_l1OpNorm_le`, `smallGainRadius`, `shiftRadius_le_smallGainRadius`, `small_gain_bound` |
| LP Problem (26), **Theorem 3** (`SLS_tractable_ref.tex:28–50`, `appendix.tex:72–116`) | `drWorstCaseCost_piecewiseAffine_eq`, `drWorstCaseCost_posPart_piecewiseAffine_eq`, `doublyRobustObj`, `IsDoublyRobustFeasible`, `doublyRobustOptimalValue`, `isDRFeasible_and_cost_le_of_doublyRobustFeasible`, `tractable_worst_case_reformulation` |
| Section V-A & **Lemma 5** (`extensions_section.tex:2–55`) | `initConditionShift`, `arbitraryInitPredictedTrajectory`, `arbitraryInit_model_mismatch_bound`, `arbitraryInit_disturbance_uncertainty_bound`, `arbitraryInit_distribution_shift_bound`, `small_gain_arbitrary_init` |
| Section V-B: Affine SLS formulation (`extensions_section.tex:57–61`) | `affine_feedback_eq_linear_of_init_ne_zero`, `augmented_linear_sls_realizes_affine_feedback` |
| Section VI: Numerical example (`simulations.tex:4–49`) | `sectionVI_example_modelMismatch_norms` (Monte Carlo simulation plots in Figs. 1–3 and prose discussion in Section VII have no additional theorem claims) |
