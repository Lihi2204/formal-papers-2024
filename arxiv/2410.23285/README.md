# Formalization of `arXiv:2410.23285v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gen Li and Changxiao Cai, *"Provable Acceleration for Diffusion Models under Minimal Assumptions"* (`arXiv:2410.23285v3`).

## Source & Attribution

- **Title**: *Provable Acceleration for Diffusion Models under Minimal Assumptions*
- **Author(s)**: Gen Li, Changxiao Cai
- **Copyright**: Copyright © 2024 Gen Li, Changxiao Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.23285 (`arXiv:2410.23285v3`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of `arXiv:2410.23285v3`, the following minor discrepancies in compiled source statements and proof derivations were identified, verified via explicit counterexamples on genuine probability measures on `EuclideanSpace ℝ (Fin d)`, and repaired while keeping the main convergence theorem intact:

1. **Missing polynomial lower bound on $\tau$ in `lem:bound_cond` (`proof-lemma-disc.tex:345-362`, `eq:bound_cond`, `eq:bound_cond_score_fn`, `lem:x-tau-pdf-lb`) and `eq:u1-l2norm-high-prob-ub` (`proof-lemma-disc.tex:219-223`):**
   Literal `lem:bound_cond` and `eq:u1-l2norm-high-prob-ub` require only $-\log p_{\widetilde{X}_\tau}(x^\star_\tau) \le \theta d \log T$ with $\tau \in (0, 1)$, without a polynomial lower bound $\tau \ge T^{-c}$. For $P_0 = \delta_0$ (`Measure.dirac 0`) and sufficiently small $\tau \in (0, 1)$, $-\log p_{\widetilde{X}_\tau}(x^\star_\tau) = 0$ holds while the posterior moment, score norm, and first derivative norm violate any constant multiple of the claimed bounds (`counterexample_lem_bound_cond_literal` and `counterexample_u1_l2norm_high_prob_literal` in `Counterexamples.lean`). Along the paper's learning-rate schedule, $\tau \ge \tau_{t-1} \ge T^{-(2C_1+2)}$ always holds (`tau_rpow_lb`, `tauMid_rpow_lb`), and the repaired statements (`lemma_bound_cond`, `lemma_u1_u2_l2norm` in `MainTheorem.lean`) include `(T : ℝ) ^ (-c) ≤ τ`.

2. **Reversed logarithm inequality in `eq:KL-step-T` step `(iii)` (`proof-lemma-learning-rate.tex:56-59`):**
   In the proof of `lemma:mixing` (`analysis.tex:43-50`), step `(iii)` invokes $\log(1 - x) \ge -x$ for $x \in [0, 1/2]$ to claim $\mathsf{KL}(p_{X_T} \parallel p_{Y_T}) \le \frac{1}{2} \overline{\alpha}_T \mathbb{E}[\|X_0\|_2^2]$. In reality, $\log(1 - x) < -x$ for every $x \in (0, 1)$ (`exists_log_one_sub_lt_neg`), and on $P_0 = \delta_0$ the right-hand side vanishes while $\mathsf{KL}(p_{X_T} \parallel p_{Y_T}) > 0$ (`counterexample_klDiv_step_T_literal` in `Counterexamples.lean`). Using $-\log(1 - x) - x \le x^2$ on $[0, 1/2]$ (`neg_log_one_sub_sub_le_sq`), `klDiv_forwardLaw_top_le` (`TailAndCondBounds.lean`) and `klDiv_forwardLaw_top_le_main` (`MainResults.lean`) prove the sharp bound $\frac{1}{2} \overline{\alpha}_T \mathbb{E}[\|X_0\|_2^2] + \frac{d}{2} \overline{\alpha}_T^2$, preserving the $T^{-20}$ / $d^5 \log^{10} T / T^4$ terminal estimate.

3. **Inconsistency between `eq:Y-star-defn-1` (`analysis.tex:73-74`) and `eq:Y-t-1-alt` (`proof-lemma-disc.tex:140`):**
   The definition of $Y_{t-1}^\star$ in `analysis.tex:73-74` omits an extra factor of $\alpha_t$ multiplying the typical-set correction term, whereas `proof-lemma-disc.tex:140` states $Y_{t-1}^\star = \sqrt{(1 - \tau_t)/(1 - \tau_{t-1})}\,\varphi_t^{\mathrm{acc}}(X_t)$ (which holds only with that extra $\alpha_t$ factor). For $P_0 = \mathcal{N}(0, I_d)$ at a typical-set point $x \in \mathcal{E}_t$, the two expressions differ by $\frac{3}{2}(1 - \alpha_t)^3 x \neq 0$ (`counterexample_Y_t_1_alt_literal` in `Counterexamples.lean`). The formalization defines `yStar` (`DiscretizationMap.lean`) faithfully to `eq:Y-star-defn-1` and bridges the $O((1 - \alpha_t)^3)$ discrepancy via `yStar_sub_rescaled_varphiAcc` to prove both `lemma_outlier_psi_dist` and `integral_discretizationMap_sub_yStar_sq_le` (`OutlierDistBound.lean`).

4. **Missing $+2 g_1^2 h_0$ term in `eq:u2-expression` (`proof-lemma-score-derivative.tex:150-152`):**
   Expanding $1 / (1 + g_1 \delta + \frac{1}{2} g_2 \delta^2 + o(\delta^2))$ omits $+2 g_1^2 h_0$ in the $\delta^2$ numerator coefficient $h_2 - 2 g_1 h_1 - g_2 h_0 + 2 g_1^2 h_0$. `ScoreFlowExpr.lean` uses the exact second-derivative expression in `u2Expr`.

5. **Index typo in `proof-lemma.tex:244,288` (`lem:random`):**
   Printed with $s_t^\star$ and $J_t$ instead of $s_{t-1}^\star$ and $J_{t-1}$ inside the midpoint Taylor remainder term; `RandomPerturbation.lean` uses `tildeScore` and `tildeJacobian` evaluated at `tauMid` ($\tau_t^{\mathrm{mid}}$).

6. **Divergent $k \to \infty$ limit in `proof-lemma.tex:591-604` (`lem:estimation`):**
   Taking $k \to \infty$ in Hölder's inequality fails because the constant $C_{2k}$ in the $2k$-th score moment bound grows with $k$; `EstimationBounds.lean` establishes `lemma_estimation_part2` using the finite exponent $k = \max(2, \lceil \log T \rceil_+)$.

7. **Schedule well-posedness and small-$T$ KL divergence in `thm:main` (`results.tex:86-95`, `analysis.tex:55-57`, `proof-lemma-learning-rate.tex:25,33,47`):**
   Although `analysis.tex:55-57` states that `thm:main` (`eq:TV-main`) holds even for small $T \le T_0$, for $T = 2, d = 1$ and any constants $C_R \ge 0$, $C_0 \ge C_R + 20$, $C_1 \ge 8 C_0 + 8$, $C_{\mathrm{clip}} > 0$, one has $C_1 \log 2 / 2 > 1/2$, $\alpha_2 < 1/2$, and $\sigma_2^2 = \alpha_2 - (3 - 2\alpha_2)^{-1} < 0$; hence the sampler step collapses into a bounded ball while $p_{X_1}$ has full support, giving $\mathsf{KL}(p_{X_1} \parallel p_{Y_1}) = \infty$ (`counterexample_thm_main_kl_small_T` in `MainResults.lean`). Under the sharp schedule condition $C_1 \log T / T \le 1/2$ from `proof-lemma-learning-rate.tex:25,33,47` (ensuring $\overline{\alpha}_t \in (0, 1)$, $\alpha_t \in (1/2, 1)$, and $\sigma_t^2 > 0$), `theorem_main_of_schedule` and the KL branch of `theorem_main` establish the full KL divergence bound for all $d \ge 0$, while `theorem_main_tv` and the TV conclusion of `theorem_main` hold unconditionally for all $d \ge 0$ and $T \ge 2$.

## Module & Statement Map

| Source item / section | Location | Lean module(s) & key declarations |
|---|---|---|
| Learning rate schedule (`eq:learning-rate`, `def:clip`, `eq:forward`) | `results.tex:15-62`, `problem.tex:13-29` | `Schedule.lean`: `alphaBar`, `alpha`, `sigmaSq`, `tau`, `tauMid`, `tauPrev`, `clip`, `forwardLaw`, `tildeLaw`, `forwardLaw_eq_tildeLaw` |
| Gaussian smoothing & posterior | `problem.tex:55-63` | `GaussianSmoothing.lean`: `tildeDensity`, `postWeight`, `posterior`; `ScoreDerivatives.lean`: `tildeScore`, `tildeJacobian`, `tildeJ` |
| Score function `def-score` | `problem.tex:55-63` | `MainTheorem.lean`: `scoreStar`, `scoreStar_def`, `scoreStar_eq_fderiv_log_tildeDensity` |
| Probability flow ODE & invariance | `problem.tex:68-73`, `proof-lemma-disc.tex` | `ProbabilityFlowODE.lean`: `probFlowHeat`, `probFlow`; `ProbabilityFlowInvariance.lean`: `tildeLaw_map_probFlow`; `ProbabilityFlowJacobian.lean`: `tildeDensity_comp_probFlow_mul_abs_det` |
| Assumptions `assu:score-error`, `assu:distribution`, typical set & terminal KL | `problem.tex:86-102`, `analysis.tex:43-50,79` | `TailAndCondBounds.lean`: `MomentAssumption`, `ScoreAssumption`, `typicalSet`, `prob_not_mem_typicalSet_le`, `klDiv_forwardLaw_top_le` |
| Conditional density & Jacobian bounds | `proof-lemma-disc.tex:345-362` | `CondDensityBounds.lean`: `neg_log_tildeDensity_probFlow_schedule_le`, `opNorm_tildeJacobian_le_of_neg_log_density` |
| Score flow derivatives & `lemma:u1-u2-l2norm` | `proof-lemma-disc.tex:208-225`, `proof-lemma-score-derivative.tex` | `ScoreFlowExpr.lean`, `ScoreFlowCalc.lean`, `ScoreFlowU1Bounds.lean`, `ScoreFlowU2Bounds.lean`; `MainTheorem.lean`: `lemma_u1_u2_l2norm` |
| `lemma:step-size` & Early-stopping remark | `analysis.tex:16-30`, `results.tex:76-81` | `MainTheorem.lean`: `lemma_step_size`, `early_stopping_noise_pos` |
| `lemma:x-star-x0-dist-l2norm`, `lem:bound_cond` | `proof-lemma-disc.tex:281-362` | `MainTheorem.lean`: `lemma_x_star_x0_dist_l2norm`, `lemma_bound_cond` |
| `lem:discretization` (`eq:phi=d=X-t-1`) | `analysis.tex:89-95`, `proof-lemma-disc.tex:5-74` | `DiscretizationMap.lean`: `varphiStar`, `discretizationMap`, `psiMap`, `yStar`, `varphiAcc`, `lemma_discretization` |
| `lem:outlier` (`eq:psi-Y-star-dist`, `eq:E-subset-Psi`, `eq:psi-E-c-ub`) & sharpness | `analysis.tex:216-231`, `proof-lemma-disc.tex:76-83` | `JacobianDensityRatio.lean`, `OutlierDistBound.lean`, `DiscretizationMap.lean`; `MainTheorem.lean`: `lemma_outlier`; `OutlierCounterexample.lean`: `sharpness_psi_Y_star_dist` |
| `[li2024sharp, Lemma 4]` & `lem:TV-crude` | `analysis.tex:241-284`, `proof-lemma.tex:3-160` | `PosteriorComparison.lean`, `MidpointFlowBounds.lean`, `MidpointTvBound.lean` (`probTvDist_yStarMid_le`), `TvCrude.lean` (`samplerMid`, `samplerFinal`, `samplerStepKernel`, `samplerLaw`, `setF`, `eventBt`), `MainTheorem.lean` (`lemma_TV_crude`) |
| `lemma:2-order-approx-error`, `lem:random` (`eq:lemma-random-claim`) | `analysis.tex:286-294`, `proof-lemma.tex:164-519` | `JacobianComparison.lean`, `RandomPerturbation.lean` (`lemma_random`), `MainTheorem.lean` (`lemma_2_order_approx_error`) |
| `lem:estimation` (`eq:score-error-1`, `eq:score-error-2`) | `proof-lemma.tex:188-203,524-616` | `EstimationBounds.lean` (`lemma_estimation_part1`, `lemma_estimation_part2`), `MainTheorem.lean` (`lemma_estimation`) |
| Pathwise KL & `eq:cond-KL-ub` | `analysis.tex:103-195,317-322` | `AuxProcessKL.lean` (`auxStepKernel`, `auxLaw`, `klDiv_forwardLaw_one_samplerLaw_one_le`, `lintegral_klDiv_step_le`), `MainTheorem.lean` (`cond_klDiv_step_fine_and_coarse`, `cond_klDiv_step_le`) |
| `thm:main` (`eq:TV-main`), non-vacuity & small-$T$ KL disproof | `results.tex:86-95`, `analysis.tex:55-57,324-333` | `MainResults.lean`: `theorem_main_of_schedule`, `theorem_main_tv`, `theorem_main`, `theorem_main_nonvacuity`, `counterexample_thm_main_kl_small_T` |
| Literal-statement counterexamples | `proof-lemma-disc.tex`, `proof-lemma-learning-rate.tex` | `Counterexamples.lean`: `counterexample_lem_bound_cond_literal`, `counterexample_u1_l2norm_high_prob_literal`, `counterexample_klDiv_step_T_literal`, `counterexample_Y_t_1_alt_literal` |
