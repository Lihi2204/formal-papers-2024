# Online Allocation of Throughput-Constrained Resources Using Proxy Assignments

Lean 4 formalization of Chamsi Hssaine, Huseyin Topaloglu, and Garrett van Ryzin, *Online Allocation of Throughput-Constrained Resources Using Proxy Assignments* (`arXiv:2412.12321`).

## Formalization Notes

**Source**: Chamsi Hssaine, Huseyin Topaloglu, Garrett van Ryzin, *Online Allocation of Throughput-Constrained Resources Using Proxy Assignments*, `arXiv:2412.12321`.

No compiled mathematical statement in `arXiv:2412.12321` is formally refuted, while the formalization records two minor technical clarifications in the source archive:

1. **Algorithm 1 (`alg:bad-example`) persistent idealized-target claim (`parts/challenges.tex:119`, Footnote 5)**:
   In the proof of Proposition 2, Footnote 5 asserts that for sufficiently large constant $\delta > 0$ and any stepsize $\eta = O(1)$, there exists a constant $t_0$ beyond which the Algorithm 1 auxiliary iterates satisfy $a^t_1 = \rho_1 = 0$ and $a^t_2 = \rho_2 = 1/2$ for all $t > t_0$. In fact, when $\rho_1 = 0$, $\rho_2 = 1/2$, $\eta = 1$, and $\mu^1 = 0$, persistence of $(a^t_1, a^t_2) = (0, 1/2)$ over an epoch-1 window of length greater than $6\delta + 2$ forces $\mu^{t+1}_2 - \mu^{t+1}_1$ to drift monotonically by $+1/2$ per step while the minimizing optimality conditions keep $\mu^t_1 \le 0$ and $\mu^t_1, \mu^t_2 \in [-\delta, \delta]$, yielding a contradiction (`Papers.arxiv_2412_12321.footnote5_counterexample` in `Papers/arxiv_2412_12321/Challenges.lean`). Proposition 2 itself remains true and is proved unconditionally for arbitrary Algorithm 1 trajectories in `Papers.arxiv_2412_12321.prop_bad_example` and `Papers.arxiv_2412_12321.prop_bad_example_linear` by tracking the boundary-hitting case in which $\mu^t$ leaves $(-\delta, \delta)$ before $t = T/2$.

2. **Per-period nonstationary reduction domain (`parts/apx_nonstationary.tex:93–103`, `prop:reduc-2`)**:
   In Appendix B.2, the rescaled deviation cost $\widetilde{g}_{ki}(a) = \frac{1}{l_{\le k}}\cdot\frac{k+1}{K}g_{ki}\left(\frac{l_{\le k}}{(k+1)/K}a\right)$ (written in $1$-indexed notation in the source with $k/K$ for $k \in [K]$) evaluates $g_{ki}$ at $\frac{l_{\le k}}{(k+1)/K}a$, and sets the rescaled target to $\widetilde{\rho}_{ki} = \frac{(k+1)/K}{l_{\le k}}\rho_{ki}$. Under the paper's standing assumptions on $[0, 1]$ alone, two boundary cases can fail when $l_{\le k} \neq (k+1)/K$: (i) when $l_{\le k} < (k+1)/K$ and $\rho_{ki} > \frac{l_{\le k}}{(k+1)/K}$, the rescaled target leaves $[0, 1]$ and $\widetilde{g}_{ki}$ need not vanish anywhere on $[0, 1]$ (`Papers.arxiv_2412_12321.prop_reduc2_target_domain_counterexample`); and (ii) when $l_{\le k} > (k+1)/K$, $\widetilde{g}_{ki}(a)$ evaluates $g_{ki}$ at $\frac{l_{\le k}}{(k+1)/K}a > 1$ outside $[0, 1]$, where convexity, nonnegativity, and Lipschitz regularity on $[0, 1]$ do not prevent negative values (`Papers.arxiv_2412_12321.prop_reduc2_eval_domain_counterexample`). Accordingly, the Lean formalization proves the algebraic identity `Papers.arxiv_2412_12321.prop_reduc_2` unconditionally, constructs the reduced `AllocationInstance` (`Papers.arxiv_2412_12321.perPeriodToPerArrivalInstance`) under the explicit domain guards $g_{ki}$ nonnegative, convex, and $L$-Lipschitz on $[0, \max(1, \frac{l_{\le k}}{(k+1)/K})]$ and $\rho_{ki} \in [0, \frac{l_{\le k}}{(k+1)/K}]$, and establishes the resulting `O(K_new ^ (5 / 2) * √T)` expected regret bound in `Papers.arxiv_2412_12321.cor_reduc_2`.

## Source & Attribution

- **Title**: *Online Allocation of Throughput-Constrained Resources Using Proxy Assignments*
- **Author(s)**: Chamsi Hssaine, Huseyin Topaloglu, Garrett van Ryzin
- **Copyright**: Copyright © 2025 Chamsi Hssaine, Huseyin Topaloglu, Garrett van Ryzin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.12321 (`arXiv:2412.12321`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem in this formalization is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). In particular, Lemma 4 (`lem:balseiro-bound`) and Theorem 1 (`thm:regret`) are proved directly from first principles without importing external axioms.
- **Mathematical coverage**: All definitions, examples, algorithms, lemmas, propositions, theorems, and corollaries in Sections 2–4 and Appendices A–B are formalized inside `namespace Papers.arxiv_2412_12321`, together with the myopic benchmark specification (`alg:benchmark` and target equations `eq:myopic`, `eq:smart-myopic`) from Section 5.1 / Appendix C.1.
- **Empirical / computational exclusion**: Sections 5.1–5.2 (`sec:synth`, `sec:real`) and Appendices C.2–C.3 (`apx:mle`, `apx:clt2`) present synthetic numerical tables/plots, warehouse case-breaking dataset studies, and maximum likelihood estimation (MLE) experiments rather than mathematical theorems; those empirical scripts and experimental plots are not formalized.
- **Indexing convention**: Periods `t : Fin T` and epochs `k : Fin K` (for `K ∣ T`) are `0`-indexed, corresponding to `1`-indexed period `t.1 + 1` and epoch `k.1 + 1` in the source manuscript.
- **Technical clarifications**: Two minor technical clarifications in the source proof/statement details (Algorithm 1 Footnote 5 persistence and Appendix B.2 `prop:reduc-2` domain bounds) are documented alongside compiling Lean counterexamples in `## Formalization Notes`.

## Module Structure & Source Correspondence

- **`Papers/arxiv_2412_12321.lean`**: Root entry module re-exporting all formalization submodules.
- **`Papers/arxiv_2412_12321/Model.lean`** — Section 2 (`sec:model`, `parts/preliminaries.tex`):
  - Problem instances `AllocationInstance` (assignment costs, allowed sets, cumulative targets `ρ_{ki} ∈ [0, 1]`, convex `L`-Lipschitz deviation penalties `g_{ki}`), online cost `totalCost`, hindsight offline optimum `offlineOpt` (`exists_isMinOn_offlineOpt`), and `regret`.
  - Stationary i.i.d. arrival setup `IsIIDArrivals` and `arrivalProductMeasure` (built on `TauCeti.Probability.categoricalMeasure` and `Measure.pi`).
  - Section 2 examples and remarks: `noPenaltyInstance`, `overagePenaltyInstance`, `absPenaltyInstance`, `sqPenaltyInstance`, and `positive_cost_assignment_optimal_witness`.
- **`Papers/arxiv_2412_12321/Challenges.lean`** — Section 3 (`parts/challenges.tex`), Appendix A (`parts/single_epoch_alg.tex`), and Section 5 / Appendix C.1 (`parts/experiments.tex`, `parts/apx_exper.tex`):
  - Myopic offline benchmark `myopicOfflineOpt` and vanishing-regret criterion `HasMyopicVanishingRegret`; Proposition 1 (`prop_myopic_is_bad`).
  - Algorithm 1 (`IsNaivePrimalDualTraj`, `exists_naivePrimalDualTraj`), Proposition 2 (`prop_bad_example`, `prop_bad_example_linear`), and compiling Footnote 5 counterexample (`footnote5_counterexample`).
  - Algorithm 3 (`IsSingleEpochDualGDTraj`, `singleEpoch_eq_epoch0`) and myopic benchmarks (`myopicEpochTarget`, `smartMyopicEpochTarget`, `IsMyopicBenchmarkTraj`).
- **`Papers/arxiv_2412_12321/ProxyDecomposition.lean`** — Section 4 (`parts/main-result.tex` & `parts/{proxy-to-actual-tikz,actual-to-proxy-tikz}.tex`):
  - Algorithm 2 (`ProxyDualTraj`, `IsProxyDualTraj`, `canonicalProxyDualTraj`, `isProxyDualTraj_canonicalProxyDualTraj`).
  - Feedback dependency theorems (`feedback_proxy_to_actual`, `feedback_actual_to_proxy`) matching the TikZ dependency diagrams.
  - Proxy online/offline objectives (`proxyOnlineCost`, `proxyOfflineOpt`, `proxyRegret`), Proposition 3 (`alg_costs_to_proxy_costs`), Lemma 1 (`unimplemented_costs_to_proxy_offline`), multinomial variance and Jensen expectation bridge (`integral_abs_epochArrivalCount_sub_mean_le`, `integral_abs_epochArrivalCount_sub_le`), Lemma 2 (`alg_costs_vs_proxy_regret`), and Lemma 3 (`proxy_cost_epoch_1`).
- **`Papers/arxiv_2412_12321/ProxyRegret.lean`** — Section 4 Lemma 4 (`lem:balseiro-bound`, `parts/main-result.tex`):
  - Direct subgradient existence for convex `L`-Lipschitz functions on `[0, 1]` (`exists_subgradient_Icc_of_convexOn_lipschitzOnWith`, `exists_subgradient_epochAuxReg`), weak duality (`sum_proxyDualSingle_le_epochProxyOfflineOpt`), OGD telescoping (`epochProxyOnlineCost_sub_sum_dual_le_init`), causal arrival independence (`integral_proxyDualSingle_step_le`), and single-epoch proxy regret bounds (`expected_epochProxyRegret_le`, `expected_epochProxyRegret_isBigO`).
- **`Papers/arxiv_2412_12321/MainTheorem.lean`** — Section 4 Theorem 1 (`thm:regret`, `parts/main-result.tex`):
  - Epoch-slice bridge (`epochSliceMu`, `isEpochProxyOGDTraj_canonical`, `proxyOnlineCost_eq_epochProxyOnlineCost`, `proxyOfflineOpt_eq_epochProxyOfflineOpt`).
  - Explicit finite-sample expected regret bound (`thm_regret_bound`) and asymptotic `O(K ^ (5 / 2) * √T)` bound for `η = Θ(√(K / T))` (`thm_regret`).
  - Non-degenerate `K = 2, n = 2, m = 2` joint non-vacuity witness (`exampleMultiEpochInstance`, `thm_regret_nonvacuity_example`).
- **`Papers/arxiv_2412_12321/Nonstationary.lean`** — Appendix B (`apx:nonstationary`, `parts/apx_nonstationary.tex`):
  - Nonstationary per-arrival formulation (`nonstationaryPerArrivalTotalCost`, `nonstationaryPerArrivalOfflineOpt`, `nonstationaryPerArrivalRegret`) and stationary sub-epoch embedding (`perArrivalEpochMap`, `perArrivalToStationaryInstance`).
  - Examples 4–5 (`exampleNonstationarySchedule`, `exampleNonstationaryDevCost`), Proposition 4 (`prop_reduc_1`), offline benchmark equivalence (`nonstationaryPerArrivalOfflineOpt_eq_offlineOpt`), and Corollary 1 (`cor_reduc_1`).
  - Per-period reduction (`perPeriodTotalCost`, `perPeriodRescaledDevCost`), Proposition 5 (`prop_reduc_2`), domain-guarded `AllocationInstance` (`perPeriodToPerArrivalInstance`), Corollary 2 (`cor_reduc_2`), and compiling domain counterexamples (`prop_reduc2_target_domain_counterexample`, `prop_reduc2_eval_domain_counterexample`).

## Build

```bash
lake build
```
