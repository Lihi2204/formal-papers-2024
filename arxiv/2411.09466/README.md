# Universal Nonmonotone Line Search Method for Nonconvex Multiobjective Optimization (`arXiv:2411.09466`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 5, logarithmic cooling schedule $\tau_k = 1 / \ln(k + 1)$ (`arXiv:2411.09466`, 2024-11-14, lines 757, 824, 863)**: Step 0 of Algorithm 2 (line 757) specifies $\{\tau_k\}_{k \ge 0} \subset \mathbb{R}_{++}$ (strictly positive for every $k \ge 0$), while line 824 (and solver N2 on line 863) uses $\tau_k = 1 / \ln(k + 1)$. At $k = 0$, $\ln(0 + 1) = 0$, so $1 / \ln(k + 1)$ is undefined over $\mathbb{R}$ and fails strict positivity (`Papers.arxiv_2411_09466.tau_log_add_one_not_pos` and the division-free disproof `Papers.arxiv_2411_09466.not_exists_tau_mul_log_add_one` in `Papers/arxiv_2411_09466/MetropolisMethod.lean`). Shifting to `tauLogAddTwo k = 1 / Real.log ((k : ℝ) + 2)` yields $\tau_k > 0$ for all $k \ge 0$ (`tauLogAddTwo_pos`) and $\tau_k \to 0$ (`tendsto_tauLogAddTwo_zero`), and the Section 5 decay and complexity bounds (`steps_bound_gamma_pos` and `exists_eps_critical_gamma_pos` for $\gamma > 0$, `steps_bound_of_one_lt_gamma` and `exists_eps_critical_of_one_lt_gamma` for $\gamma > 1$) hold verbatim under $\tau_k \le 1 / \ln(k + 2)$.

(Minor typographical remarks in `arXiv:2411.09466`, 2024-11-14 that do not invalidate any theorem statement:
- In the footnote to Remark 3.1 (line 351), the preprint prints $|\xi(x_k)| = \|s(x_k)\| / 2$, whereas eq. (8) gives $\|s(x_k)\|^2 = 2(-\xi(x_k))$, i.e., $|\xi(x_k)| = \|s(x_k)\|^2 / 2$; using the exact identity (8), the Remark 3.1 direction bounds (9)–(10) (`\label{eq:3.1}`–`\label{eq:3.2}`) hold verbatim.
- In the proof of Lemma 3.4, eq. (23) writes $[\nu_{k,\ell}]_i$ where $[\nu_{k,\hat{\ell}_k - 1}]_i$ is dropped using $\nu \ge 0$ in the subsequent step, and eq. (24) prints $(\beta^{\hat{\ell}_k}-1)$ instead of $(\beta^{\hat{\ell}_k - 1})$, which is immediately corrected in the next displayed inequality.
- In Section 4 (line 674), the proof of the Zhang–Hager normalization writes $\prod_{i=0}^{j} \eta_{k-j}$ where the index is $r \in \{0, \dots, j\}$ in $\prod_{r=0}^{j} \eta_{k-r}$ (`zhangHagerQ_eq_one_add_sum_prod`).)

## Source & Attribution

- **Title**: *Universal nonmonotone line search method for nonconvex multiobjective optimization problems with convex constraints*
- **Author(s)**: Maria Eduarda Pinheiro, Geovani Nunes Grapiglia
- **Copyright**: Copyright © 2024 Maria Eduarda Pinheiro, Geovani Nunes Grapiglia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09466 (`arXiv:2411.09466v1`, 2024-11-14); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results in **Sections 2–5** and the evaluation-metric definitions of **Section 6** of Pinheiro–Grapiglia (`arXiv:2411.09466`, 2024-11-14) are formalized completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorry`s, zero `admit`s, zero custom axioms, and zero imported megatheorems.

- **Section 2** (Definitions 2.1, 2.3, 2.6; Lemmas 2.2, 2.5; Remark 2.4; eqs. (1)–(8)): formalized in `Papers/arxiv_2411_09466/ConstrainedCriticality.lean`.
- **Section 3** (Algorithm 1, Assumptions A1–A3, Remarks 3.1, 3.2 & 3.5, Lemmas 3.3–3.4, Theorem 3.6, Corollary 3.7; eqs. (9)–(34)): formalized in `Papers/arxiv_2411_09466/Algorithm.lean` and `Papers/arxiv_2411_09466/QuasiNewton.lean`.
- **Section 4** (Particular cases: monotone choice, recursive rule, Lemma 4.1, Zhang–Hager, Fazzio–Schuverdt, Mita–Fukuda–Yamashita, Grippo term; eqs. (35)–(42)): formalized in `Papers/arxiv_2411_09466/ParticularCases.lean`.
- **Sections 5–6** (Lemma 5.1, Algorithm 2, Theorem 5.2, `γ > 0` and `γ > 1` complexity bounds, stopping criterion, Dolan–Moré performance profile, Purity metric; eqs. (43)–(51)): formalized in `Papers/arxiv_2411_09466/MetropolisMethod.lean` (with the Section 5 cooling-schedule boundary fix `tauLogAddTwo` documented in `## Formalization Notes`). Empirical `Julia`/`Gurobi` benchmarking runs in Section 6 are omitted as numerical experiments.

## Module & Section Map

| Source section / result | Lean module | Key declarations |
|---|---|---|
| Umbrella export | `Papers/arxiv_2411_09466.lean` | Exports `ConstrainedCriticality`, `Algorithm`, `QuasiNewton`, `ParticularCases`, `MetropolisMethod` |
| §2 Def. 2.1 (Pareto efficiency) | `ConstrainedCriticality.lean` | `paretoEfficient`, `weaklyParetoEfficient`, `locallyParetoEfficient`, `locallyWeaklyParetoEfficient` |
| §2 Lemma 2.2, Def. 2.3, Remark 2.4 | `ConstrainedCriticality.lean` | `paretoCriticalOn`, `paretoCriticalOn_iff_disjoint`, `paretoCriticalOn_of_isLocallyWeaklyEfficient`, `paretoCriticalOn_univ_fin_one_iff`, `paretoCriticalOn_univ_iff_isParetoCritical` |
| §2 (4), Lemma 2.5 (steepest descent) | `ConstrainedCriticality.lean` | `subproblemObj`, `existsUnique_isMinOn_subproblemObj`, `constrainedSteepestDir`, `paretoCriticalOn_iff_constrainedSteepestDir_eq_zero`, `continuousOn_constrainedSteepestDir` |
| §2 Def. 2.6, (5)–(8) (`ε`-criticality) | `ConstrainedCriticality.lean` | `IsEpsParetoCritical`, `norm_steepestDescentDir_le_two_mul_neg_sInf`, `norm_constrainedSteepestDir_univ_le_two_mul_of_cocchi` |
| §3 Algorithm 1 & Assumptions A1–A3 | `Algorithm.lean` | `SearchDirectionConds`, `AssumptionA1`, `AssumptionA2`, `AssumptionA3`, `UniversalNonmonotoneState` |
| §3 Lemma 3.3 (line search terminates) | `Algorithm.lean` | `exists_armijo_step_index` |
| §3 Lemma 3.4 & Remark 3.5 | `Algorithm.lean` | `thetaMin`, `kappa1`, `UniversalNonmonotoneState.stepsize_lower_bound`, `UniversalNonmonotoneState.backtracking_count_le_log` |
| §3 Theorem 3.6 & Corollary 3.7 | `Algorithm.lean` | `kappa2`, `UniversalNonmonotoneState.steps_bound`, `UniversalNonmonotoneState.exists_threshold_and_steps_bound`, `UniversalNonmonotoneState.exists_eps_critical`, `UniversalNonmonotoneState.liminf_or_critical`, `UniversalNonmonotoneState.exists_ge_norm_steepestDir_le` |
| §3 Remark 3.1 (quasi-Newton direction) | `QuasiNewton.lean` | `qnSubproblemObj`, `qnDir`, `qnDir_satisfies_search_conditions`, `qnDir_diagonally_scaled_witness` |
| §4 Monotone & recursive rule (Lemma 4.1) | `ParticularCases.lean` | `assumptionA3_zero`, `nonmonotoneNu`, `UniversalNonmonotoneState.sum_nu_le_of_rec`, `UniversalNonmonotoneState.summable_nu_of_rec`, `UniversalNonmonotoneState.assumptionA3_of_rec` |
| §4 Specializations (ZH, FS, MFY, Grippo) | `ParticularCases.lean` | `zhangHagerQ`, `zhangHagerC`, `UniversalNonmonotoneState.zhangHager_steps_bound`, `fazzioSchuverdt_steps_bound`, `UniversalNonmonotoneState.mitaFukudaYamashita_steps_bound`, `grippoNu` |
| §5 Lemma 5.1 & Algorithm 2 (Thm. 5.2) | `MetropolisMethod.lean` | `vanishingThresh`, `assumptionA3_of_tendsto_zero`, `metropolisNu`, `MetropolisNonmonotoneState`, `MetropolisNonmonotoneState.liminf_or_dir_eq_zero`, `MetropolisNonmonotoneState.exists_ge_norm_steepestDir_le` |
| §5 Cooling schedule & complexity bounds | `MetropolisMethod.lean` | `tau_log_add_one_not_pos`, `not_exists_tau_mul_log_add_one`, `tauLogAddTwo`, `MetropolisNonmonotoneState.steps_bound_gamma_pos`, `MetropolisNonmonotoneState.exists_eps_critical_gamma_pos`, `MetropolisNonmonotoneState.steps_bound_of_one_lt_gamma`, `MetropolisNonmonotoneState.exists_eps_critical_of_one_lt_gamma` |
| §6 Performance profiles & Purity metric | `MetropolisMethod.lean` | `dolanMoreProfile`, `puritySolverFront`, `purityParetoFront`, `purityRatio`, `purityMetric`, `metrics_purity_dolanMore_witness` |
