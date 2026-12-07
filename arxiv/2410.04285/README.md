# MindFlayer SGD: Efficient Parallel SGD in the Presence of Heterogeneous and Random Worker Compute Times (`arXiv:2410.04285v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2410.04285v2` (`2025-06-13` UAI 2025 version).

## Source & Attribution

- **Title**: *MindFlayer SGD: Efficient Parallel SGD in the Presence of Heterogeneous and Random Worker Compute Times*
- **Author(s)**: Artavazd Maranjyan, Omar Shaikh Omar, Peter Richtárik
- **Copyright**: Copyright © 2025 Artavazd Maranjyan, Omar Shaikh Omar, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04285 (`arXiv:2410.04285`, formalized version `arXiv:2410.04285v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Non-Vacuity

- Every compiled mathematical definition, assumption, algorithm recursion, proposition, lemma, and theorem of `paper.tex` (`arXiv:2410.04285v2`, Sections 1–8 and Appendices A–H) is formalized inside `namespace Papers.arxiv_2410_04285` and re-exported by `Papers/arxiv_2410_04285.lean`.
- In Appendix A (`Experimental details`), the tridiagonal convex quadratic problem Eq. (8) with sample objective `quadSampleObj` and Gaussian gradient noise (`d = 1000`, `v = 0.0003²`, `ε = 10⁻⁴`) is formalized in full (`Basic.lean`, `AdaptiveMindFlayer.lean`), linked directly to `expectedObjective` (`expectedObjective_quadSampleObj`, `hasGradientAt_quadSampleObj`), and proved to satisfy all hypotheses of `theorem_mindflayer_time_complexity` simultaneously (`nonvacuity_mindflayer_time_complexity`).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `PaperLib/Optimization/FirstOrder/StochasticGradientABC.lean` | Paper-independent nonconvex `(A, B, C)` expected-smoothness condition (`Optimization.IsStochasticGradABC`), independent-sum Bochner variance identities, weighted geometric recurrence, Khaled–Richtárik Corollary 1 (`Optimization.sgd_abc_convergence_of_iIndepFun`, `Optimization.sgd_abc_convergence_infinitePi`), and `A = 0` ergodic rate (`Optimization.sgd_bc_avg_convergence_of_iIndepFun`, `Optimization.sgd_bc_avg_convergence_infinitePi`). |
| `Papers/arxiv_2410_04285/Basic.lean` | Homogeneous and heterogeneous objectives (`expectedObjective`, `heterogObjective`), deterministic-plus-random compute times (`workerComputeTimeReal`, `workerComputeTimeENNReal`), standing assumptions (`initialGap`, `IsUnbiasedVarianceBounded`), classical `(A, B, C)` SGD specialization including ceiling-horizon selection (`classical_sgd_convergence_ceil_infinitePi`), and the Appendix A tridiagonal quadratic problem (`quadObj`, `quadSampleObj`, `expectedObjective_quadSampleObj`, `quadObj_hasLipschitzGrad`, `quadMinimizer_isMin`, `quadStochGrad_isUnbiasedVarianceBounded`). |
| `Papers/arxiv_2410_04285/SingleDevice.lean` | Infinite-Bernoulli distribution on `ℝ≥0∞` (`infBernoulli`, `lintegral_id_infBernoulli`, `pi_infBernoulli_min_eq_top`), Section 4 single-device `Rennala SGD` vs `MindFlayer SGD` expectations (`integral_rennalaStepTime_eq`, `integral_mindFlayerSingleTrial_eq`, `integral_mindFlayerStepTime_eq_cond`, `integral_mindFlayerStepTime_le`), iteration scaling and small-`ε` convergence for all `1 ≤ B` and `0 < p` (`proposition_iterations_formula`, `singleDeviceMindFlayer_isStochasticGradABC_sharp`, `proposition_iterations_single_device_convergence`), threshold optimality (`mindFlayer_faster_of_cond`, `argmin_time_iff_ratio`), quantile median and skewness (`proposition_median_faster`, `proposition_median_actual_faster`, `proposition_median_ratio`), exact lognormal median and skewness (`median_logNormalMeasure`, `skewnessCoeff_logNormalMeasure`, `exists_logNormal_median_ratio_ge`), Section 7 / Appendix D multi-worker `Rennala SGD` lower bounds (`rennalaMultiWorkerTime_one_eq`, `rennalaMultiWorkerTime_ge_one`, `rennalaMultiWorkerTime_ge_min_first`, `lintegral_min_infBernoulli_eq_top`), and `nonvacuity_single_device_iterations_and_median`. |
| `Papers/arxiv_2410_04285/MindFlayerSGD.lean` | Section 5 & Appendix G homogeneous multi-worker `MindFlayer SGD` product probability space (`mindFlayerStepMeasure`, `mindFlayerGrad`), collected-gradient count expectations (`integral_mindFlayerWorkerCount`, `integral_mindFlayerTotalCount`), deterministic zero-delay specializations (`mindFlayerProb_dirac_zero`, `mindFlayerGrad_dirac_zero_ae_eq`, `mindFlayerTimeObj_dirac_zero`), unbiasedness (`lemma_mindflayer_unbiased`), sharp `0 < B` and `1 ≤ B` second-moment bounds (`mindFlayerGrad_integral_norm_sq_le_sharp`, `lemma_mindflayer_variance`), ergodic nonconvex convergence (`theorem_mindflayer_convergence`, `theorem_mindflayer_convergence_sharp`), round-time and ceiling-free bounds (`lemma_mindflayer_time_complexity`, `lemma_mindflayer_time_complexity_exact`), and optimal prefix worker selection and integer batch allocation (`theorem_mindflayer_time_complexity`, `theorem_mindflayer_time_complexity_exact`). |
| `Papers/arxiv_2410_04285/AdaptiveMindFlayer.lean` | Section 6 Robbins–Monro threshold update unbiasedness, fixed-point characterization, monotonicity, Popoviciu variance bounds, and stochastic Fejér contraction (`integral_robbinsMonroStep`, `integral_robbinsMonroStep_eq_self_iff`, `robbinsMonroProb_mono`, `variance_robbinsMonroStep_le`, `integral_robbinsMonroStep_sub_sq_le`), `Adaptive-MindFlayer SGD` state recursion (`adaptiveMindFlayerIterates`, `adaptiveMindFlayerIterates_count_sum`), and the Appendix A `1000`-dimensional tridiagonal quadratic witness (`nonvacuity_mindflayer_time_complexity`, `quad_mindflayer_time_complexity_witness`). |
| `Papers/arxiv_2410_04285/VecnaSGD.lean` | Appendix C & Appendix H heterogeneous multi-worker `Vecna SGD` (`vecnaStepMeasure`, `vecnaGrad`, `vecnaIterates`), unbiasedness (`lemma_heteromindflayer_unbiased`, `lemma_heteromindflayer_unbiased_gradient`), second-moment `(A, B, C)` bound (`deltaInf_nonneg`, `lemma_heteromindflayer_variance`, `vecnaGrad_isStochasticGradABC`), iteration convergence (`theorem_heteromindflayer_convergence`), `288`-constant and ceiling-free total time complexity (`lemma_vecna_time_complexity`, `lemma_vecna_time_complexity_exact`, `vecnaTimeBound_sup_eq_last_of_mono`, `theorem_heteromindflayer_time_complexity`), and the non-degenerate `2`-worker heterogeneous witness (`nonvacuity_vecna_time_complexity`). |
| `Papers/arxiv_2410_04285/Counterexamples.lean` | Machine-checked shared-carrier counterexamples and universal refutations under all standing assumptions for all four statement discrepancies (`counterexample_mindflayer_small_eff_batch`, `not_mindflayer_variance_and_convergence_as_stated`, `counterexample_vecna_variance_fixed_initial_gap`, `not_lemma_heteromindflayer_variance_as_stated`, `counterexample_vecna_stepsize_and_appendix_bound`, `not_vecna_stepsize_and_appendix_bound_as_stated`, `counterexample_mindflayer_strict_boundary_atom`, `not_mindflayer_strict_unbiased_as_stated`). |

## Source-to-Lean Correspondence

| Source item (`paper.tex`) | Lean declaration(s) (`Papers.arxiv_2410_04285`) |
| :--- | :--- |
| Eq. (1), Heterogeneous objective (Appendix C) | `expectedObjective`, `heterogObjective`, `heterogObjective_hasLipschitzGrad` |
| Eq. (2), Eq. (3) | `workerComputeTimeReal`, `workerComputeTimeENNReal`, `infBernoulli`, `lintegral_id_infBernoulli`, `pi_infBernoulli_all_top`, `pi_infBernoulli_min_eq_top` |
| Proposition 4.1 | `proposition_iterations_formula`, `singleDeviceMindFlayer_isStochasticGradABC_sharp`, `proposition_iterations_single_device_convergence`, `nonvacuity_single_device_iterations_and_median` |
| Eq. (4), Eq. (5) | `integral_rennalaStepTime_eq`, `integral_mindFlayerSingleTrial_eq`, `integral_mindFlayerStepTime_eq_cond`, `integral_mindFlayerStepTime_le` |
| Remark 4.2, Eq. (6) | `mindFlayer_faster_of_cond`, `le_mean_of_faster_cond`, `argmin_time_iff_ratio` |
| Proposition 4.3 & Lognormal skewness | `proposition_median_faster`, `proposition_median_actual_faster`, `proposition_median_ratio`, `median_logNormalMeasure`, `skewnessCoeff_logNormalMeasure`, `exists_logNormal_median_ratio_ge` |
| Assumptions 5.1, 5.2, 5.3 | `TauCeti.HasLipschitzGrad`, `initialGap`, `IsUnbiasedVarianceBounded` |
| Algorithm 1 (`MindFlayer SGD`), Algorithm 4 (Appendix G) | `mindFlayerStepMeasure`, `mindFlayerGrad`, `mindFlayerGradStrict`, `mindFlayerIterates`, `integral_mindFlayerWorkerCount`, `integral_mindFlayerTotalCount` |
| Lemma G.1 | `lemma_mindflayer_unbiased` |
| Lemma G.2 | `mindFlayerGrad_integral_norm_sq_le_sharp`, `lemma_mindflayer_variance` |
| Theorem 5.4 | `theorem_mindflayer_convergence`, `theorem_mindflayer_convergence_sharp` |
| Lemma G.3 | `lemma_mindflayer_time_complexity`, `lemma_mindflayer_time_complexity_exact` |
| Theorem 5.5 | `mindFlayerOptSize`, `mindFlayerOptBatch`, `theorem_mindflayer_time_complexity`, `theorem_mindflayer_time_complexity_exact`, `mindFlayerTimeObj_dirac_zero` |
| Eq. (7), Algorithm 2 (`Adaptive-MindFlayer SGD`) | `robbinsMonroStep`, `integral_robbinsMonroStep`, `integral_robbinsMonroStep_eq_self_iff`, `variance_robbinsMonroStep_le`, `integral_robbinsMonroStep_sub_sq_le`, `adaptiveMindFlayerIterates` |
| Section 7 & `Rennala SGD` algorithm (Appendix D) | `rennalaMultiWorkerTime_one_eq`, `rennalaMultiWorkerTime_ge_one`, `rennalaMultiWorkerTime_ge_min_first`, `integral_rennalaMultiWorkerTime_ge`, `lintegral_min_infBernoulli_eq_top` |
| Eq. (8) (Appendix A) | `quadObj`, `quadSampleObj`, `expectedObjective_quadSampleObj`, `quadObj_hasLipschitzGrad`, `quadMinimizer_isMin`, `quadStochGrad_isUnbiasedVarianceBounded`, `nonvacuity_mindflayer_time_complexity` |
| `Vecna SGD` algorithms (Appendix C & Appendix H) | `vecnaStepMeasure`, `vecnaClientAccum`, `vecnaGrad`, `vecnaIterates` |
| Lemma H.1 | `lemma_heteromindflayer_unbiased`, `lemma_heteromindflayer_unbiased_gradient` |
| Lemma H.2 | `deltaInf_nonneg`, `lemma_heteromindflayer_variance`, `vecnaGrad_isStochasticGradABC` |
| Theorem C.1 | `theorem_heteromindflayer_convergence` |
| Lemma H.3 | `lemma_vecna_time_complexity`, `lemma_vecna_time_complexity_exact` |
| Theorem C.2 | `vecnaTimeBound`, `vecnaTimeBound_sup_eq_last_of_mono`, `vecnaBatch`, `theorem_heteromindflayer_time_complexity`, `nonvacuity_vecna_time_complexity` |
| Assumption E.1, Theorem E.2 (Appendix E) | `Optimization.IsStochasticGradABC`, `classical_sgd_convergence_of_iIndepFun`, `classical_sgd_convergence_infinitePi`, `classical_sgd_convergence_ceil_infinitePi` |

## Formalization Notes

This section records statement discrepancies and typographical notes observed while formalizing the compiled source `paper.tex` (`arXiv:2410.04285v2`, `2025-06-13` UAI 2025 version). Each mathematical statement discrepancy below is accompanied by both a shared-carrier counterexample (`counterexample_*`) and a universal refutation (`not_*_as_stated`) under standard Lean axioms in `Papers/arxiv_2410_04285/Counterexamples.lean` (`namespace Papers.arxiv_2410_04285`), explicitly satisfying all standing assumptions of the paper alongside the sharp repaired theorems.

---

### 1. Effective Batch Condition `1 ≤ B` in Homogeneous `MindFlayer SGD`

- **Source locations (`arXiv:2410.04285v2`, `paper.tex`)**:
  - Lemma G.2 (Appendix G, `paper.tex:1497-1507`, restated `1570-1580`, proof `1645-1646`),
  - Theorem 5.4 (Section 5, `paper.tex:503-517`, restated `1511-1523`),
  - Lemma G.3 (Appendix G, `paper.tex:1655-1669`, restated `1755-1764`).
- **Observation**:
  In Step 3 of the proof of Lemma G.2 (`paper.tex:1645-1646`), the second moment of the normalized estimator is bounded via
  $$\frac{1}{B^2}(B + B^2)\|\nabla f(x)\|^2 + \frac{\sigma^2}{B} = \left(1 + \frac{1}{B}\right)\|\nabla f(x)\|^2 + \frac{\sigma^2}{B} \le 2\|\nabla f(x)\|^2 + \frac{\sigma^2}{B},$$
  where $B = \sum_{i=1}^n p_i B_i$. The inequality $1 + 1/B \le 2$ holds if and only if $B \ge 1$ (when $0 < B < 1$, $1 + 1/B > 2$). In Theorem 5.5, the optimal batch choice $B_i = \lceil b_i \rceil$ automatically satisfies $B \ge S = \max\{1, \sigma^2/\varepsilon\} \ge 1$ (`paper.tex:1739-1741`), and in Proposition 4.1 (`paper.tex:323-328`, `1435`), the small-accuracy regime $\varepsilon \le \sigma^2/B_0$ with $B_0 \ge 1$ automatically ensures $1 + (p B_0)^{-1} \le 2/p \le 2\sigma^2/(p B_0 \varepsilon)$ without requiring $p B_0 \ge 1$ (`proposition_iterations_single_device_convergence`). By contrast, Lemma G.2, Theorem 5.4, and Lemma G.3 allow arbitrary $\varepsilon > 0$ and arbitrary $B_1, \dots, B_n$ without stating $B \ge 1$.
- **Formalization**:
  - `MindFlayerSGD.lean` proves both the sharp bound for arbitrary $0 < B$ (`mindFlayerGrad_integral_norm_sq_le_sharp`, `mindFlayerGrad_isStochasticGradABC_sharp`, `theorem_mindflayer_convergence_sharp`) with factor $1 + B^{-1}$ and the constant-$2$ bound under explicit $1 \le B$ (`lemma_mindflayer_variance`, `theorem_mindflayer_convergence`, `lemma_mindflayer_time_complexity`, `lemma_mindflayer_time_complexity_exact`).
  - In `theorem_mindflayer_time_complexity` and `theorem_mindflayer_time_complexity_exact`, $1 \le B$ is derived internally (`mindFlayerOptBatch_effBatch_ge`) assuming at least one worker has positive completion probability ($\exists i,\; 0 < p_i$) and minimizing $t(m)$ over prefix sizes with positive cumulative completion probability $\sum_{j \le m} p_j > 0$.
- **Lean counterexample & refutation**:
  `Papers.arxiv_2410_04285.counterexample_mindflayer_small_eff_batch` and `Papers.arxiv_2410_04285.not_mindflayer_variance_and_convergence_as_stated` (`Counterexamples.lean`) construct a $1$-worker instance on `quadObj 1` ($L = 1$, $f^{\inf} = -1/16$, $\sigma^2 = 1/256$, $\varepsilon = 1/32$, $x^0 = 0$, $B_1 = 1$, positive threshold $t_1 = 1$, delay law $\frac{1}{8}\delta_1 + \frac{7}{8}\delta_2$ giving $B = 1/8 \in (0, 1)$) satisfying all standing assumptions for which $\mathbb{E}[\|g(x^0)\|^2] = 1/2 > 5/32 = 2\|\nabla f(x^0)\|^2 + \sigma^2/B$ and the squared gradient norm along `mindFlayerIterates` with $\gamma = \frac{1}{2L}\min\{1, \varepsilon B/\sigma^2\} = 1/2$ equals $1/16 > 1/32 = \varepsilon$ at every iterate $k \in \mathbb{N}$ (hence also in ergodic average over $K = 16$).

---

### 2. Current Suboptimality `f(x) - f^{\inf}` vs Initial Gap `Δ` in Lemma H.2

- **Source location (`arXiv:2410.04285v2`, `paper.tex`)**:
  Lemma H.2 (Appendix H, `paper.tex:1825-1839`, restated `1903-1916`, proof `1950-1958`).
- **Observation**:
  Lines `1834` and `1911` write $\Delta$ (defined globally as the fixed initial suboptimality $\Delta := f(x^0) - f^{\inf}$ in Assumption 5.2, `paper.tex:466` and `1164`) in the first term $\frac{2L\Delta}{n}\max_{i\in[n]}\frac{1-p_i}{p_i B_i}$ of the bound on $\mathbb{E}[\|g(x)\|^2]$ for all $x \in \mathbb{R}^d$. In contrast, line `1956` of the proof derives $\frac{2L}{n}\max_{i\in[n]}\frac{1-p_i}{p_i B_i}(f(x) - f^{\inf})$, which matches the state-dependent $2\alpha(f(x) - f^{\inf})$ term required by Assumption E.1 (`paper.tex:1384`) to deduce Theorem C.1. In addition, passing from $\frac{1}{n}\sum_{i=1}^n (f^{\inf} - f_i^{\inf})$ on line `1957` to $\Delta^{\inf} = \sum_{i=1}^n (f^{\inf} - f_i^{\inf})$ uses $\Delta^{\inf} \ge 0$, which holds automatically when $f^{\inf} = \inf_x f(x)$ (`IsGLB (Set.range (heterogObjective fNode)) fInf`) and $f_i^{\inf} \le f_i(x)$ (`deltaInf_nonneg`).
- **Formalization**:
  `Papers.arxiv_2410_04285.lemma_heteromindflayer_variance` (`VecnaSGD.lean`) states the bound with `heterogObjective fNode x - fInf` and `IsGLB (Set.range (heterogObjective fNode)) fInf`.
- **Lean counterexample & refutation**:
  `Papers.arxiv_2410_04285.counterexample_vecna_variance_fixed_initial_gap` and `Papers.arxiv_2410_04285.not_lemma_heteromindflayer_variance_as_stated` (`Counterexamples.lean`) evaluate `vecnaGrad` on $f_0(x) = \frac{1}{2}\|x\|^2$ ($n = 1$, $L = 1$, $f^{\inf} = f_1^{\inf} = 0$, $\Delta^{\inf} = 0$, $\sigma^2 = 0$, $B_1 = 1$, $t_1 = 1 > 0$, $p_1 = 1/2$) satisfying all standing assumptions starting from non-minimizer $x^0 = e_0$ ($\Delta = 1/2 > 0$, $\nabla f(x^0) \ne 0$): at $x = 2 e_0$, the fixed-$\Delta$ right-hand side equals $5$, whereas $\mathbb{E}[\|\text{vecnaGrad}(x)\|^2] = 8 > 5$ (matching the state-dependent bound $8 \le 8$).

---

### 3. Stepsize Denominator `ζ` and Appendix H.2 Restatement in Theorem C.2

- **Source locations (`arXiv:2410.04285v2`, `paper.tex`)**:
  Theorem C.2 (Appendix C, `paper.tex:1287-1317`, restated in Appendix H.2 `1988-2015`, proof `2017-2053`) vs Theorem C.1 (`paper.tex:1266`) and Lemma H.3 (`paper.tex:1971`).
- **Observation**:
  1. Lines `1290` and `1990` write $\gamma = \min\left\{\frac{1}{\sqrt{L\alpha K}}, \frac{1}{L}, \frac{\varepsilon}{2L}\right\}$, omitting $\zeta$ in the denominator of the third term $\frac{\varepsilon}{2L\zeta}$ even though $\zeta$ is explicitly defined immediately afterward (`paper.tex:1293-1294`, `1993-1994`) and the proof invokes Lemma H.3 (`paper.tex:1971`, `2022`), which uses $\gamma = \min\left\{\frac{1}{\sqrt{L\alpha K}}, \frac{1}{L}, \frac{\varepsilon}{2L\zeta}\right\}$. When $\zeta \ll 1$ and $\varepsilon \ll 1$, omitting $\zeta$ shrinks $\gamma$ to $\frac{\varepsilon}{2L}$, preventing convergence within the stated $K$ iterations and $288\frac{\Delta L}{\varepsilon}T$ runtime budget.
  2. The Appendix H.2 restatement at line `2012` replaces $\max_{i\in[n]}\left\{\frac{1-p_i}{p_i}(\tau_i + t_i)\right\}\frac{L(\Delta + \Delta^{\inf})}{n\varepsilon}$ from Appendix C (`paper.tex:1314`) and the proof conclusion (`paper.tex:2050`) with $\left[\frac{1}{n}\sum_{i=1}^n \frac{1-p_i}{p_i}(\tau_i + t_i)\right]\frac{\Delta L}{n\varepsilon}$, dropping $\Delta^{\inf}$ and replacing $\max_i$ by an average, so actual `Vecna SGD` runtime to reach $\varepsilon$-stationarity can exceed the restated bound.
- **Formalization**:
  `Papers.arxiv_2410_04285.theorem_heteromindflayer_time_complexity` (`VecnaSGD.lean`) uses `Optimization.sgdStepSize L α 1 ζ ε K` (matching Lemma H.3) and proves the Appendix C bound $288\frac{\Delta L}{\varepsilon}T$ (`vecnaTimeBound`).
- **Lean counterexample & refutation**:
  `Papers.arxiv_2410_04285.counterexample_vecna_stepsize_and_appendix_bound` and `Papers.arxiv_2410_04285.not_vecna_stepsize_and_appendix_bound_as_stated` (`Counterexamples.lean`) prove both parts directly on `vecnaIterates`, `vecnaTimeBound`, `vecnaBatch`, and `vecnaTotalTime` under all standing assumptions and all hypotheses of `theorem_heteromindflayer_time_complexity` (including $B_i = \lceil T / (\tau_i + t_i) \rceil$): (1) for $n = 1$, $L = 1$, $f_0(x) = \frac{1}{2}\|x\|^2$, $\sigma^2 = 0$, $\tau_0 = t_0 = 1/2$, $\mu_{\text{Time},0} = \delta_{1/2}$ ($p_0 = 1$, $T = 1$, $B_0 = 1$, $\alpha = \zeta = 0$), $\varepsilon = 1/1000$, and $x^0 = \frac{1}{20}e_0$ ($\Delta = 1/800$, $K = 15$, runtime budget $288\frac{\Delta L}{\varepsilon}T = 360$), the un-repaired stepsize $\gamma_{\text{typo}} = 1/2000$ keeps $\mathbb{E}[\|\nabla f(x^k)\|^2] > \varepsilon$ for every $k \le K$ and every iterate $k$ within the $360$ runtime budget; and (2) for $n = 2$, $f_{0,1}(x) = \frac{1}{2}\|x \mp 100 e_0\|^2$ ($\Delta^{\inf} = 10000$), $\sigma^2 = 0$, $\varepsilon = 1$, $x^0 = 2 e_0$, $\tau = t = (1/2, 1/2)$, and $p = (1/2, 1)$ ($B_0 = B_1 = 5002$), every iterate $k \in \mathbb{N}$ reaching $\mathbb{E}[\|\nabla f(x^k)\|^2] \le \varepsilon$ has `vecnaTotalTime` $\ge 5002 > 864$ almost surely, violating line `2012`.

---

### 4. Boundary Delay Comparison `<` vs `≤` in Algorithm 1

- **Source locations (`arXiv:2410.04285v2`, `paper.tex`)**:
  Algorithm 1 (Section 5, `paper.tex:405`, `413`, `429`) vs Algorithm 4 (Appendix G, `paper.tex:1477`, `1482`) and Lemma G.1 (Appendix G, `paper.tex:1490`, `1558`).
- **Observation**:
  Algorithm 1 defines $p_i = P(\eta_i \le t_i)$ on line `405` while writing the strict indicator $I(\eta_i^j < t_i)$ on line `413` (and $p_i = P(\eta_i^j < t_i)$ on line `429`), whereas the analysis reformulation Algorithm 4 and all proofs in Appendix G use $I(\eta_i^j \le t_i)$ together with $p_i = P(\eta_i \le t_i)$ (and remark on deterministic $\eta_i = 0$ with $t_i = 0$ giving $p_i = 1$ on line `642`). Whenever $\eta_i$ has an atom at $t_i$, combining $I(\eta_i^j < t_i)$ with $p_i = P(\eta_i \le t_i)$ introduces bias.
- **Formalization**:
  `MindFlayerSGD.lean` defines `mindFlayerGrad` with $\eta_i^j \le t_i$ and $p_i = P(\eta_i \le t_i)$ (`mindFlayerProb`), also defines `mindFlayerGradStrict` with $\eta_i^j < t_i$, and proves they agree almost everywhere whenever $\mu_{\text{Time},i}(\{t_i\}) = 0$ (`mindFlayerGradStrict_ae_eq`).
- **Lean counterexample & refutation**:
  `Papers.arxiv_2410_04285.counterexample_mindflayer_strict_boundary_atom` and `Papers.arxiv_2410_04285.not_mindflayer_strict_unbiased_as_stated` (`Counterexamples.lean`) show under all standing assumptions on `quadObj 1` that for $n = 1$, $B_1 = 1$, $t_1 = 1 > 0$, and deterministic delay $\eta_1 = 1$ (`Measure.dirac 1`), $p_1 = P(\eta_1 \le 1) = 1$, `mindFlayerGradStrict` has expectation $0 \ne \nabla f(x^0)$, and `mindFlayerGrad` has expectation $\nabla f(x^0)$.

---

### 5. Minor Typographical Notes

- **Conditional expectation symbol on line `339` (`arXiv:2410.04285v2`)**: Eq. (5) writes $p\,\mathbb{E}[\tau \mid \tau \le t]$ for $p\,\mathbb{E}[\eta \mid \eta \le t]$; formalized as $\int_{\eta \le t} \eta\,d\nu = p\,\mathbb{E}[\eta \mid \eta \le t]$ in `integral_mindFlayerSingleTrial_eq`, `integral_mindFlayerSingleTrial_eq_cond`, and `integral_mindFlayerStepTime_eq_cond` (`SingleDevice.lean`).
- **Robbins–Monro step index on line `673` (`arXiv:2410.04285v2`) and zero-variance guard**: Text following Eq. (7) writes $\alpha^r = \alpha^0 / i$ for iteration index $r$; formalized for zero-based $r \in \mathbb{N}$ as $\alpha_0 / (r + 1)$ in `robbinsMonroStepSize` (`AdaptiveMindFlayer.lean`). Similarly, when $\sigma^2 = 0$, $\min\{1, \varepsilon B / \sigma^2\}$ in Theorem 5.4 reduces to $1$ ($\gamma = 1/(2L)$), formalized cleanly in `mindFlayerStepSize`.
- **Sample-loss codomain and client subscript on lines `1185` and `1237` (`arXiv:2410.04285v2`)**: Line `1185` writes $f_i : \mathbb{R}^d \times \mathbb{S}_i \to \mathbb{R}^d$ for scalar losses $\to \mathbb{R}$, and the `Vecna SGD` client subroutine (Appendix C, line `1237`) writes $\nabla f(x^k; \xi_i^j),\; \xi_i^j \sim \mathcal{D}$ for client $i$'s local stochastic gradient $\nabla f_i(x^k; \xi_i^j),\; \xi_i^j \sim \mathcal{D}_i$ (matching line `1804`); formalized with scalar client objectives and per-client sample measures in `Basic.lean` and `VecnaSGD.lean`.
