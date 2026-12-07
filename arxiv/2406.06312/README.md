# Memory Complexity of Estimating Entropy and Mutual Information (`arXiv:2406.06312`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During Lean 4 formalization of Tomer Berg, Or Ordentlich, and Ofer Shayevitz, *Memory Complexity of Estimating Entropy and Mutual Information* (`EntropyPaper.tex`, `arXiv:2406.06312v3`), the following minor boundary conditions and formula slips in the compiled TeX were identified and repaired cleanly under standard Lean axioms, with accompanying formalized counterexamples:

1. **Morris Counter Expectation Bound at Small `m` (Theorem 4, lines 203–213; Lemma 6, line 487)**
   - *Source discrepancy*: Theorem 4 omits a lower bound on the increment count `m` (`|\phi(m)| \le \min\{1, 2^{\sqrt{16 \log m}} (\log m)^{4.5} / (2m)\}`). At `m = 1`, `\log_2 1 = 0`, so the right-hand side vanishes (`0`), whereas both Flajolet's `0`-started counter and the `1`-started counter satisfy `|\phi(1)| > 1`. For the `1`-started counter (Figure 1) at `m = 2`, the exact mean `15 / 8` gives `|\phi_1(2)| > 1.12 > 1`. Likewise, the remark `|\phi(x)| \le \min\{1, 2 \cdot 10^8 / \sqrt{x}\}` for all `x \ge 1` at line 487 fails at `x = 1` (while holding for all integers `m \ge 2`).
   - *Formalized counterexamples*: `not_morris_bound_at_one`, `not_morrisStartOne_bound_at_one`, `not_morrisStartOne_bound_at_two` in [`FlajoletAsymptotics.lean`](Papers/arxiv_2406_06312/FlajoletAsymptotics.lean).
   - *Repaired formalization*: `thm_morris` holds for all `2 \le m` (`0`-started `flajoletDist`) and `thm_morris_startOne` holds for all `3 \le m` (`1`-started `morrisDist`).

2. **Bias Estimation Machine State-Count Guard & Indexing (Lemma 1, lines 276–283; Appendix A, lines 853–860)**
   - *Source discrepancy*: Lemma 1 writes `\hat{p}(k) = (k - 1)/(S - 1)` without explicitly stating `S \ge 2`. In addition, lines 276 and 853 write `\mathrm{Binomial}(S - 1, \theta)` where the parameter in the context is `p`, and line 859 prints `p_{k+2, k}` instead of `p_{k+2, k+1}` alongside `q = 1 - p`.
   - *Repaired formalization*: `samaniegoStationary_isStationaryMeasure` and `samaniegoStationary_mse_le` in [`BiasMachine.lean`](Papers/arxiv_2406_06312/BiasMachine.lean) explicitly assume `2 \le S` and use the consistent Bernoulli parameter `p`.

3. **Algorithm Offset Factor & Asymptotic Range of `c` (Algorithm 3, line 296 vs. line 353; Theorem 1, line 94; Appendix B, line 874)**
   - *Source discrepancy*: Line 296 in Algorithm 3 defines `a \gets 1 - (\mu + \eta)/M`, whereas the body text at line 353 and the normalization `\theta_{N_x} = a - (C_{N_x} - (\mu + \eta))/(2M) = 1 - C_{N_x}/(2M)` require `a = 1 - (\mu + \eta)/(2M)`. In Theorem 1 (line 94), the asymptotic `\psi_c(n) = O(2^{\sqrt{\log_2 n}} \cdot n^{-(c-1)/2})` is stated for all `c > 1`; however `n^{v_n(1/2)} = \sqrt{2} \cdot 2^{\sqrt{(c/4) \log_2 n}}`, which grows faster than `2^{\sqrt{\log_2 n}}` whenever `c > 4`. Note also that Appendix B (line 874) writes Taylor bounds in natural logarithm before squaring base-2 logarithms at line 878.
   - *Formalized counterexample*: `not_psiC_isBigO_nine` in [`ClockConcentration.lean`](Papers/arxiv_2406_06312/ClockConcentration.lean) proves `\psi_9(n) \neq O(2^{\sqrt{\log_2 n}} n^{-4})`.
   - *Repaired formalization*: `entEstOffset` in [`WindowAnalysis.lean`](Papers/arxiv_2406_06312/WindowAnalysis.lean) uses `1 - (\mu + \E[\log_2 N]) / (2M)`, `clockTime_sq_logb_le` in [`ClockConcentration.lean`](Papers/arxiv_2406_06312/ClockConcentration.lean) proves the base-2 second-moment bound directly via `log₂ t ≤ (t - 1)/ln 2`, and `psiC_isBigO_of_le_four` proves the `O`-bound on its valid range `1 < c ≤ 4` (while `psiC` still tends to `0` for all `c > 1`).

4. **Entropy Lower Bound Error-Probability Guards (Theorem 2, lines 104–114)**
   - *Source discrepancy*: Theorem 2 omits explicit lower and upper bounds on `\delta`. At `\delta = 0` (`2 \le n` and `2\varepsilon < \log_2 n`), no finite-state machine achieves zero asymptotic worst-case error, because any two full-support distributions induce identical positive-transition support; hence the feasible set is empty and `S^*(n, \varepsilon, 0)` defaults to `0`. When `\delta \ge 1`, a 1-state machine achieves `S^*(n, \varepsilon, \delta) = 1`, violating `\log_2 n / (2\varepsilon) \le S^*` whenever `2\varepsilon < \log_2 n`. Moreover, at `\delta = 1/2`, a 2-state coin-flipping machine achieves `(\varepsilon, 1/2)` uniformity testing for all `n \ge 1`, so the uniformity-testing reduction bound requires `\delta < 1/2`.
   - *Formalized counterexamples*: `minimaxEntropyStates_eq_zero_of_delta_eq_zero`, `not_lower_bound_quantization_of_delta_eq_zero`, `not_lower_bound_uniformity_of_delta_eq_zero`, and `not_lower_bound_quantization_of_one_le_delta` in [`LowerBounds.lean`](Papers/arxiv_2406_06312/LowerBounds.lean), together with `uniformityTester_two_states_at_half` in [`UniformityTesting.lean`](Papers/arxiv_2406_06312/UniformityTesting.lean).
   - *Repaired formalization*: With feasibility discharged unconditionally for `1 \le n`, `0 < \varepsilon`, and `0 < \delta` by `exists_entropyEstimator_worstCaseErrProb_le` in [`EmpiricalFeasibility.lean`](Papers/arxiv_2406_06312/EmpiricalFeasibility.lean), `thm_lower_bound_quantization` holds for `0 < \delta < 1` and `thm_lower_bound_uniformity` holds for `0 < \delta < 1/2` (while `entropyEstimator_states_ge_quantization` and `entropyEstimator_states_ge_uniformity` apply directly to any feasible estimator).

5. **Mutual Information Upper-Bound Bias, Range Guards & Epoch Timer (Theorem 3, lines 117–125; Lemma 13, lines 742–797; lines 809–822)**
   - *Source discrepancy*:
     - Lines 121–125 omit positivity `0 < \varepsilon` and bounds `0 < \delta < 1/2` (subsuming the Section 6.4 proof simplification `\varepsilon, \delta \ge 1/300` at line 797).
     - In Lemma 13 (lines 743–774), a single clock `N` of scale `(nm)^c` is used, so the finite-alphabet error scales with `(nm)^c` (`phiMI` / `psiCMI`, including an omitted `(e + 1)` prefactor on `-d_c(nm, 1)` at line 774). Moreover, the verbatim statement formula `\phi_c(n, m)` at line 745 (`phiPaper`) violates the line-783 asymptotic `O(\min\{2^{\sqrt{\log_2 n}} n^{-(c-1)/2}, 2^{\sqrt{\log_2 m}} m^{-(c-1)/2}\})` for **every** `c > 1` on unbalanced alphabets `(n, m) = (2^{k^2}, 2^k)`, because `\max\{d_c(n, 1/2), d_c(m, 1/2), d_c(nm, 1/2)\}` is dominated by the smaller alphabet `m` rather than `\min` decaying in the larger alphabet `n`. Finally, as in item 3, the line-117 / line-783 asymptotic for `\psi_{c,\mathrm{MI}}(n, m)` requires `1 < c \le 4` (failing at `c = 9` along `(n, m) = (2^k, 2^{100k^2})`).
     - Lines 809 and 813 describe incrementing the `O(\log \log n)`-state `RunModeX` / `RunModeY` counters at each input sample, whereas line 820 clarifies they count `\log^k n` Bernoulli epochs fed to the bias machine.
   - *Formalized counterexamples*: `not_phiPaper_isBigO` in [`MutualInfoCoupling.lean`](Papers/arxiv_2406_06312/MutualInfoCoupling.lean), `not_psiCMI_isBigO_nine` in [`MutualInfoBias.lean`](Papers/arxiv_2406_06312/MutualInfoBias.lean), and `not_mutual_lower_of_one_le_delta` and `not_mutual_lower_of_half_min_logb_le` in [`MutualInformation.lean`](Papers/arxiv_2406_06312/MutualInformation.lean).
   - *Repaired formalization*: `lem_biasMIsmall` (`MutualInfoCoupling.lean`), `psiCMI_isBigO_of_le_four` (`MutualInfoBias.lean`), `thm_mutual_upper` (`MutualInfoConvergence.lean`), and `thm_mutual_lower` / `thm_mutual_lower_paper_regime` / `thm_mutual_lower_isBigO` (`MutualInformation.lean`, discharging feasibility via `exists_mutualInfoEstimator_worstCaseErrProb_le` across the full `0 < \varepsilon < 1/(12 \ln 2)` and `0 < \delta < 1/2` range via epoch-counted mode timers).

## Source & Attribution

- **Title**: *Memory Complexity of Estimating Entropy and Mutual Information*
- **Authors**: Tomer Berg, Or Ordentlich, and Ofer Shayevitz
- **Publication**: *IEEE Transactions on Information Theory* (published 2025-05-01), DOI [`https://doi.org/10.1109/tit.2025.3547871`](https://doi.org/10.1109/tit.2025.3547871)
- **arXiv Identifier**: [`arXiv:2406.06312`](https://arxiv.org/abs/2406.06312) (formalized from the staged LaTeX source `EntropyPaper.tex`)
- **Upstream License**: CC0 1.0 Universal Public Domain Dedication ([`https://creativecommons.org/publicdomain/zero/1.0/`](https://creativecommons.org/publicdomain/zero/1.0/), legal code [`https://creativecommons.org/publicdomain/zero/1.0/legalcode`](https://creativecommons.org/publicdomain/zero/1.0/legalcode)), provided without warranties.
- **Adaptation Notice**: Adapted (AI-generated Lean 4 formalization) into Lean 4 (`v4.36.0`, `module` system); no endorsement by the original authors is implied. See `NOTICE`.

## Scope

This formalization verifies the complete mathematical content of `EntropyPaper.tex` (with zero `sorry`s, zero external axioms, and zero megatheorems — **100% under standard Lean axioms** `propext`, `Classical.choice`, and `Quot.sound`), including self-contained proofs of all cited external theorems:

- Flajolet's Morris-counter expectation expansion and `< 10^{-5}` periodic Fourier bound (Theorem 4, [Flajolet 1985]);
- Uniform `Θ(S log S)` mixing bounds for Samaniego's bias-estimation chain and general Markov-chain coalescent/doubling bounds ([Samaniego 1973], [Leighton–Rivest 1986], [Levin–Peres 2017]);
- Finite-memory uniformity-testing lower bound `S_UT ≥ (1 - 2ε)n` ([Berg–Ordentlich–Shayevitz 2022]) via Cesàro Markov decomposition and Carathéodory's theorem.

See `## Formalization Notes` for minor boundary conditions and formula adjustments identified during formalization, together with formalized counterexamples.

## Module Architecture

All declarations reside strictly inside `namespace Papers.arxiv_2406_06312` and are exported via [`Papers/arxiv_2406_06312.lean`](Papers/arxiv_2406_06312/):

- **Foundations, Feasibility & Mixing (`Defs.lean`, `EmpiricalFeasibility.lean`, `CouplingMixing.lean`, `BiasMachine.lean`, `SamaniegoMixing.lean`)**:
  Base-2 entropy `shannonEntropyBits`, mutual information `mutualInfoBits`, finite-state machines (`FiniteStateMachine`, `EntropyEstimator`, `MutualInfoEstimator`), minimax state complexities (`minimaxEntropyStates`, `minimaxMutualInfoStates`), unconditional empirical-block feasibility (`exists_entropyEstimator_worstCaseErrProb_le`, `exists_mutualInfoEstimator_worstCaseErrProb_le`), coalescent coupling mixing time `mixingTime_quarter_le_four_mul_of_coalescent` (Theorem 5), mixing-time amplification `mixingTime_le_ceil_logb_mul_mixingTime`, Samaniego stationary MSE `samaniegoStationary_mse_le` (Lemma 1), and `Θ(S log S)` mixing (`samaniego_mixingTime_le`, `samaniego_one_mixingTime_ge` for Lemma 10).
- **Morris Counter & Clock Analysis (`MorrisCounter.lean`, `FlajoletPeriodic.lean`, `FlajoletAsymptotics.lean`, `ClockDist.lean`, `ClockConcentration.lean`)**:
  Infinite and truncated Morris counters, Euler `q`-series identities, exact Fourier proof of `abs_flajoletOsc_lt` (`< 10^{-5}`), `thm_morris` (`m ≥ 2`), `thm_morris_startOne` (`m ≥ 3`), clock Chernoff bounds (Lemma 2), negative-moment estimates (Lemma 3), multi-epoch runtime concentration (Lemma 11), Appendix B Monte Carlo second-moment Chebyshev bound (`monteCarlo_log_clockTime_chebyshev`), and `psiC_isBigO_of_le_four`.
- **Entropy Estimation Upper Bound (`EpochWindow.lean`, `EpochBias.lean`, `WindowAnalysis.lean`, `EntropyMachine.lean`, `EntropyMachineRenewal.lean`, `EntropyMachineConvergence.lean`, `ClockCoupling.lean`, `EntropyFullCoupling.lean`, `EntropyFullMixing.lean`, `EntropyUpperBound.lean`)**:
  Window binomial and truncated-Morris bias lemmas (`lem_smallratio`, `lem_gammaB`, `lem_biasmall`, `lem_mor_bias`, `lem_bias_mach`, `lem_bias_mach2`; Lemmas 4–9), explicit `n · M · (2M) · S_bias`-state machine `entEstMachine` (Algorithm 3), Perron–Frobenius stationary convergence, full-chain coalescent Markov coupling `entFullCoupling` and mixing-time bound `entEstMachine_mixingTime_le` (`≤ ⌈log₂(1/δ)⌉ · ⌊80 n^c S_b log₂ S_b⌋`), finite-sample full-chain bound `entEstEstimator_errProb_le_two_mul_of_mixingTime`, and `thm_upper_bound` (Theorem 1), `lem_sample_comp` (Lemma 12), and joint `(n, 1/δ)` polylogarithmic scaling `entSampleComplexity_isBigO_joint`.
- **Entropy Lower Bounds (`MarkovCesaro.lean`, `UniformityTesting.lean`, `LowerBounds.lean`)**:
  Self-contained `UniformityTester.states_ge_of_isCorrect` (`S_UT ≥ (1 - 2ε)n`) and unconditional reductions yielding `thm_lower_bound_quantization` (`0 < δ < 1`) and `thm_lower_bound_uniformity` (`0 < δ < 1/2`), together with zero-error impossibility `minimaxEntropyStates_eq_zero_of_delta_eq_zero` (Theorem 2).
- **Mutual Information Estimation (`MutualInfoCoupling.lean`, `MutualInfoTruncation.lean`, `MutualInfoBias.lean`, `MutualInfoMachine.lean`, `MutualInfoKernel.lean`, `MutualInfoRenewalPrep.lean`, `MutualInfoRenewal.lean`, `MutualInfoStationary.lean`, `MutualInfoConvergence.lean`, `MutualInfoModeClock.lean`, `MutualInfoModeStageKernel.lean`, `MutualInfoModeStage.lean`, `MutualInfoLowerMachine.lean`, `MutualInfoLowerOccupation.lean`, `MutualInfoLowerPrep.lean`, `MutualInformation.lean`)**:
  4-Morris-counter mutual information estimator `miEstMachine` (Algorithm 4), `lem_biasMIsmall` (Lemma 13), 3-counter non-saturation tail bound, `thm_mutual_upper`, `psiCMI_isBigO_of_le_four`, and the 3-mode black-box joint-entropy reduction proving `thm_mutual_lower`, `thm_mutual_lower_paper_regime`, and `thm_mutual_lower_isBigO` across `0 < ε < 1/(12 ln 2)` and `0 < δ < 1/2` (Theorem 3).

## Verification

- Built target: `lake build`
- Linter & axioms: `lake exe runLinter --no-build`, `lake exe module-system`, `lake exe axioms --module` (strictly `[propext, Classical.choice, Quot.sound]`).
