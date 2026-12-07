# Learning in Associative Networks through Pavlovian Dynamics (`arXiv:2405.03823v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Learning in Associative Networks through Pavlovian Dynamics*
- **Author(s)**: Daniele Lotito, Miriam Aquaro, Chiara Marullo
- **Copyright**: Copyright © 2024 Daniele Lotito, Miriam Aquaro, Chiara Marullo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.03823 (`arXiv:2405.03823v3`); arXiv cond-mat.dis-nn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, statistical mechanics derivations, ODE and discrete convergence theorems, stochastic expectation/variance laws, Frobenius fluctuation bounds, dreaming projector identities, multi-family mixture kernels, Mattis magnetization bounds, and scale-free power-law characterizations from `Arxiv-NEURCOMP-D-24-00105-Source.tex` (`arXiv:2405.03823v3`), inside `namespace Papers.arxiv_2405_03823`. All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatic assumptions.

The formalization reuses shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`, including `ProbabilityTheory.isingSpin`, `isingHamiltonian`, `latticeGibbsMeasure`, `Matrix.frobeniusNormedAddCommGroup`, `CFC.sqrt`, `Matrix.PosDef.sqrt_inv_mul_self_mul_sqrt_inv`, `Real.tanh`, `MeasureTheory.Measure.infinitePi`, `PMF`, `ProbabilityTheory.variance`, and `Filter.Tendsto.cesaro`.

Four localized statement discrepancies in `arXiv:2405.03823v3` (lines 316, 503, 669/686, and 775/788/811/817) are verified by explicit counterexamples under standard Lean axioms and repaired directly in the formalization; see [Formalization Notes](#formalization-notes). In addition, two minor prose/index slips are aligned cleanly with the rest of the paper: the continuous/discrete timescale ordering `0 < τ < τ'` matches Sections 3.2–3.3 and Appendix A (`Arxiv-NEURCOMP-D-24-00105-Source.tex:302,703`) rather than the reversed inequality printed at line 220, and the pattern count in Appendix C (`sec:appB`) is uniformly denoted `K` (aligning `c_M` / `M` at lines 804 and 832). Numerical Monte Carlo simulation curves and empirical plots in Figures 1–4 of Section 5 are not formalized.

## Module Map

- [`Papers/arxiv_2405_03823.lean`](Papers/arxiv_2405_03823/): Root export importing all five formalization modules.
- [`Defs.lean`](Papers/arxiv_2405_03823/Defs.lean): Symmetric zero-diagonal coupling matrices (`IsCouplingMatrix`), `UpperPair`, Rademacher couplings (`rademacherCoupling`), 2-point Hamiltonian (`pavlovHamiltonian`), quenched/annealed partition functions (`quenchedPartition`, `annealedPartition`), synchronous master-equation kernel (`pavlovTransitionKernel`), continuous/discrete ODEs (`pavlovNeuronRhs`, `pavlovSynapseRhs`, `discreteNeuronStep`, `discreteSynapseSeq`), Hebbian/dreaming kernels (`hebbKernel`, `weightedHebbKernel`, `dreamingKernel`, `rotatedPattern`, `mixedHebbKernel`, `familyMixedHebbKernel`, `powerLawHebbKernel`), `fluctuationMatrix`, `normalizedFrobeniusNorm`, and `mattisMagnetization`.
- [`StatMech.lean`](Papers/arxiv_2405_03823/StatMech.lean): Equilibrium statistical mechanics (Sec. 2, App. A, App. B): Hamiltonian decompositions, exact Rademacher summation (`annealedPartition_eq_cosh_prod`), log-partition cumulants (`annealedExpect_coupling_eq_spin_mul_tanh`, `deriv_log_quenchedPartition_t_zero`), mean-field factorization (`meanFieldQuenchedPartition_eq_prod_cosh`, `deriv_log_meanFieldQuenchedPartition_t_zero`), master-equation kernel normalization and expectation steps (`pavlovTransitionKernel_sum_eq_one`, `masterEquation_rhs_spin`, `masterEquation_rhs_coupling`), all-pairs kernel counterexamples, and an `N = 2` non-vacuity witness.
- [`DeterministicConvergence.lean`](Papers/arxiv_2405_03823/DeterministicConvergence.lean): Continuous and cyclic discrete convergence (Sec. 3.1, Sec. 3.2, App. C): continuous ODE solution, uniqueness, and limit (`pavlovContinuousSol`, `pavlovContinuousSol_unique`, `pavlovContinuousSol_tendsto`), temporal averaging (`temporalAverage_piecewise_aligned`, `temporalAverage_uniform_tendsto_hebb`), discrete single-pattern convergence and line 316 counterexample (`discreteSynapseSeq_const_closedForm`, `singlePattern_line316_counterexample`), alternating 2-pattern and cyclic `K`-pattern subsequence, phase-average, Cesàro, and timescale-separation limits (`kPattern_phase_tendsto`, `kPattern_cesaro_tendsto`, `twoPattern_raw_not_tendsto`, `twoPattern_cesaro_tendsto`), and a `K = 3, N = 2` witness.
- [`StochasticDynamics.lean`](Papers/arxiv_2405_03823/StochasticDynamics.lean): Stochastic pattern presentations (Sec. 3.3): `stochSynapseSeq`, `Measurable`/`MemLp`/`Integrable` properties, stationary expectation limit (`tendsto_integral_stochSynapseSeq_binary`), derived step-`n` independence (`indepFun_stochSynapseSeq_forcing`), variance recurrence and steady-state limit (`variance_stochSynapseSeq_succ`, `tendsto_variance_stochSynapseSeq_binary`), small-`ε` asymptotics (`steadyStateVar_isBigO_sq`), normalized Frobenius fluctuation norm (`normalizedFrobeniusNorm_fluctuationMatrix_pmf`), and a canonical `Measure.infinitePi` non-uniform witness (`exists_nonuniform_steadyState_witness`).
- [`DreamingAndExperiments.lean`](Papers/arxiv_2405_03823/DreamingAndExperiments.lean): Dreaming mechanism and heterogeneous experiments (Sec. 4, Sec. 5): correlation matrix definiteness (`patternCorrelationMatrix_posDef_of_linearIndependent`), `CFC.sqrt` dreaming kernel factorization (`dreamingKernel_eq_rotatedPattern`, `rotatedPattern_orthonormal_sum`, `dreamingKernel_mulVec_pattern`), field normalization erratum and repair (`dreamingNormFactorLiteral_counterexample`, `norm_div_dreamingNormFactor_eq_sqrt`), strong-field trajectory convergence (`tendsto_dreamingTotalField_normalized`, `tendsto_expect_dreamingTrajectory_near`), two- and multi-family convergence (`mixedHebbKernel_eq_weightedHebbKernel`, `tendsto_integral_stochSynapseSeq_mixed`, `familyMixedHebbKernel_eq_weightedHebbKernel`, `tendsto_integral_stochSynapseSeq_familyMixed`), Mattis magnetization bounds (`mattisMagnetization_mem_Icc`, `mattisMagnetization_eq_one_iff`), power-law convergence (`powerLawPMF`, `tendsto_integral_stochSynapseSeq_powerLaw`), and an `N = 2, K = 2` witness.

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2405_03823
```

## Formalization Notes

The items below record localized mathematical discrepancies in `Arxiv-NEURCOMP-D-24-00105-Source.tex` (`arXiv:2405.03823v3`), verified by formal counterexamples in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the corresponding repaired results used throughout the formalization.

### 1. Single-pattern discrete recursion exponent (`Arxiv-NEURCOMP-D-24-00105-Source.tex:316`, `sec:discrete`)

- **Compiled source statement (`arXiv:2405.03823v3`)**: Starting from the recurrence $J_{ij}^{(n+1)} = (1 - \varepsilon) J_{ij}^{(n)} + \varepsilon c$ (`fix`, line 309), line 316 writes
  $$J_{ij}^{(n+1)} = (1 - \varepsilon)^n J_{ij}^{(0)} + \varepsilon c \sum_{k=0}^n (1 - \varepsilon)^k.$$
- **Discrepancy & formal counterexample**: Advancing $n + 1$ steps from $J_{ij}^{(0)}$ multiplies the initial state by $(1 - \varepsilon)^{n+1}$ rather than $(1 - \varepsilon)^n$; the difference between the true value and the literal printed formula is $-\varepsilon (1 - \varepsilon)^n J_{ij}^{(0)}$ (`Papers.arxiv_2405_03823.singlePattern_line316_error_eq`). At $n = 0$, $\varepsilon = 1/2$, $J_0 = 1$, and $c = 0$, `Papers.arxiv_2405_03823.singlePattern_line316_counterexample` proves that the two expressions are unequal ($1/2 \neq 1$).
- **Sharp repair**: The corrected closed form `Papers.arxiv_2405_03823.discreteSynapseSeq_const_succ_eq` replaces $(1 - \varepsilon)^n$ by $(1 - \varepsilon)^{n+1}$, and `Papers.arxiv_2405_03823.discreteSynapseSeq_const_tendsto` / `discreteSynapseSeq_const_tendsto_of_timeScales` recover the downstream steady-state limit $c = \xi_i^1 \xi_j^1 \tanh \beta$ unconditionally whenever $|1 - \varepsilon| < 1$.

### 2. Master-equation transition kernel index set (`Arxiv-NEURCOMP-D-24-00105-Source.tex:669,686`, `sec:appA`)

- **Compiled source statement (`arXiv:2405.03823v3`)**: Line 669 writes the coupling factor in the synchronous transition kernel as an unrestricted product over all pairs $(l, m)$:
  $$w_{N,\beta}(\boldsymbol{\sigma}', \boldsymbol{J}' \to \boldsymbol{\sigma}, \boldsymbol{J}) = \prod_{l,m} \frac{1}{2}\big[1 + \tanh(\beta J_{lm}\sigma'_l\sigma'_m)\big] \prod_{i} \frac{1}{2}\big[1 + \sigma_i \tanh(\beta \sum_j J'_{ij}\sigma'_j + \beta h_i)\big],$$
  while line 686 states normalization $\sum_{\boldsymbol{\sigma}' \in \Sigma_N} \sum_{\boldsymbol{J}' \in \mathcal{J}_N} w_{N,\beta}(\boldsymbol{J}, \boldsymbol{\sigma} \to \boldsymbol{J}', \boldsymbol{\sigma}') = 1$, where $\mathcal{J}_N$ is the space of $N \times N$ symmetric zero-diagonal matrices (line 120) parameterized by the $\binom{N}{2}$ upper-triangular entries $l < m$ (line 180).
- **Discrepancy & formal counterexample**: Because the literal all-pairs product `Papers.arxiv_2405_03823.allPairsTransitionKernel` introduces $N^2$ factors of $1/2$ instead of $\binom{N}{2}$ (including $N$ diagonal factors $l = m$ and double-counting $l > m$), at $\beta = 0$ its total sum over $\Sigma_N \times \mathcal{J}_N$ equals $2^{\binom{N}{2}} \cdot 2^{-N^2}$ (`Papers.arxiv_2405_03823.allPairsTransitionKernel_sum_zero`). This equals $1/2 \neq 1$ for $N = 1$ (`Papers.arxiv_2405_03823.allPairsTransitionKernel_sum_ne_one_of_one`), $1/8 \neq 1$ for $N = 2$ (`Papers.arxiv_2405_03823.allPairsTransitionKernel_sum_ne_one_of_two`), and differs from $1$ for every $N > 0$ (`Papers.arxiv_2405_03823.allPairsTransitionKernel_sum_ne_one_of_pos`).
- **Sharp repair**: Restricting the coupling product to independent upper-triangular pairs `UpperPair N` ($l < m$) in `Papers.arxiv_2405_03823.pavlovTransitionKernel` yields exact positivity (`pavlovTransitionKernel_pos`), unit total probability mass (`pavlovTransitionKernel_sum_eq_one`), and all master-equation moment equations (`pavlovTransitionKernel_expect_spin`, `pavlovTransitionKernel_expect_coupling`, `masterEquation_rhs_spin`, `masterEquation_rhs_coupling`).

### 3. Dreaming total-field normalization factor (`Arxiv-NEURCOMP-D-24-00105-Source.tex:503`, `sec:dreaming`)

- **Compiled source statement (`arXiv:2405.03823v3`)**: Line 503 sets $V^{(n)} = \sqrt{N} / \|\boldsymbol{H}^{(n)}\|$ so that the rescaled field satisfies $\|\boldsymbol{H}^{(n)} / V^{(n)}\| = \sqrt{N}$ in the update rule `eq:J_dream` (line 499).
- **Discrepancy & formal counterexample**: With the literal reciprocal `Papers.arxiv_2405_03823.dreamingNormFactorLiteral`, dividing $\boldsymbol{H}$ by $V = \sqrt{N}/\|\boldsymbol{H}\|$ produces norm $\|\boldsymbol{H}\|^2 / \sqrt{N}$. For $N = 2$ and $\boldsymbol{H} = (2, 2)$, `Papers.arxiv_2405_03823.dreamingNormFactorLiteral_counterexample` proves $V = 1/2$ and $\|\boldsymbol{H} / V\| = 4\sqrt{2} \neq \sqrt{2}$.
- **Sharp repair**: `Papers.arxiv_2405_03823.dreamingNormFactor` uses $V = \|\boldsymbol{H}\| / \sqrt{N}$, which satisfies $\|\boldsymbol{H} / V\| = \sqrt{N}$ for every $N > 0$ and $\boldsymbol{H} \neq 0$ (`Papers.arxiv_2405_03823.sum_sq_div_dreamingNormFactor_eq`, `Papers.arxiv_2405_03823.norm_div_dreamingNormFactor_eq_sqrt`) and delivers the downstream strong-field convergence results (`tendsto_dreamingTotalField_normalized`, `tendsto_expect_dreamingTrajectory_near`).

### 4. Alternating 2-pattern and cyclic $K$-pattern discrete recurrences (`Arxiv-NEURCOMP-D-24-00105-Source.tex:775,788,811,817`, `sec:appB`)

- **Compiled source statements (`arXiv:2405.03823v3`)**:
  - Line 775 prints $J_{ij}^{(2n)} = (1 - \varepsilon)^{2n} J_{ij}^{(0)} + \varepsilon [c_1 + (1 - \varepsilon) c_2] \sum_{k=0}^{n-1}(1 - \varepsilon)^{2k}$ under even steps $c_1$ ($n \equiv 0 \pmod{2}$) and odd steps $c_2$ ($n \equiv 1 \pmod{2}$).
  - Line 788 writes $\lim_{n\to\infty} J_{ij}^{(n)} = \frac{1}{2}(J_{ij,\texttt{even}}^{(\infty)} + J_{ij,\texttt{odd}}^{(\infty)}) = \frac{1}{2}(c_1 + c_2)$.
  - Line 811 prints $J_{ij}^{(Kn)} = (1 - \varepsilon)^{Kn} J_{ij}^{(0)} + \varepsilon \big[\sum_{\mu=1}^K c_\mu (1 - \varepsilon)^{\mu - 1}\big] \sum_{\eta=0}^{n-1} (1 - \varepsilon)^{K\eta}$ (and writes $c_M$ / "$M$ patterns" for $c_K$ / $K$ at lines 804 and 832).
  - Line 817 equates $\lim_{n\to\infty} J_{ij}^{(Kn)}$ directly to $\frac{1}{K}\sum_{\mu=1}^K \xi_i^\mu \xi_j^\mu \tanh \beta$ before taking $\varepsilon \to 0^+$ or averaging over phases.
- **Discrepancies & formal counterexamples**:
  - Because $c_1$ is applied first ($n = 0 \to 1$) and $c_2$ second ($n = 1 \to 2$), the coefficient in $J_{ij}^{(2n)}$ is $(1 - \varepsilon)c_1 + c_2$ rather than $c_1 + (1 - \varepsilon)c_2$; `Papers.arxiv_2405_03823.twoPattern_line775_counterexample` refutes line 775 at $n = 1$ whenever $\varepsilon \neq 0$ and $c_1 \neq c_2$.
  - For fixed $\varepsilon \in (0, 2)$ and $c_1 \neq c_2$, the even and odd subsequences converge to distinct limits $((1 - \varepsilon)c_1 + c_2)/(2 - \varepsilon)$ and $(c_1 + (1 - \varepsilon)c_2)/(2 - \varepsilon)$, so the unaveraged sequence $n \mapsto J_{ij}^{(n)}$ has no limit (`Papers.arxiv_2405_03823.twoPattern_raw_not_tendsto`).
  - Similarly, in one full $K$-cycle, pattern $\mu \in \{0, \dots, K - 1\}$ experiences $K - 1 - \mu$ remaining contraction factors $(1 - \varepsilon)$ rather than $\mu$; `Papers.arxiv_2405_03823.kPattern_line811_counterexample` refutes line 811 at $K = 2, n = 1$ whenever $\varepsilon \neq 0$ and $c_0 \neq c_1$.
  - For fixed $\varepsilon \in (0, 2)$ and $c_0 \neq c_1$, the cycle-0 phase limit `kPatternPhaseLimit 2 c 0 ε` differs from $\frac{1}{2}(c_0 + c_1)$ (`Papers.arxiv_2405_03823.kPattern_line817_counterexample`).
- **Sharp repairs**: Exact closed forms (`twoPattern_even_eq`, `twoPattern_odd_eq`, `kPattern_cycle_eq`) and subsequence limits (`twoPattern_even_tendsto`, `twoPattern_odd_tendsto`, `kPattern_phase_tendsto`) establish the exact arithmetic phase-average identity (`twoPattern_phaseAverage_eq`, `kPattern_phase_average_eq`), unconditional Cesàro convergence to $\frac{1}{K}\sum_{\mu} c_\mu$ for all $\varepsilon \in (0, 2)$ (`twoPattern_cesaro_tendsto`, `kPattern_cesaro_tendsto`), and convergence of each individual phase limit as $\varepsilon \to 0^+$ (`twoPattern_even_limit_tendsto_nhdsGT`, `twoPattern_odd_limit_tendsto_nhdsGT`, `kPattern_phase_limit_tendsto_nhdsGT`).
