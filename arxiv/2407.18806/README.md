# Exploiting Device Heterogeneity in Grant-Free Random Access: A Data-Driven Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Algorithm 5 loop-bound indexing off-by-one (`tvt.tex:433–438`, `arXiv:2407.18806v1`)**:
   In Algorithm 5 (Section V.A, *Construction of Greedy Allocation Matrix $\mathbf{A}_h$*), the
   matrix $\mathbf{A}$ is initialized to $\mathbf{0}_{N \times K}$ and filled by two 1-indexed
   loops: `for i = 1..N-K: A_{i,1} = 1` (lines 433–435) and `for k = 2..K: A_{N-k+1,k} = 1`
   (lines 436–438). For $k \in \{2, \dots, K\}$, the row index $N - k + 1$ ranges over
   $\{N - K + 1, \dots, N - 1\}$, so the two loops together only assign rows $1, \dots, N - 1$ and
   leave row $N$ (the most active device under the sorted probability vector $\mathbf{p}$)
   identically zero. Consequently, the literal Algorithm 5 matrix fails the row-stochasticity
   constraint $\sum_{k=1}^K A_{N,k} = 1$ and does not lie in $\mathcal{H}$.
   - **Formalized counterexample**: `Papers.arxiv_2407_18806.greedyAllocLiteral`,
     `Papers.arxiv_2407_18806.greedyAllocLiteral_lastRow_eq_zero`, and
     `Papers.arxiv_2407_18806.not_mem_allocSimplex_greedyAllocLiteral` in
     `Papers/arxiv_2407_18806/ErrorModels.lean` (proved under standard Lean axioms for every
     $N \ge 1$).
   - **Formalization**: Shifting the loop bounds so that the $N - K + 1$ least-active devices
     ($1 \le i \le N - K + 1$) share slot $1$ and the $K - 1$ most-active devices receive
     dedicated slots via $A_{N - k + 2, k} = 1$ for $2 \le k \le K$ matches the prose description
     in Section V.A (`tvt.tex:425`) and restores simplex feasibility, binarity, and zero contention
     in every dedicated slot (`Papers.arxiv_2407_18806.greedyAlloc`,
     `Papers.arxiv_2407_18806.greedyAlloc_mem_allocSimplex`,
     `Papers.arxiv_2407_18806.otherNoSelectProb_greedyAlloc_dedicated`).

## Source & Attribution

- **Title**: *Exploiting Device Heterogeneity in Grant-Free Random Access: A Data-Driven Approach*
- **Author(s)**: Alix Jeannerot, Malcolm Egan, Jean-Marie Gorce
- **Copyright**: Copyright © 2024 Alix Jeannerot, Malcolm Egan, Jean-Marie Gorce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.18806 (`arXiv:2407.18806v1`); DOI: https://doi.org/10.1109/TVT.2024.3396825; *IEEE Transactions on Vehicular Technology*, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical results, algorithms, error models, and worked examples of `arXiv:2407.18806v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **System Model & Expected Throughput (`Section II` & `Section III.A`, Eq. (1)–(8))**: Binary device activity profiles $\mathbf{X} \in \{0, 1\}^N$, independent heterogeneous Bernoulli product distributions $\mathbf{X} \sim \mathrm{Ber}(\mathbf{p})$ and leave-one-out marginals, the multi-antenna control-channel signal model $\mathbf{Y}^t = \mathbf{S}\mathbf{H}^t + \mathbf{W}^t$, the Euclidean allocation matrix space $\mathbb{R}^{N \times K}$ with compact convex feasible row-simplex $\mathcal{H}$, instantaneous per-device and network throughput $T_i(\mathbf{A}; \mathbf{X})$ and $T^{\mathbf{X}}(\mathbf{A})$, expected throughput $T(\mathbf{A}; P)$ and $T(\mathbf{A}; \mathbf{p})$, the multilinear closed-form formula under independent Bernoulli activity, normalized throughput $T^N(\mathbf{A}; \mathbf{p})$, and existence of optimal allocations in $\mathcal{H}$.
- **Non-Convexity, Greedy Allocation, and Detection Error Models (`Section III.B` & `Section V`, Eq. (18)–(19))**: Upper bounds $T(\mathbf{A}; \mathbf{p}) \le \sum_{i=1}^N p_i$ and $T^N(\mathbf{A}; \mathbf{p}) \le 1$ (when $\sum_i p_i > 0$), non-convexity and non-concavity of $T(\cdot; \mathbf{p})$ on $\mathcal{H}$, existence of strictly non-binary global maximizers when $0 < p_i < 1/2$ (including in the $N = 3, K = 2$ contention regime), Algorithm 5 greedy allocation $\mathbf{A}_h$ (including the literal loop-bound counterexample `not_mem_allocSimplex_greedyAllocLiteral` and repaired feasible `greedyAlloc`; see `## Formalization Notes`), multi-start best-of-$M$ downlink candidate selection, the symmetric bit-flipping error model $\hat{p}_i = p_i + p_{\mathrm{flip}} - 2 p_{\mathrm{flip}} p_i$, and the asymmetric miss-detection model $\hat{p}_i = (1 - p_{\mathrm{miss}}) p_i$.
- **Stochastic Throughput Gradient & Algorithm 2 (`Section III.B`, Eq. (9)–(12))**: Per-device and network stochastic gradient estimators $g_n(\mathbf{A}; \mathbf{X})$ and $g(\mathbf{A}; \mathbf{X})$, exact Euclidean gradient and unbiasedness theorems $\nabla_{\mathbf{A}} T(\mathbf{A}; P) = \mathbb{E}_{\mathbf{X} \sim P}[g(\mathbf{A}; \mathbf{X})]$, closed-form gradient under independent Bernoulli activity, Bouligand tangent-cone projection and variational inequality characterization of stationary allocations (including universal stationarity of uniform slotted ALOHA), and the error-free projected stochastic gradient ascent algorithm (Algorithm 2).
- **Bias Mitigation, Importance Weighting, and Algorithms 3–4 (`Section IV`, Eq. (13)–(17))**: Complete analytical verification of Example 1 ($N = 3, K = 2$, $\mathbf{p} = [0.3, 0.4, 0.9]$, $\hat{\mathbf{p}} = [0.9, 0.4, 0.3]$) showing both sub-ALOHA throughput ($0.55 < 0.581875 = 931/1600$) and $> 35\%$ relative throughput degradation ($6/17 \approx 35.29\%$), the Kushner–Yin biased SGA decomposition into expected gradient, gradient bias $\beta^{t+1}$, zero-mean martingale difference $\partial \mathbf{M}^{t+1}$, and minimum-norm projection reflection $\mathbf{Z}^{t+1}$, the importance weight $w(\mathbf{x}) = P(\mathbf{x}) / \hat{P}(\mathbf{x})$ with $\frac{0}{0} = 0$, the exact importance-sampling unbiasedness identity $\mathbb{E}_{\hat{\mathbf{X}} \sim \hat{P}}[w(\hat{\mathbf{X}}) g(\mathbf{A}; \hat{\mathbf{X}})] = \nabla_{\mathbf{A}} T(\mathbf{A}; P)$, Algorithm 3, and Algorithm 4 with clipped perturbed priors and step-size stability bound.
- **Almost Sure Convergence (`Section IV.C`, Theorem 1 & `Appendix A`, Eq. (20)–(23))**: Normal cone $N_{\mathcal{H}}(\mathbf{A})$ and Marchaud projected gradient-ascent differential inclusion, strict Lyapunov property of $-T(\cdot; P)$, semialgebraicity of $\mathcal{S}(P)$ and unconditional finiteness of stationary throughput values via Nash cell decomposition (`VariationalSard`), verification of Kushner–Yin conditions A.5.2.1–A.5.2.5, uniform $L^2$ martingale-difference noise bounds and almost sure series convergence, unconditional pathwise ODE tracking, unconditional almost sure convergence $\lim_{t \to \infty} \mathrm{dist}(\mathbf{A}^t(\omega), \mathcal{S}) = 0$ of Algorithm 3 iterates under Robbins–Monro step sizes and finite importance weights (Theorem 1), pointwise convergence on finite stationary sets, the error-free Algorithm 2 convergence corollary, i.i.d. `ProbabilityTheory.iIndepFun` specializations, and an infinite i.i.d. Bernoulli instantiation proving full almost-sure pointwise convergence on Example 1.

Empirical Monte Carlo throughput curves (`Section V`, Figs. 2–5) are numerical simulations rather than formal mathematical theorems and are out of scope; the underlying error channels and baseline algorithms are formalized in `ErrorModels.lean`. One minor loop-bound indexing off-by-one in Algorithm 5 (`tvt.tex:433–438`) is documented with a formal counterexample and adjusted formulation in `## Formalization Notes`.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II, Eq. (1)–(5); Section III.A, Eq. (6)–(8) | `Papers/arxiv_2407_18806/Model.lean` | `ActivityProfile`, `bernoulliJointDist`, `controlChannelOutput`, `AllocMatrix`, `allocSimplex`, `uniformAlloc`, `deviceThroughput`, `instThroughput`, `expectedThroughput`, `closedFormThroughput`, `expectedThroughput_eq_closedFormThroughput`, `exists_maximizer_expectedThroughput` |
| Section III.B (`non-convexity`, `non-binary` $\mathbf{A}^*$); Section V.A–C, Algorithm 5, Eq. (18)–(19) | `Papers/arxiv_2407_18806/ErrorModels.lean` | `expectedThroughput_le_sum_prob`, `normalizedThroughput_le_one`, `not_convexOn_expectedThroughput`, `not_concaveOn_expectedThroughput`, `exists_nonBinary_maximizer_expectedThroughput`, `exists_nonBinary_maximizer_expectedThroughputDist`, `greedyAllocLiteral`, `not_mem_allocSimplex_greedyAllocLiteral`, `greedyAlloc`, `bestCandidateAlloc`, `symmetricErrorProb`, `asymmetricErrorProb` |
| Section III.B, Eq. (9)–(12), Algorithm 2 | `Papers/arxiv_2407_18806/Gradient.lean` | `deviceGradEst`, `stochGradEst`, `hasGradientAt_expectedThroughputDist`, `hasGradientAt_expectedThroughput`, `closedFormGradient`, `IsStationaryAlloc`, `isStationaryAlloc_iff_variational`, `uniformAlloc_isStationaryAllocDist`, `sgaUnweightedStep`, `sgaUnweightedIter` |
| Section IV.A–D, Example 1, Eq. (13)–(17), Algorithms 3–4 | `Papers/arxiv_2407_18806/BiasAndWeighting.lean` | `example1_errOpt_lt_aloha`, `example1_relative_degradation_gt_35_percent`, `norm_smul_sgaProjReflection_le`, `gradBiasDist`, `sgaUnweightedStep_eq_biased_decomp`, `importanceWeightDist`, `expected_weightedGradEst_eq_expectedGradient`, `sgaWeightedIter`, `perturbedActivityProb`, `clippedImportanceWeight`, `sgaClippedIter`, `norm_sgaClippedStepDist_sub_le` |
| Appendix A, Eq. (20)–(23) (Lyapunov & differential inclusion) | `Papers/arxiv_2407_18806/ProjectedInclusion.lean` | `allocNormalCone`, `projectedThroughputInclusion`, `stationaryAllocSetDist`, `isDiffInclusionLyapunovOn_neg_expectedThroughputDist`, `exists_stepsize_approx_diffInclusionSolOn_in_allocSimplex` |
| Appendix A & Example 1 (semialgebraicity & stationary-set finiteness) | `Papers/arxiv_2407_18806/StationarySet.lean` | `isStationaryAllocDist_iff_row_le`, `isSemialgebraic_preimage_stationaryAllocSetDist`, `finite_expectedThroughputDist_image_stationaryAllocSetDist`, `exists_mem_tendsto_of_finite_of_tendsto_infDist_of_step_zero`, `finite_stationaryAllocSet_example1` |
| Appendix A, conditions A.5.2.1–A.5.2.5 (martingale & pathwise ODE tracking) | `Papers/arxiv_2407_18806/Convergence.lean` | `weightedNoiseIncrementDist`, `sgaWeightedStepDist_eq_unbiased_decomp`, `isMartingaleDifference_weightedNoiseProcessDist`, `ae_exists_tendsto_weightedNoiseSum_of_weightedProcess`, `exists_subseq_tendsto_stationaryAllocSetDist_of_tendsto_weightedNoiseSum`, `tendsto_infDist_stationaryAllocSetDist_of_tendsto_weightedNoiseSum`, `tendsto_step_dist_zero_of_sgaWeightedIterDist` |
| Section IV.C, Theorem 1 & Algorithm 2 corollary | `Papers/arxiv_2407_18806/ConvergenceTheorem.lean` | `sgaWeightedProcess_ae_infDist_stationarySet`, `sgaWeightedProcess_ae_exists_subseq_tendsto_stationarySet`, `sgaWeightedProcess_ae_tendsto_stationary_of_finite`, `sgaUnweightedProcess_ae_infDist_stationarySet`, `sgaWeightedProcess_ae_infDist_stationarySet_of_iIndepFun`, `exists_sgaWeightedProcess_ae_tendsto_stationarySet_witness` |
| Root re-export | `Papers/arxiv_2407_18806.lean` | Re-exports all modules in `Papers.arxiv_2407_18806` |
