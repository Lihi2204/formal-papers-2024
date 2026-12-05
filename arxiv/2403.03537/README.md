# On the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests (`arXiv:2403.03537`)

Lean 4 (`v4.36.0`) formalization of K. V. Harsha, Jithin Ravi, and Tobias Koch, *On the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests* (`arXiv:2403.03537`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

- **Boundary positivity in `ENNReal`**: In Condition 4 of Definition 1 (`divdef`), boundary sequences $T_n \to T' \in \partial \mathcal{P}(\mathcal{Z})$ may have $D(T_n \Vert R) \to +\infty$. Formulating boundary positivity in `ℝ≥0∞` via `ENNReal.ofReal` (`ennreal_ofReal_liminf_pos_iff`) handles both finite positive limits and $+\infty$ uniformly, and `divergenceExt` extends $D$ to $\overline{\mathcal{P}}(\mathcal{Z})$ via `ENNReal.ofReal` `liminf`.
- **Non-vacuous Type-II error bounds**: Theorem 8 (`divergence_test_achievability`, `divergence_test_converse`) and Corollary 10 explicitly include $0 < \beta_n(\mathcal{C}_n^D(r_n))$ so that $-\ln \beta_n(\mathcal{C}_n^D(r_n))$ is never vacuously zeroed by Lean's convention `Real.log 0 = 0`.
- **Local Fisher invariance**: Following the remark after Corollary 10 in the source paper, `invariant_divergence_test_achievability` and `invariant_divergence_test_converse` are proved under `IsLocallyInvariantAt` ($\bm{A}_{D,\mathbf{P}} = \eta_P \bm{\Sigma}_{\mathbf{P}}$ at $P$), which strictly generalizes global `IsInvariantDivergence`.
- **Conditional $O(\ln n)$ remainder**: `divergence_test_O_log_of_sqrt_rate` in `SecondOrderAsymptotics.lean` establishes the $O(\ln n)$ third-order remainder conditionally on an $O(n^{-1/2})$ null tail approximation rate.

## Source & Attribution

- **Title**: *On the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests*
- **Author(s)**: K. V. Harsha, Jithin Ravi, Tobias Koch
- **Copyright**: Copyright © 2025 K. V. Harsha, Jithin Ravi, Tobias Koch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03537 (`arXiv:2403.03537`); DOI: https://doi.org/10.1109/tit.2025.3588194; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers every compiled definition, lemma, proposition, theorem, and corollary in `main.tex` (up to `\end{document}`, including `intro.tex`, `model.tex`, `results.tex`, `Simulations.tex`, `part1proof.tex`, `part2proof.tex`, and `apdxA_divcon.tex`–`apdxE_type.tex`), inside `namespace Papers.arxiv_2403_03537`:

- **Divergence tests and second-order asymptotics (Theorem 8)**: For any smooth information-geometric divergence $D$ on the interior probability simplex $\mathcal{P}(\mathcal{Z})$ ($|\mathcal{Z}| = k \ge 2$) and any Type-I error bound $\epsilon \in (0, 1)$, the divergence test $\mathcal{C}_n^D(r) = \{ z^n : D(\tilde{P}_{z^n} \Vert P) < r \}$ achieves the first-order Neyman–Pearson exponent $\beta'_D = D_{\mathrm{KL}}(P \Vert Q)$ and has exact second-order term
  $$\beta''_D = -\sqrt{\mathbf{c}^{\mathsf{T}} \bm{A}_{D,\mathbf{P}}^{-1} \mathbf{c}}\,\sqrt{\mathsf{Q}^{-1}_{\chi^2_{\bm{\lambda}, k-1}}(\epsilon)},$$
  with third-order remainder $O(\max\{\delta_n \sqrt{n}, \ln n\})$ (and $O(\ln n)$ when the null convergence rate satisfies $\delta_n = O(n^{-1/2})$, such as for $\alpha$-divergences, KL divergence, and squared Mahalanobis distances).
- **Invariant divergences and the Hoeffding test (Corollary 10)**: Whenever $\bm{A}_{D,\mathbf{P}} = \eta \bm{\Sigma}_{\mathbf{P}}$ (including $f$-divergences with $f''(1) > 0$, KL divergence, $\chi^2$-divergence, $\alpha$-divergences, and Rényi divergences of order $\alpha > 0$, $\alpha \neq 1$), $\beta''_D$ collapses to $-\sqrt{V_{\mathrm{KL}}(P \Vert Q)\,\mathsf{Q}^{-1}_{\chi^2_{k-1}}(\epsilon)}$.
- **Comparison with Neyman–Pearson and dimension scaling (Proposition 12, Proposition 13)**: Every divergence test is strictly suboptimal at second order compared to the Neyman–Pearson test ($\beta''_D < \beta''_{\mathrm{NP}}$), and $\mathsf{Q}^{-1}_{\chi^2_{k-1}}(\epsilon)$ increases strictly with the alphabet size $k$.
- **Non-invariant divergences and bidirectional superiority (`Section IV`)**: Formalization of the second-order term ratio $\rho(P, Q, \epsilon)$ comparing $\mathcal{C}_n^D(r)$ against the Hoeffding test, proof that $\rho(P, Q, \epsilon) = 1$ for invariant divergences, proof that whenever the null spectrum $\bm{\lambda}$ is non-constant there exist alternatives $Q_1 \neq P$ with $\rho(P, Q_1, \epsilon) < 1$ and $Q_2 \neq P$ with $\rho(P, Q_2, \epsilon) > 1$, and explicit instantiation on the $k = 3$ squared Mahalanobis divergence at $P = (0.15, 0.6, 0.25)$ and $\epsilon = 0.02$.

The numerical plots in `results.tex` (`Fig. 1`) and `Simulations.tex` (`Figs. 2–8`) are visual illustrations of the analytic quantile inequalities and ratio comparisons formalized above and are not separately rendered.

## Module Map

| Module | Role |
|:--- |:--- |
| `Papers/arxiv-2403.03537.lean` | Root umbrella exporting all formalization modules |
| `Papers/arxiv-2403.03537/SimplexGeometry.lean` | Interior simplex `PosPMF k`, chart $\Xi \subset \mathbb{R}^{k-1}$, Fisher metric $\bm{\Sigma}_{\mathbf{R}}$, covariance $\bm{\Sigma}_{\mathbf{R}}^{-1}$, $D_{\mathrm{KL}}$, $V_{\mathrm{KL}}$, $d_{\chi^2}$, log-ratio vector $\mathbf{c}$ |
| `Papers/arxiv-2403.03537/Divergence.lean` | Smooth simplex divergences (Definition 1), Hessian $\bm{A}_{D,\mathbf{R}}$, boundary `liminf` extension, invariance (Definition 3), Lemma 14, Lemma 17 |
| `Papers/arxiv-2403.03537/GeneralizedChiSquare.lean` | Generalized chi-square laws $\chi^2_{\mathbf{w}, \mathbf{k}}$ and $\chi^2_{\mathbf{w}, m}$ (Definition 6), Gaussian quadratic-form bridge, atomlessness, quantile inversion |
| `Papers/arxiv-2403.03537/QuantileBounds.lean` | Local Lipschitz regularity of $\mathsf{Q}^{-1}_{\chi^2_{\mathbf{w}, m}}$ and $\sqrt{\mathsf{Q}^{-1}_{\chi^2_{\mathbf{w}, m}}}$, quantile comparisons, Proposition 13 |
| `Papers/arxiv-2403.03537/MethodOfTypes.lean` | Empirical distributions $\tilde{P}_{z^n}$, type sets $\mathcal{P}_n$, type classes $\mathcal{T}(\tilde{P})$, Cover–Thomas counting and likelihood bounds |
| `Papers/arxiv-2403.03537/EmpiricalCLT.lean` | Stochastic orders $o_P$ and $O_P$, quadratic stochastic Taylor expansion (Proposition 22), empirical simplex CLT (`Appendix A`) |
| `Papers/arxiv-2403.03537/Examples.lean` | $f$-divergences, KL, $\chi^2$, $\alpha$-divergences, Rényi divergences, Bregman divergences, squared Mahalanobis distances (`Section II-C`, `Section IV`) |
| `Papers/arxiv-2403.03537/AsymptoticNull.lean` | Acceptance regions $\mathcal{A}_n^D(r)$, Type-I/II errors $\alpha_n, \beta_n$, null convergence and uniform Pólya tail approximation (Lemma 7) |
| `Papers/arxiv-2403.03537/EllipsoidOptimization.lean` | Divergence-ball / ellipsoid sandwiches (Lemma 16, Lemma 20), KKT minimization (Lemma 18), lattice type rounding (Lemma 21) |
| `Papers/arxiv-2403.03537/SecondOrderAsymptotics.lean` | Minimum threshold asymptotics (Lemma 19), main achievability and converse (Theorem 8), Corollary 10, conditional $O(\ln n)$ remainder (`divergence_test_O_log_of_sqrt_rate`), Proposition 12 |
| `Papers/arxiv-2403.03537/SimulationComparison.lean` | Second-order ratio $\rho(P, Q, \epsilon)$, invariance unit ratio, bidirectional strict superiority, concrete $k = 3$ witness at $P = (0.15, 0.6, 0.25)$, $\epsilon = 0.02$ |

## Source Correspondence

| Source Reference | Lean Declaration(s) |
|:--- |:--- |
| `intro.tex` (`\eqref{eq:kl}`, `\eqref{eq:divergence_var}`, lines 98–105) | `klSimplex`, `klVariance`, `IsLittleOInProb`, `IsBigOInProb` |
| `model.tex` (`\eqref{eq:domaindef}`, `\eqref{eq:covsigmain1}`, lines 19–24, 167–184) | `PosPMF`, `simplexChartDomain`, `simplexFisherMatrix`, `divergenceAcceptSet`, `divergenceTypeIError`, `divergenceTypeIIError` |
| `model.tex` (Definition 1 `divdef`, `\eqref{eq:matrixa}`, Definition 3 `invariancediv`) | `IsSimplexDivergence`, `divergenceMatrix`, `divergenceExt`, `IsInvariantDivergence`, `IsNonInvariantDivergence` |
| `model.tex` (`\eqref{eq:fdiv}`–`\eqref{eq:mahadiv}`) | `fSimplexDiv`, `klSimplex_eq_fSimplexDiv`, `chiSqSimplex_eq_fSimplexDiv`, `alphaSimplexDiv`, `renyiSimplexDiv`, `bregmanSimplexDiv`, `mahalanobisSimplexDiv` |
| `results.tex` (Definition 6 `genchisrv`) | `genChiSquaredMeasure`, `genChiSquaredUnitMeasure`, `genChiSqTail`, `genChiSqInvTail` |
| `results.tex` (Lemma 7 `convgdiv`, `\eqref{eq:betdiv}`) | `tendstoInDistribution_scaledDivStat`, `exists_uniform_nullDivTail_bound` |
| `results.tex` (Theorem 8 `divergence`, `\eqref{eq:achiev}`–`\eqref{eq:soterm}`) | `secondOrderCoeff`, `divergence_test_achievability`, `divergence_test_converse`, `divergence_test_first_order_limit`, `divergence_test_second_order_limit` |
| `results.tex` (Corollary 10 `inv_divergence`, `\eqref{eq:achieva}`–`\eqref{eq:achievsmd}`) | `invariant_divergence_test_achievability`, `invariant_divergence_test_converse`, `divergence_test_O_log_of_sqrt_rate` |
| `results.tex` (Proposition 12 `lem:chi-normal`, `\eqref{eq:qsotgnp}`) | `neymanPearsonSecondOrderCoeff_lt_secondOrderCoeff` |
| `results.tex` (Proposition 13 `chis_coro`) | `chiSqInvTail_lt_succ` |
| `part1proof.tex` (Lemma 14 `pinskercon`, Lemma 16 `lemmaball`, Lemma 17 `ctaylor`, Lemma 18 `lemmaoptm`) | `norm_sub_posPMFCoord_isBigO_sqrt`, `divBall_subset_closedQuadBall_eventually`, `klSimplex_sub_taylor_isBigO_cube`, `ellipsoidOptPMF_mem_closedQuadBall`, `le_klLinearApprox_of_mem_closedQuadBall` |
| `part2proof.tex` (Lemma 19 `spectrum`, Lemma 20 `lemmaballw`, Lemma 21 `type`) | `minFeasibleThreshold_asymptotic`, `closedQuadBall_subset_divBall_eventually`, `exists_empiricalType_approx_ellipsoidOpt` |
| `apdxA_divcon.tex` (Proposition 22 `rvprop`, `\eqref{eq:covsigma}`, `\eqref{eq:typecd}`) | `stochastic_taylor_two`, `simplexCovMatrix`, `tendstoInDistribution_sqrt_smul_empiricalCoordVec_sub` |
| `Simulations.tex` (`\eqref{eq:ratiodh}`, Section IV comparisons, `Fig. 2(a)`) | `secondOrderRatio`, `secondOrderRatio_eq_one_of_isInvariantDivergence`, `exists_secondOrderRatio_lt_one_and_one_lt`, `exists_simMahalanobis_bidirectional_witness` |
