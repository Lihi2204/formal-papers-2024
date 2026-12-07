# A Phase Transition in Sampling from Restricted Boltzmann Machines

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A phase transition in sampling from Restricted Boltzmann Machines*
- **Author(s)**: Youngwoo Kwon, Qian Qin, Guanyang Wang, Yuchen Wei
- **Copyright**: Copyright © 2024 Youngwoo Kwon, Qian Qin, Guanyang Wang, Yuchen Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08423 (`arXiv:2410.08423v1`); DOI: https://doi.org/10.1214/25-aap2265
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

A Restricted Boltzmann Machine (RBM) on binary bipartite configurations $(y_v, y_h) \in \{0, 1\}^n \times \{0, 1\}^{n'}$ with weight matrix $W \in \mathbb{R}^{n \times n'}$ and biases $a \in \mathbb{R}^n$, $b \in \mathbb{R}^{n'}$ defines the Boltzmann distribution
$$P_{W, a, b}(y) = \frac{1}{Z_{W, a, b}} \exp\!\left(\sum_{i, j} y_v(i)\, W_{i j}\, y_h(j) + \sum_i a_i\, y_v(i) + \sum_j b_j\, y_h(j)\right),$$
sampled by alternating block-Gibbs updates of the visible and hidden layers (`rbmGibbsKernel`, `rbmVisibleUpdatePMF_coord_eq_one`, `rbmHiddenUpdatePMF_coord_eq_one`).

In the symmetric zero-bias homogeneous Curie–Weiss-type bipartite model ($n = n'$, $a = b = 0$, $W_{i j} = c / n$ for $c \in \mathbb{R}$), the alternating Gibbs chain $(Y_t)_{t \ge 0}$ projects via the empirical layer averages $s_v, s_h : \{0, 1\}^n \times \{0, 1\}^n \to \Omega_n = \{j / n : 0 \le j \le n\}$ to an auxiliary reversible Markov chain $(X_t)_{t \ge 0}$ on $\Omega_n$ (`gibbsKernel c n`) with transition law $X_{t + 1} \mid X_t = x \sim n^{-1}\mathrm{Bin}(n, \sigma(c x))$ and stationary distribution $\pi_{c, n}(\{x\}) \propto \binom{n}{n x} (1 + e^{c x})^n$ (`gibbsStationary c n`).

Let $x_\star \approx 1.278$ (`xStar`, `xStar_approx`) be the unique real root of $x e^x / (1 + e^x) = 1$, and set
$$c_\star = -1 - x_\star - e^{x_\star} \approx -5.87 \qquad (\text{`cStar`, `cStar_approx`}).$$
The $1/4$-total-variation mixing time $\tau(K_{c, n})$ (`tau (gibbsKernel c n) (gibbsStationary c n)`) undergoes a sharp three-regime phase transition (`phase_transition`):

1. **Fast mixing (`c > cStar`)**: $\tau(K_{c, n}) = O(\log n)$ as $n \to \infty$ (`tau_fast_mixing`), proved by combining local monotone uniform-vector coupling contraction near the unique fixed point $x_c^*$ of $m_c(x) = \sigma(c x)$ (`exists_coupling_contraction`) with a global Lyapunov drift inequality (`exists_drift_condition`) to establish geometric convergence (`exists_geometric_convergence`) — extending logarithmic mixing throughout $(c_\star, -2]$ where the classical one-step contraction condition $\|W\|_1 \|W^\top\|_1 = c^2 < 4$ fails.
2. **Slow mixing (`c < cStar`)**: there exists $\psi_c > 0$ such that $\tau(K_{c, n}) \ge e^{\psi_c n} / 8$ for all $n \ge 1$ (`tau_slow_mixing`), proved via instability $m_c'(x_c^*) < -1$ (`deriv_dynMap_fixedPoint_lt_neg_one`) and sub-Gaussian Hoeffding concentration around the repelling deterministic dynamics (`exists_slow_mixing_tv_lower`).
3. **Critical polynomial mixing (`c = cStar`)**:
   - **Lower bound**: for every $\gamma \in (0, 1/4)$, $\tau(K_{c_\star, n}) \ge 2 n^\gamma$ for all sufficiently large $n$ (`tau_critical_lower`), derived from algebraic slow decay $|m_{c_\star}^{2 t}(x) - x_{c_\star}^*| \ge |x - x_{c_\star}^*| / (2 t)$ (`exists_nhds_dynMap_cStar_even_lower`) and $2 t$-step concentration (`gibbsKernel_cStar_even_abs_ge_le`).
   - **Upper bound**: $\tau(K_{c_\star, n}) = O(n^5)$ as $n \to \infty$ (`tau_critical_upper`), proved by extending $\pi_{c_\star, n}$ via the Gamma function to $\omega_n : [0, 1] \to \mathbb{R}$ (`omegaCont`), bounding $\frac{\mathrm{d}^2}{\mathrm{d}x^2} \log \omega_n(x) < 800$ for $n > 20$ via trigamma series bounds (`deriv_deriv_log_omegaCont_lt`), deducing a three-set isoperimetric inequality (`gibbsStationary_cStar_isoperimetry`), combining it with two-step close coupling (`probTvDist_gibbsKernel_cStar_sq_le`) and Cheeger's inequality (`cheeger_gibbsKernel_sq`) to lower-bound the spectral gap of $K_{c_\star, n}^2$ by $\Omega(n^{-4})$ (`spectralGapSq_cStar_ge`), and bounding total variation via $L^2(\pi_{c_\star, n})$ decay (`probTvDist_comp_gibbsKernel_cStar_pow_le`).

By the de-initialization total-variation sandwich (`tau_rbmGibbsKernel_homog_sandwich`), all four mixing regimes transfer directly to the full bipartite alternating Gibbs sampler `rbmGibbsKernel (homogWeight c n) 0 0` (`rbmGibbsKernel_homog_phase_transition`).

## Section-to-Module Mapping

| Source section (`RBMv0.tex`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 1.1 | `Papers/arxiv_2410_08423/Defs.lean` | `RBMConfig`, `rbmEnergy`, `rbmPartition`, `rbmMeasure`, `rbmVisibleUpdatePMF`, `rbmHiddenUpdatePMF`, `rbmVisibleUpdatePMF_coord_eq_one`, `rbmHiddenUpdatePMF_coord_eq_one`, `rbmGibbsKernel` |
| Section 1.2 (`\label{subsec:setup}`, Remark 1) | `Papers/arxiv_2410_08423/Defs.lean`, `Papers/arxiv_2410_08423/RBMAndHoeffding.lean`, `Papers/arxiv_2410_08423/PhaseTransition.lean` | `matrixL1Norm`, `homogWeight`, `OmegaState`, `gibbsKernel`, `gibbsStationary`, `gibbsKernel_isReversible`, `gibbsKernel_invariant`, `rbmGibbsKernel_invariant`, `probTvDist_gibbsKernel_even_le_rbm`, `probTvDist_rbmGibbsKernel_succ_le_gibbsKernel_even`, `rbmLayerCov_pos_of_pos`, `rbmLayerCov_neg_of_neg`, `rbmLayerJoint_real_singleton`, `rbmLayerJoint_log_crossRatio`, `tau_rbmGibbsKernel_homog_sandwich` |
| Section 1.3 | `Papers/arxiv_2410_08423/Defs.lean`, `Papers/arxiv_2410_08423/DynamicSystem.lean`, `Papers/arxiv_2410_08423/RBMAndHoeffding.lean`, `Papers/arxiv_2410_08423/PhaseTransition.lean` | `xStar`, `existsUnique_xStar`, `xStar_spec`, `xStar_approx`, `cStar`, `cStar_approx`, `mixingTime`, `tau`, `mixingTime_eq_sup_forall_ge`, `mixingTime_gibbsKernel_le_ceil_logb_mul_tau`, `coe_mixingTime_rbmGibbsKernel_homog`, `phase_transition`, `rbmGibbsKernel_homog_phase_transition` |
| Section 2.1 & Appendix A | `Papers/arxiv_2410_08423/DynamicSystem.lean`, `Papers/arxiv_2410_08423/RBMAndHoeffding.lean` | `dynMap`, `fixedPoint`, `dynMixingTime`, `eq_fixedPoint_of_dynMap_eq`, `existsUnique_fixedPoint_Icc`, `abs_deriv_dynMap_fixedPoint_lt_one`, `deriv_dynMap_sq_mem_Ico`, `dynMixingTime_isBigO_log`, `deriv_dynMap_fixedPoint_lt_neg_one`, `exists_dynMixingTime_eq_top`, `fixedPoint_cStar`, `deriv_dynMap_cStar_fixedPoint`, `deriv_dynMap_cStar_and_sq_fixedPoint`, `abs_deriv_dynMap_fixedPoint_eq_one_iff`, `deriv_dynMap_cStar_sq_lt_one`, `exists_nhds_dynMap_cStar_even_lower`, `dynMixingTime_cStar_lt_top`, `dynMixingTime_cStar_lower`, `proposition_dynamic`, `gibbsKernel_Ioo_ge`, `sum_gibbsKernel_mul_abs_sub_dynMap_le` |
| Section 3 & Appendix B.1 | `Papers/arxiv_2410_08423/FastMixing.lean` | `fcn`, `uniVecMeasure`, `coupledChain`, `exists_coupling_contraction`, `driftLyapunov`, `exists_drift_condition`, `exists_geometric_convergence`, `tau_fast_mixing` |
| Section 4 | `Papers/arxiv_2410_08423/SlowAndCriticalLower.lean` | `exists_slow_mixing_tv_lower`, `tau_slow_mixing` |
| Section 5.1 & Appendix B.2.1 | `Papers/arxiv_2410_08423/SlowAndCriticalLower.lean` | `gibbsKernel_cStar_even_abs_ge_le`, `criticalNhds`, `omegaCriticalNhds`, `gibbsKernel_cStar_even_min_max_tail_le`, `eventually_critical_even_tv_ge_quarter`, `tau_critical_lower` |
| Section 5.2.1 | `Papers/arxiv_2410_08423/SpectralConductance.lean` | `l2Norm`, `MemL2Zero`, `spectralGapSq`, `densityRatio`, `probTvDist_comp_gibbsKernel_pow_le`, `conductanceSq`, `cheeger_gibbsKernel_sq`, `IsThreePartition`, `conductanceSq_ge_of_close_coupling_and_isoperimetry` |
| Section 5.2.2–5.2.4 & Appendix B.2.2 | `Papers/arxiv_2410_08423/CriticalUpper.lean` | `probTvDist_gibbsKernel_cStar_sq_le`, `omegaCont`, `critical_second_deriv_limit_nonpos`, `deriv_deriv_log_omegaCont_lt`, `iteratedDeriv_two_log_omegaCont_lt`, `gibbsStationary_cStar_isoperimetry`, `probTvDist_comp_gibbsKernel_cStar_pow_le`, `tau_critical_upper` |

## Shared Carriers Reused

- Logistic sigmoid: `Real.sigmoid` and `unitInterval.sigmoid` (`Mathlib.Analysis.SpecialFunctions.Sigmoid`)
- Binomial distribution and sub-Gaussian MGF: `ProbabilityTheory.binomial` (`Mathlib.Probability.Distributions.Binomial`) and `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` (`Mathlib.Probability.Moments.SubGaussian`)
- Normalized total variation distance $\sup_A |Q_1(A) - Q_2(A)|$: `ProbabilityTheory.probTvDist` (`PaperLib.Probability.StatisticalMechanics.LocalSpecification`)
- Markov kernels, invariance, reversibility, conductance, spectral gap, and Cheeger's inequality: `ProbabilityTheory.Kernel`, `Kernel.ofPMF`, `Kernel.Invariant`, `Kernel.IsReversible`, `Kernel.conductance` / `Kernel.bottleneckRatio`, `Kernel.spectralGap` (`TauCeti.Probability.Kernel.Invariance`, `PaperLib.Probability.MarkovChain.Conductance`, `PaperLib.Probability.MarkovChain.CheegerMixing`)
- Gamma, digamma, and polygamma functions: `Real.Gamma`, `Real.digamma`, `Real.polygamma` (`Mathlib.Analysis.SpecialFunctions.Gamma.Basic`, `TauCeti.Analysis.SpecialFunctions.Gamma.Real`, `PaperLib.Analysis.SpecialFunctions.Polygamma`)
- Asymptotic growth notation: `Asymptotics.IsBigO` (`Mathlib.Analysis.Asymptotics.Defs`)

## Formalization Notes

No mathematical errata were found: all numbered theorems, propositions, lemmas, algorithms, and remarks hold verbatim as stated in `RBMv0.tex`. Minor typographical slips inside the source prose and intermediate proof displays are resolved directly in the Lean proofs without altering any statement:

- Matrix column-sum norm (`RBMv0.tex` line 160): writes `|W_{ij}|` in the definition of `‖A‖_1`; formalized as `|A i j|` in `matrixL1Norm`.
- Coupled chain step index (`RBMv0.tex` lines 402 and 1523): writes `W_{n+1}` for the step-(t+1) uniform random vector in `F_{c,n}^{t+1}(x; W)`; formalized with step index `W t` in `coupledChain`.
- Repelling-regime proof displays (`RBMv0.tex` lines 508, 521, and 552): omit the minus sign in `\exp[-2n(\kappa - 1)^2 \epsilon^2]`, whereas lines 533–556 carry the minus sign; proved with the negative exponent in `exists_slow_mixing_tv_lower`.
- Critical dynamical lower bound (`RBMv0.tex` line 1396): invokes the local neighborhood bound `\label{lem:m2t}` directly for arbitrary `x ∈ [0, 1] \ {x_{c_⋆}^*}`; `dynMixingTime_cStar_lower` first enters the neighborhood via `tendsto_iterate_dynMap_cStar` and injectivity of `dynMap cStar`.
- Weighted geometric contraction rate (`RBMv0.tex` lines 1601–1608): defines `\rho_c` using `L_{c,n}` and omits the positive denominator on line 1607 before taking an `n`-independent upper bound `< 1`; `exists_weighted_contraction_params` selects an explicit `n`-independent `ρ_c ∈ (0, 1)`.
