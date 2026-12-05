# Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks (`arXiv:2408.11178v2`)

Lean 4 formalization of *Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks* by Zheng Bian, Jeroen S. W. Lamb, and Tiago Pereira (`arXiv:2408.11178v2`, compiled source `reduction_CMP_f2.tex`), inside `namespace Papers.arxiv_2408_11178` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: Zheng Bian, Jeroen S. W. Lamb, and Tiago Pereira, *Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks*, `arXiv:2408.11178v2` (*Communications in Mathematical Physics*, DOI: https://doi.org/10.1007/s00220-025-05335-0), compiled source `reduction_CMP_f2.tex`.

During the Lean 4 formalization under standard Lean axioms, six mathematical statement discrepancies were identified in compiled expressions of `reduction_CMP_f2.tex` (`arXiv:2408.11178v2`). In each case below, the paper's own proof derivation points directly to the sharp amended statement formalized in `Papers/arxiv_2408_11178/`, and a compiling counterexample to the literal printed formula on the paper's canonical mathematical carriers (`UnitAddCircle`, `AddCircle.haarAddCircle`, `SimpleGraph.starGraph`, `ProbabilityTheory.chungLuMeasure`, and `ProbabilityTheory.gaussianReal`) is verified under standard Lean axioms in `Papers/arxiv_2408_11178/ErrataCounterexamples.lean` and `Papers/arxiv_2408_11178/ErrataPowerLawCounterexamples.lean`.

---

### Item 1: Sign in the Haar Space Average of $h_\omega$ (`reduction_CMP_f2.tex`, line 294)

- **Compiled location**: Section 1.2.1 (line 294), compared with Example 1.2 (Equation (3), line 248) and line 306 (`arXiv:2408.11178v2`).
- **Note**: Equation (3) (line 248) defines the pairwise coupling on $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ by
  $$h_\omega(x, y) = \sin(2\pi y) - \sin(2\pi x) - \frac{\omega}{3.6}.$$
  Integrating in the second variable $y$ against Haar probability measure $\mathrm{Leb}_{\mathbb{T}}$ gives
  $$\int_{\mathbb{T}} h_\omega(z^t, x)\,\mathrm{d}x = -\sin(2\pi z^t) - \frac{\omega}{3.6},$$
  whereas line 294 prints $+\sin(2\pi z^t) - \boldsymbol{\omega}_1^t / 3.6$. Note that the fluctuation formula on line 306 ($\xi^t(\boldsymbol{\omega}, x) = \frac{\alpha}{L}\sum_{j=2}^N \sin(2\pi x_j^t)$) already uses the $-\sin(2\pi z^t)$ integral so that the $-\sin(2\pi z^t)$ terms cancel in $z^{t+1} = f_{\alpha, \boldsymbol{\omega}_1^t}(z^t) + \xi^t(\boldsymbol{\omega}, x)$.
- **Counterexample**: `Papers.arxiv_2408_11178.errata_item1_integral_exampleCoupling_ne` (`ErrataCounterexamples.lean`) evaluates at $\omega = 0$ and $z = 1/4 \in \mathbb{T}$ ($\alpha = 1/4$), where $\int_{\mathbb{T}} h_0(1/4, y)\,\mathrm{d}y = -1 \ne +1$ and the resulting one-step reduced hub map values on `UnitAddCircle` differ by $1/2 \bmod 1 \ne 0$.
- **Amended formalization**: `integral_exampleCoupling_haarAddCircle` (`FourierBadSets.lean`), `exampleNetworkOrbit_starGraph_succ_zero`, and `exampleStarFluctuation_eq_avg_circleSin` (`MainTheorems.lean`).

---

### Item 2: Finite Time-Window Inequality Direction, $t_0$-Dependence, Linear $C^4$-Norm Scaling, and Bounded Mean Degree $w_n$ in Theorem C(ii) (`reduction_CMP_f2.tex`, lines 377, 595–617, 1617–1620)

- **Compiled location**: Section 1.2.4, Theorem A(ii) (lines 377–380); Section 1.3.3, Theorem C(ii) (lines 595–617); and Appendix A, Theorem A.2(ii) (lines 1617–1620 vs. proof lines 1646–1660, `arXiv:2408.11178v2`).
- **Statement discrepancies**:
  1. **Window length upper bound vs. lower bound and $t_0$-dependence**: Theorem A(ii) (line 377), Theorem C(ii) (line 613), and Theorem A.2(ii) (line 1619) write $T \ge \exp(L^{1-2\kappa})$ (resp. $T \ge \exp(\Delta^{1-2\kappa})$), and Theorem A.2(ii) (lines 1617–1620) quantifies $\forall t_0 \in \mathbb{N}$ outside a single exceptional set $E$ of measure $\asymp L^\kappa \exp(-L^{1-2\kappa})$. In the proof (lines 1646 and 1659–1660), the union bound over $t \in I_{t_0}^T = \{t_0, \dots, t_0 + T - 1\}$ bounds the exceptional probability by $4 T D \exp(-\frac{1}{2} L \varepsilon_b^2)$ and evaluates at $T = \exp(L^{1-2\kappa})$, which holds monotonically for every window of length $1 \le T \le \exp(L^{1-2\kappa})$ with an exceptional set depending on $(t_0, T)$. Over arbitrarily long horizons $T \to +\infty$ (or simultaneously across all $t_0 \in \mathbb{N}$), independent 3-step noise blocks on the four-contraction star network drive all $L$ leaves simultaneously into $\{y \in \mathbb{T} : \sin(2\pi y) \ge 1/2\}$ infinitely often almost surely, forcing $\mathrm{Prob}(\sup_{t \in \mathbb{N}} |\xi^t| \le 3 L^{-\kappa} \alpha) = 0$ both for the per-node noise star/hub dynamics (`exampleStarFluctuation`, `exampleHubFluctuation`) and for the shared-noise skew-product formulation (`starFluctuation`).
  2. **Linear $K$ vs. quadratic $K^2$ scaling**: Line 1620 writes $\max_{t \in I_{t_0}^T} |\xi_m| \le L^{-\kappa} \alpha K^2$ under $\sup_\omega \|h(\omega, \cdot, \cdot)\|_{C^4} \le K$. Because $\xi_m$ is homogeneous of degree $1$ in $h$, rescaling $h_c(z, y) = c \sin(2\pi y)$ as $c \downarrow 0$ gives $|\xi_m| = \alpha c |\sin(2\pi x_2)|$ while $L^{-\kappa} \alpha K_c^2 = O(\alpha c^2) \ll \alpha c$, violating the bound at $t = 0$ with Haar probability $\ge 2/3$. Using linear scaling in $\alpha K$ makes $\varepsilon_b = \frac{30}{\alpha K}\varepsilon$ invariant under $C^4$ rescaling and matches line 1660.
  3. **Bounded mean expected degree $w_n = O(1)$ for the exponent range of Theorem C(ii)**: Theorem C (lines 595–617) assumes a Chung–Lu power-law network as in Theorem B ($w_n = o(N^{\lambda_{\mathrm{ldn}}/(\beta-1)})$) and states in Item (ii) that $|\xi_i^t| \le 3 \alpha \Delta^{-\kappa}$ holds for every $\kappa \in (0, \min\{1/2, 1 - \lambda_{\mathrm{ldn}}, \lambda_{\mathrm{ldn}}\frac{\beta-2}{\beta-1}\})$. Controlling the non-low-degree neighbor drift $\alpha(1 - \nu_n) C_0 \lesssim N^{-\lambda_{\mathrm{ldn}}\frac{\beta-2}{\beta-1}} w_n^{\beta-2}$ by $\Delta_n^{-\kappa} \asymp N^{-\kappa/(\beta-1)}$ requires $N^{-\lambda_{\mathrm{ldn}}\frac{\beta-2}{\beta-1}} w_n^{\beta-2} \ll N^{-\kappa/(\beta-1)}$, which holds across the full interval $\kappa < \lambda_{\mathrm{ldn}}\frac{\beta-2}{\beta-1}$ when $w_n = O(1)$ (`∀ᶠ n in atTop, w n ≤ w₁`), whereas for unbounded $w_n = 2 N^{5/16} = o(N^{3/8})$ at $\beta = 3$, $\lambda_{\mathrm{ldn}} = 3/4$, and $\kappa = 7/32 \in (0, 1/4)$, the non-low-degree drift at hub $0$ has order $N^{-1/16} \gg N^{-7/64} \asymp 3\Delta_n^{-\kappa}$ with Chung–Lu probability $\ge 1 - 2 N^{-1/5}$, forcing $\mathrm{Prob}(\forall i \in \mathcal{H}_{\Delta_n}, |\xi_i^0| \le 3 \Delta_n^{-\kappa}) \le 15/16 < 1 - \exp(-\Delta_n^{1-2\kappa})$.
- **Verified counterexamples**: `Papers.arxiv_2408_11178.errata_item2a_window_prob_le_pow`, `Papers.arxiv_2408_11178.errata_item2a_long_window_and_t0_counterexample`, `Papers.arxiv_2408_11178.errata_item2a_exampleStar_window_prob_le_pow`, `Papers.arxiv_2408_11178.errata_item2a_exampleStar_and_hub_long_window_counterexample`, and `Papers.arxiv_2408_11178.errata_item2b_inhomogeneous_K_sq_counterexample` (`ErrataCounterexamples.lean`), and `Papers.arxiv_2408_11178.errata_item2c_unbounded_w_long_window_counterexample` (`ErrataPowerLawCounterexamples.lean`).
- **Amended formalization**: `star_absContShadowing_window_le` and `star_absContShadowing_long_window` (`ContractionShadowing.lean`), `theoremA_long_window`, `theoremC_long_window`, and `theoremC_powerLaw_network` (`MainTheorems.lean`).

---

### Item 3: Quadratic $C^4$-Norm Denominator $450 / K^2$ in Theorem 2.4 (`reduction_CMP_f2.tex`, line 764)

- **Compiled location**: Section 2.1, Theorem 2.4 (line 764), compared with Lemma 2.14 (line 969), proof line 994, and Theorem 2.18 (line 1070, `arXiv:2408.11178v2`).
- **Note**: Line 764 prints the exponential rate constant in Theorem 2.4 as
  $$c(\omega) = \frac{450}{\sup_{t \in \mathbb{N}} \|h(\theta^t\omega, \cdot, \cdot)\|_{C^4}}$$
  (and omits the prefactor $4$ in $\rho = 4 D \exp(\cdots)$), whereas Lemma 2.14 (line 969), line 994 of the proof of Theorem 2.4, and Theorem 2.18 (line 1070) all derive
  $$\rho(\varepsilon, \omega) = 4 D(\varepsilon, \omega) \exp\left(-L \frac{450 \varepsilon^2}{\alpha^2 \sup_{t \in \mathbb{N}} \|h(\theta^t\omega, \cdot, \cdot)\|_{C^4}^2}\right)$$
  with the squared $C^4$ norm in the denominator (coming from substituting $\varepsilon_b = \frac{30 \varepsilon}{\alpha K}$ into $\exp(-\frac{1}{2} L \varepsilon_b^2)$ on lines 983–986). Without squaring the $C^4$ norm, setting $L = 1$, $h_A(z, y) = A \sin(2\pi y)$, $\alpha_A = A^{-1}$, and $\varepsilon = 1/2$ satisfies all hypotheses of Theorem 2.4 with invariant fluctuation $\xi^t = \sin(2\pi x_2^t)$ exceeding $1/2$ on asymptotic frequency $\ge 2/3$, while $4 D \exp(-(1/4) A^2 \cdot 450 / K_A) \to 0$ as $A \to +\infty$.
- **Verified counterexamples**: `Papers.arxiv_2408_11178.errata_item3_haar_abs_circleSin_gt_half` and `Papers.arxiv_2408_11178.errata_item3_unsquared_K_counterexample` (`ErrataCounterexamples.lean`).
- **Amended formalization**: `star_reduction_theorem` and `star_reduction_theorem_sSup` (`StarReduction.lean`).

---

### Item 4: Chung–Lu Power-Law Locally Star-Like Asymptotics (`reduction_CMP_f2.tex`, lines 582, 1445, 1474, 1503)

- **Compiled location**: Section 1.3.3, Theorem B (lines 578–583); Section 3.2, Theorem 3.7 (lines 1436–1452 and Step I line 1474); and Lemma 3.9 (lines 1501–1510, `arXiv:2408.11178v2`).
- **Statement discrepancies**:
  1. **Discrete hub-degree floor $O(n^{-1/(\beta-1)} \log n)$ and the heavy-tailed regime $\lambda_{\mathrm{ldn}}(\beta - 2) \ge 1$**: Theorem B (line 582) and Theorem 3.7 (line 1445) state $1 - \nu = O(n^{-\lambda_{\mathrm{ldn}}\frac{\beta-2}{\beta-1}} w^{\beta-2})$ for every $\beta > 2$ and $\lambda_{\mathrm{ldn}} \in (0, 1)$. Since each hub $i \in \mathcal{H}_\Delta$ has degree $k_i \asymp m \asymp n^{1/(\beta-1)}$, even a single non-low-degree neighbor of hub $i$ forces $1 - \nu_i \ge 1 / k_i \asymp n^{-1/(\beta-1)}$; in addition, the concentration step in Step III (lines 1523–1532) contributes $O((n^{-1/(\beta-1)} \log n)^{1/2})$ unless refined via upper-tail concentration on non-low-degree neighbors, which still leaves an irreducible $O(n^{-1/(\beta-1)} \log n)$ Chernoff floor. When $\beta > 3$ and $\lambda_{\mathrm{ldn}}(\beta - 2) > 1$ (e.g. $\beta = 16/5$, $\lambda_{\mathrm{ldn}} = 19/20$, $w = 2$), vertices $1$ and $2$ are both hubs/non-low-degree vertices and are adjacent with Chung–Lu probability $\asymp m^2 / (n w) \asymp n^{-1/11} \gg n^{-1/5}$, forcing $1 - \nu \ge \frac{1}{2} n^{-5/11} \gg n^{-57/110}$. Including the $O(n^{-1/(\beta-1)} \log n)$ term gives a bound valid for all $\beta > 2$, and the printed bound holds unchanged whenever $\lambda_{\mathrm{ldn}}(\beta - 2) < 1$ (in particular for all $2 < \beta \le 3$).
  2. **Hub count $M \asymp w^{\beta-1}$ vs. $M \sim w^{\beta-1}$**: Theorem B (line 582) writes $M \sim w^{\beta-1}$ ($\lim M / w^{\beta-1} = 1$ per line 575), whereas Theorem 3.7 (line 1445) and Step I of its proof (line 1474) establish $M \sim c_{\mathrm{hub}}^{-(\beta-1)} \left(\frac{\beta-2}{\beta-1}\right)^{\beta-1} (\lambda_{\mathrm{hub}}^{-(\beta-1)} - 1) w^{\beta-1} \asymp w^{\beta-1}$ (requiring $w$ bounded away from $0$, or $w \to +\infty$ to dominate additive discretization/concentration terms, with prefactor generally $\ne 1$).
  3. **Lower-scale condition $m = o(n w)$ in Lemma 3.9**: Lemma 3.9 (line 1503) asserts $\sum_{i=1}^n w_i \sim n w$ under the explicit hypotheses of Theorem 3.7 ($m = c_{\mathrm{hub}} n^{1/(\beta-1)}$, $w = o(n^{\lambda_{\mathrm{ldn}}/(\beta-1)})$). Without a lower bound preventing $w$ from decaying faster than $m / n$ (for example $\beta = 3$, $m = n^{1/2}$, $w = n^{-1}$), one has $n w = 1$ whereas $\sum_{i=1}^n w_i \ge w_1 = m = n^{1/2} \to +\infty$, and Chung–Lu admissibility ($\max_i w_i^2 \le \sum_k w_k$) also requires $m^2 \le \sum_k w_k$. Assuming $m / (n w) \to 0$ (in particular $w \ge w_0 > 0$) restores both $\sum_{i=1}^n w_i \sim n w$ and eventual Chung–Lu admissibility.
- **Verified counterexamples**: `Papers.arxiv_2408_11178.errata_item4a_heavy_tail_not_locallyStarLike`, `Papers.arxiv_2408_11178.errata_item4b_hubCount_not_asymptotic_w_pow`, and `Papers.arxiv_2408_11178.errata_item4c_sum_weights_not_asymptotic_nw` (`ErrataPowerLawCounterexamples.lean`).
- **Amended formalization**: `tendsto_sum_powerLawWeight_div`, `powerLaw_locallyStarLike_theorem`, and `powerLaw_locallyStarLike_of_mul_lt_one` (`PowerLawGraph.lean`).

---

### Item 5: Exponent $(\beta - 2)/(\beta - 1)$ vs. $(\beta - 1)/(\beta - 2)$ in Theorem C(iii) (`reduction_CMP_f2.tex`, lines 620 and 1716)

- **Compiled location**: Section 1.3.3, Theorem C(iii) (line 620) and Appendix A.2, Proof of Theorem C (line 1716 vs. line 1714, `arXiv:2408.11178v2`).
- **Note**: Lines 620 and 1716 print the Gaussian CDF shift bound as
  $$s_1 = O\left(N^{-\frac{1 - \lambda_{\mathrm{ldn}}}{\beta - 1}} + N^{-\lambda_{\mathrm{ldn}} \frac{\beta - 1}{\beta - 2}} w^{\beta - 2}\right)$$
  with the inverted fraction $(\beta - 1)/(\beta - 2)$ in the second exponent. Line 1714 immediately preceding line 1716 proves
  $$|s_1| \le \alpha_i 2\pi \frac{17}{3}\alpha \frac{\delta}{\Delta} + \alpha \Delta_0^{-1} (1 - \nu_i) k_i \frac{17}{6};$$
  substituting $k_i \le \Delta_0$ and Theorem B's star-like defect bound $1 - \nu_i \le 1 - \nu = O(N^{-\lambda_{\mathrm{ldn}}\frac{\beta - 2}{\beta - 1}} w^{\beta - 2})$ (lines 582, 604, 1445) gives the exponent $-\lambda_{\mathrm{ldn}}\frac{\beta - 2}{\beta - 1}$ rather than $-\lambda_{\mathrm{ldn}}\frac{\beta - 1}{\beta - 2}$. At $\beta = 3$, $\lambda_{\mathrm{ldn}} = 1/4$, $w = 2$, the actual non-low-degree neighbor term on Chung–Lu graphs has order $N^{-1/8}$ with high probability, which is not $O(N^{-3/8} + N^{-1/2})$.
- **Counterexample**: `Papers.arxiv_2408_11178.errata_item5_exponent_not_bigO` (`ErrataPowerLawCounterexamples.lean`).
- **Amended formalization**: `theoremC_gaussian_fluctuation` and `theoremC_powerLaw_network` (`MainTheorems.lean`).

---

### Item 6: Variance Factor $1 / L$ in Theorem A.2(iii) (`reduction_CMP_f2.tex`, line 1623)

- **Compiled location**: Appendix A, Theorem A.2(iii) (line 1623), compared with proof line 1691 and Section 1.2.4, Theorem A(iii) (line 384, `arXiv:2408.11178v2`).
- **Note**: Line 1623 defines $F_L$ in Theorem A.2(iii) as the cumulative distribution function of the normal distribution with mean $0$ and variance $\alpha^2 \left[\int_{\mathbb{T}} \phi^2\,\mathrm{d}m - \left(\int_{\mathbb{T}} \phi\,\mathrm{d}m\right)^2\right]$, omitting the factor $1/L$. Both Theorem A(iii) (line 384, variance $\alpha^2 / (2L)$) and the final display of the proof of Theorem A.2(iii) (line 1691, $\Phi_{\mathcal{N}(0, \sigma^2 / L)}$) include the $1/L$ variance scaling of an empirical mean of $L$ independent centered observables. Without the $1/L$ factor, for the circle system at $\alpha = 1$, $t = 0$, and $s = -1/4$, $\mathrm{Prob}(\xi^0 \le -1/4) \le 2\exp(-L/50) \to 0$ whereas $F_{\mathcal{N}(0, 1/2)}(-1/4 - c_1(L)) - c_2(L) \to F_{\mathcal{N}(0, 1/2)}(-1/4) > 0$.
- **Counterexample**: `Papers.arxiv_2408_11178.errata_item6_unscaled_variance_gaussian_counterexample` (`ErrataCounterexamples.lean`).
- **Amended formalization**: `star_absContShadowing_gaussian_fluctuation` (`ContractionShadowing.lean`).

## Source & Attribution

- **Title**: *Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks*
- **Author(s)**: Zheng Bian, Jeroen S. W. Lamb, Tiago Pereira
- **Copyright**: Copyright © 2025 Zheng Bian, Jeroen S. W. Lamb, Tiago Pereira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11178 (`arXiv:2408.11178v2`); DOI: https://doi.org/10.1007/s00220-025-05335-0; *Communications in Mathematical Physics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes the mathematical definitions, constructions, intermediate lemmas, propositions, corollaries, and main theorems (Theorems A, B, and C, Theorems 2.4, 2.18, 3.3, 3.7, and A.2, Corollaries 3.5 and 3.10, Proposition 2.9, Lemmas 2.8, 2.11, 2.12–2.14, 2.19–2.22, 3.6, and 3.9, and Example 1.2) on canonical circle/torus (`UnitAddCircle`, `AddCircle.haarAddCircle`), graph (`SimpleGraph V`, `SimpleGraph.starGraph`), Chung–Lu random graph (`ProbabilityTheory.chungLuMeasure`), random dynamical system (`Dynamics.IsUniformContractionRDS`), and Gaussian (`ProbabilityTheory.gaussianReal`, `ProbabilityTheory.cdf`) carriers.
- **Statement repairs**: Six compiled mathematical discrepancies in `reduction_CMP_f2.tex` (`arXiv:2408.11178v2`)—the sign in the Haar integral display on line 294, finite time-window direction, $C^4$-norm homogeneity, and bounded mean expected degree $w_n$ in Theorems A(ii), C(ii), and A.2(ii), the quadratic $450/K^2$ denominator in Theorem 2.4, discrete hub-degree concentration and weight-scale conditions in Theorem B / Theorem 3.7 / Lemma 3.9, the $(\beta - 2)/(\beta - 1)$ exponent in Theorem C(iii), and the $1/L$ variance factor in Theorem A.2(iii)—are formalized in their sharp amended forms alongside compiling counterexamples to the literal printed expressions; see `## Formalization Notes`.
- **Numerical illustrations**: Empirical simulation histograms and return-map plots (Figures 2–7 in Sections 1.2–1.3) illustrate the analytical theorems above and are outside theorem scope; the analytical four-contraction map family of Figure 1 (Example 1.2) is formalized in `FourierBadSets.lean` and `MainTheorems.lean`.

## Module Map

### Shared Prerequisites in `PaperLib/`

- `PaperLib/Dynamics/Ergodic/RandomDynamicalSystem/Basic.lean`: Random dynamical system cocycles, skew-product Markov transition kernels, stationary measures, and coding maps.
- `PaperLib/Dynamics/Ergodic/RandomDynamicalSystem/Letac.lean`: Letac's backward contraction principle and uniqueness of stationary probability measures for i.i.d. uniform contractions on compact metric spaces.
- `PaperLib/Dynamics/Ergodic/RandomDynamicalSystem/ContractionErgodic.lean`: Breiman's ergodic theorem and uniform almost-sure empirical-measure typicality across all initial conditions for contracting random dynamical systems.
- `PaperLib/Dynamics/Ergodic/RandomDynamicalSystem/Product.lean`: Finite-product uniform contraction random dynamical systems and stationary product measures.
- `PaperLib/Probability/Combinatorics/ChungLu.lean`: Chung–Lu inhomogeneous random graphs on `SimpleGraph V`, subset-degree Chernoff tail inequalities, and simultaneous degree concentration.

### Paper Formalization in `Papers/arxiv_2408_11178/`

- `Papers/arxiv_2408_11178.lean`: Top-level umbrella module re-exporting the formalization.
- `NetworkDynamics.lean`: Hub and low-degree vertex sets (`hubSet`, `lowDegSet`), locally star-like graphs (`starLikeIndexAt`, `IsLocallyStarLike`), coupled network dynamics (`networkStep`, `networkOrbit`), reduced hub dynamics (`effCoupling`, `reducedHubStep`, `reducedHubOrbit`), hub/star mean-field fluctuations (`hubFluctuation`, `starFluctuation`), asymptotic visit frequencies (`visitFreq`), and $\varepsilon$-reduction (`AdmitsEpsReductionAt`, `AdmitsEpsReductionWithFreq`).
- `FourierBadSets.lean`: Smooth two-torus observables (`IsTorusC4`, `torusC4Norm`), $C^4$ Fourier coefficient decay (`IsTorusC4.decay_multiIndex`), Hoeffding exponential volume bounds for bad sets (`badSet`, `measureReal_badSet_le`), Portmanteau asymptotic visit-frequency bounds (`limsup_visitFreq_badSet_le`), and Example 1.2 (`exampleContraction`, `exampleCoupling`).
- `SineBerryEsseen.lean`: Haar moments of `circleSin`, normal-CDF perturbation transfer (`measureReal_le_mem_Icc_of_perturbation_and_kolmogorov`), and the explicit $8 / \sqrt{L}$ Berry–Esseen bound (`abs_measureReal_avg_circleSin_sub_cdf_gaussianReal_le`) via Esseen's smoothing inequality.
- `StarDecomposition.lean` & `StarReduction.lean`: Three-part star fluctuation decomposition ($\zeta_d, \zeta_h, \zeta_\ell$), shadowing/high-mode/low-mode lemmas (`abs_starZetaD_le`, `norm_starZetaH_le`, `starZetaL_badFreq_le`), Theorem 2.4 (`star_reduction_theorem`, `star_reduction_theorem_sSup`), and single-mode specializations (`star_singleMode_reduction_theorem`, `star_singleMode_window_measureReal_le`).
- `LocallyStarLikeDecomposition.lean` & `LocallyStarLikeReduction.lean`: Four-part locally star-like fluctuation decomposition ($\zeta_{i,d}, \zeta_{i,c}, \zeta_{i,h}, \zeta_{i,\ell}$), Lemmas 2.19–2.22 (`abs_lslZetaD_le`, `abs_lslZetaC_le`, `norm_lslZetaH_le`, `lslZetaL_badFreq_le`), Theorem 2.18 (`locallyStarLike_reduction_theorem`, `locallyStarLike_reduction_theorem_sSup`), and single-mode bounds (`locallyStarLike_singleMode_reduction_theorem`, `locallyStarLike_singleMode_window_measureReal_le`).
- `ContractionShadowing.lean`: Geometric-series low-degree shadowing (`dist_networkOrbit_rds_le`), Corollaries 3.5 and 3.10 (`star_contractions_reduction`, `locallyStarLike_contractions_reduction`), absolutely continuous shadowing (`AdmitsStarAbsContShadowing`), and Theorem A.2 (`star_absContShadowing_asymptotic_reduction`, `star_absContShadowing_window_le`, `star_absContShadowing_long_window`, `star_absContShadowing_gaussian_fluctuation`).
- `PowerLawGraph.lean`: Power-law expected degree sequence (`powerLawShift`, `powerLawWeight`), Lemma 3.6 (`powerLaw_degree_concentration`), Lemma 3.9 (`tendsto_sum_powerLawWeight_div`), and Theorem B / Theorem 3.7 (`powerLaw_locallyStarLike_theorem`, `powerLaw_locallyStarLike_of_mul_lt_one`, `exists_powerLaw_locallyStarLike_witness`).
- `MainTheorems.lean`: Canonical per-node Bernoulli product dynamics for Example 1.2 (`exampleNoiseMeasure`, `exampleProbMeasure`, `exampleNetworkOrbit`, `exampleHubFluctuation`, `exampleStarFluctuation`), Theorem A(i)–(iii) (`theoremA_asymptotic_reduction`, `theoremA_long_window`, `theoremA_gaussian_fluctuation`), Theorem C(i)–(iii) and power-law composition (`theoremC_asymptotic_reduction`, `theoremC_long_window`, `theoremC_gaussian_fluctuation`, `theoremC_powerLaw_network`), and joint non-vacuity witnesses (`exists_theoremA_witness`, `exists_theoremBC_powerLaw_witness`).
- `ErrataCounterexamples.lean` & `ErrataPowerLawCounterexamples.lean`: Compiling counterexamples on the canonical carriers corresponding to Items 1–6 of `## Formalization Notes`.

## Source-to-Lean Correspondence Summary

| Paper Item (`reduction_CMP_f2.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Example 1.2 (Section 1.1, Equations (2)–(3)) | `exampleContraction`, `exampleCoupling`, `exampleContraction_haar_stationary`, `integral_exampleCoupling_haarAddCircle`, `isTorusC4_exampleCoupling` | `FourierBadSets.lean` |
| Theorem A(i)–(iii) (Section 1.2.4) | `theoremA_asymptotic_reduction`, `theoremA_long_window`, `theoremA_gaussian_fluctuation`, `exists_theoremA_witness` | `MainTheorems.lean` |
| Theorem B & Theorem 3.7 (Section 1.3.3, Section 3.2) | `powerLaw_locallyStarLike_theorem`, `powerLaw_locallyStarLike_of_mul_lt_one`, `exists_powerLaw_locallyStarLike_witness` | `PowerLawGraph.lean` |
| Theorem C(i)–(iii) (Section 1.3.3, Appendix A.2) | `theoremC_asymptotic_reduction`, `theoremC_long_window`, `theoremC_gaussian_fluctuation`, `theoremC_powerLaw_network`, `exists_theoremBC_powerLaw_witness` | `MainTheorems.lean` |
| Definition 2.3 | `AdmitsEpsReductionAt`, `AdmitsEpsReductionWithFreq` | `NetworkDynamics.lean` |
| Theorem 2.4 | `star_reduction_theorem`, `star_reduction_theorem_sSup` | `StarReduction.lean` |
| Lemma 2.8 | `IsTorusC4.decay_multiIndex`, `IsTorusC4.norm_torusFourierCoeff_zero_zero_le`, `IsTorusC4.norm_torusFourierCoeff_zero_right_le`, `IsTorusC4.norm_torusFourierCoeff_left_zero_le`, `IsTorusC4.norm_torusFourierCoeff_ne_zero_le` | `FourierBadSets.lean` |
| Proposition 2.9 & Lemma 2.11 | `measureReal_badSet_le`, `limsup_visitFreq_badSet_le` | `FourierBadSets.lean` |
| Lemmas 2.12–2.14 | `abs_starZetaD_le`, `norm_starZetaH_le`, `starZetaL_badFreq_le` | `StarDecomposition.lean`, `StarReduction.lean` |
| Definition 2.16 & Theorem 2.18 | `IsLocallyStarLike`, `locallyStarLike_reduction_theorem`, `locallyStarLike_reduction_theorem_sSup` | `NetworkDynamics.lean`, `LocallyStarLikeReduction.lean` |
| Lemmas 2.19–2.22 | `abs_lslZetaD_le`, `abs_lslZetaC_le`, `norm_lslZetaH_le`, `lslZetaL_badFreq_le` | `LocallyStarLikeDecomposition.lean`, `LocallyStarLikeReduction.lean` |
| Proposition 3.1, Proposition 3.2, Theorem 3.3 | `Dynamics.existsUnique_stationary_of_isUniformContractionRDS`, `Dynamics.ae_invariant_of_mapClusterPt_discreteEmpirical`, `Dynamics.ae_tendsto_discreteEmpirical_of_unique_stationary`, `Dynamics.exists_ae_forall_tendsto_discreteEmpirical_of_isUniformContractionRDS` | `PaperLib/Dynamics/Ergodic/RandomDynamicalSystem/{Letac,ContractionErgodic}.lean` |
| Corollary 3.5 & Corollary 3.10 | `star_contractions_reduction`, `star_contractions_reduction_uniform`, `locallyStarLike_contractions_reduction`, `locallyStarLike_contractions_reduction_uniform` | `ContractionShadowing.lean` |
| Lemma 3.6 & Lemma 3.9 | `ProbabilityTheory.chungLu_degree_concentration_lemma57`, `powerLaw_degree_concentration`, `tendsto_sum_powerLawWeight_div` | `PaperLib/Probability/Combinatorics/ChungLu.lean`, `PowerLawGraph.lean` |
| Definition A.1 & Theorem A.2 | `AdmitsStarAbsContShadowing`, `star_absContShadowing_asymptotic_reduction`, `star_absContShadowing_window_le`, `star_absContShadowing_long_window`, `star_absContShadowing_gaussian_fluctuation` | `ContractionShadowing.lean` |
