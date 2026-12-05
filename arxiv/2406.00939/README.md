# Bounds on $f$-Divergences between Distributions within Generalized Quasi-$\varepsilon$-Neighborhood (`arXiv:2406.00939v1`)

## Formalization Notes

The notes below record ten mathematical statement discrepancies encountered while formalizing Xinchun Yu, Shuangqing Wei, and Xiao-Ping Zhang, *"Bounds on $f$-Divergences between Distributions within Generalized Quasi-$\varepsilon$-Neighborhood"*, `arXiv:2406.00939v1` (`Bounds_on_f-Divergences_between_Distributions_within_Generalized_Quasi--Neighborhood.tex`).

Every entry below refers to the compiled LaTeX source of `arXiv:2406.00939v1`, is accompanied by a machine-checked Lean 4 counterexample on genuine probability measures and smooth convex generators under standard Lean axioms (`Errata.lean` and `ErrataApplications.lean`), and points to the repaired positive statement proved in the corresponding section module.

---

### 1. Third-Order Integral Taylor Remainder and Tail Sign Specializations (`Lemma 1`, `Definition 2`, `Theorems 1–2`)

- **Compiled source location (`arXiv:2406.00939v1`)**: Definition 2 (`line 568`), Remark 2 (`lines 589–590`), Lemma 1 (`lines 760–762`), and the proofs/definitions in Theorems 1 and 2 (`lines 789, 817, 824, 875, 885–886, 929–930, 970–971, 1006`).
- **Note**:
  1. Substituting $t = 1 + \phi u$ ($dt = u\,d\phi$ and $1 + u - t = u(1 - \phi)$) into the exact integral remainder $\frac{1}{2}\int_1^{1+u} f'''(t)(1+u-t)^2\,dt$ yields $\frac{1}{2} u^3 \int_0^1 f'''(1 + \phi u)(1 - \phi)^2\,d\phi$, whereas Lemma 1 (`line 762`) and Definition 2(3) (`lines 568, 817, 824, 875`) print $u^2 (1 - \phi)$ instead of $u^3 (1 - \phi)^2$.
  2. Because the true tail remainder carries $h_\varepsilon(\boldsymbol{x})^3$ rather than $h_\varepsilon(\boldsymbol{x})^2$, its sign is reversed whenever $h_\varepsilon(\boldsymbol{x}) < 0$ on $\bar{\Pi}_\varepsilon$. Consequently, setting $\hat{c} = 0$ when $\forall t > 0,\, g'''(t) < 0$ (`lines 789, 886, 929–930`) or setting $\hat{c}' = 0$ when $\forall t > 0,\, g'''(t) > 0$ (`lines 885, 970–971, 1006`) need not preserve the upper or lower bound on $D_g(P_1 \| P_0)$ when $\bar{\Pi}_\varepsilon$ has positive mass on $\{h_\varepsilon < 0\}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_00939.erratum_lemma1_integral_remainder` (`Errata.lean`): evaluates $f(t) = t^3 - 3t + 2 \in D_2$ at $u = 1$, where the printed formula gives $9/2 \ne 4 = f(2)$.
  - `Papers.arxiv_2406_00939.erratum_tail_cHat_zero_of_thirdDeriv_neg` (`Errata.lean`): constructs categorical measures $P_1, P_0$ on `Fin 3` with $g(t) = -\ln t \in D_2$ ($g'''(t) = -2/t^3 < 0$ on $(0, \infty)$) satisfying `IsInGenQuasiEps` where `tailTaylorRemainder > 0` and $D_g(P_1 \| P_0)$ strictly exceeds the $\hat{c} = 0$ upper bound.
  - `Papers.arxiv_2406_00939.erratum_tail_cHatPrime_zero_of_thirdDeriv_pos` (`Errata.lean`): constructs categorical measures $P_1, P_0$ on `Fin 3` with $g(t) = t^3 - 3t + 2 \in D_2$ ($g'''(t) = 6 > 0$) satisfying `IsInGenQuasiEps` where `tailTaylorRemainder < 0` and $D_g(P_1 \| P_0)$ falls strictly below the $\hat{c}' = 0$ lower bound.
- **Amended Lean statements**: `tailTaylorRemainder_eq_integral_thirdDeriv` (`Neighborhood.lean`), `taylor_integral_order_three_of_zero` and `fDiv_toReal_eq_deltaCoeff_add_remainder` (`TaylorBounds.lean`), and `GUpperBound`, `GLowerBound`, `theorem_one_reverse_pinsker`, `theorem_one_reverse_pinsker_of_tail_nonpos`, and `theorem_two_ratio_bounds` (`NeighborhoodBounds.lean`).

---

### 2. Asymmetric Bound in Remark 3 and $(1 - \tilde{c})$ Multiplier in Theorem 2 (`Remark 3`, `Theorem 2`)

- **Compiled source location (`arXiv:2406.00939v1`)**: Remark 3 (`lines 608, 613`) and Theorem 2 (`lines 968–975, 1002–1003`).
- **Note**:
  1. On $\Pi_\varepsilon$, $-m \le h_\varepsilon(\boldsymbol{x}) \le M$ implies $h_\varepsilon(\boldsymbol{x})^2 \le \max(m, M)^2 = \gamma^2$, not $h_\varepsilon(\boldsymbol{x})^2 \le M^2$ when $m > M$. Thus $(1 - \tilde{c})\chi^2(P_1 \| P_0) \le \varepsilon^2 M^2$ (`line 608`) and $\chi^2(P_1 \| P_0) < \varepsilon^2 M^2 / (1 - \tilde{c})$ (`line 613`) require $\gamma^2 = \max(m, M)^2$ in place of $M^2$.
  2. In the proof of Theorem 2 (`lines 1002–1003`), $\bar{c}_1 \le \varepsilon \Gamma_{\inf}^{(1)} / (3 g_1''(1)) \le 0$ is nonpositive, while $\Delta_\varepsilon \ge (1 - \tilde{c})\Delta$ is a lower bound on $\Delta_\varepsilon$. Multiplying a nonpositive coefficient $\bar{c}_1$ by $(1 - \tilde{c})\Delta \le \Delta_\varepsilon$ reverses the inequality ($\bar{c}_1 \Delta_\varepsilon \le \bar{c}_1 (1 - \tilde{c})\Delta$, with $\bar{c}_1 \Delta \le \bar{c}_1 \Delta_\varepsilon$ instead), so the valid lower-bound factor uses $1 + \bar{c}_i$ rather than $1 + \bar{c}_i (1 - \tilde{c})$.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_00939.erratum_remark3_upper_bound_M_sq` (`Errata.lean`): exhibits categorical measures on `Fin 3` with $m = 1/4 > M = 1/40$ and $\tilde{c} = 1/2$ violating both printed $M^2$ inequalities.
  - `Papers.arxiv_2406_00939.erratum_theorem2_GLowerBound_one_sub_cTilde` (`Errata.lean`): exhibits Bernoulli measures on `Bool` with $g(t) = t^3 - 3t + 2$ where $D_g(P_1 \| P_0)$ is strictly smaller than $G'_g(\bar{c}_1, \tilde{c}, \hat{c}'_1) \frac{\Delta \varepsilon^2}{2}$ when the $(1 - \tilde{c})$ factor is included.
- **Amended Lean statements**: `chiSqDivReal_le_of_isInGenQuasiEps` (`Neighborhood.lean`), `GLowerBound`, and `theorem_two_ratio_bounds` (`NeighborhoodBounds.lean`).

---

### 3. Omitted $\Delta$ (`deltaCoeff`) Factor in Reverse-Pinsker Denominators (`Theorem 1`, `Sections IV.A–IV.B`)

- **Compiled source location (`arXiv:2406.00939v1`)**: Theorem 1 (`lines 800, 953`), Section IV.A (`line 1378`), and Section IV.B (`line 1418`).
- **Note**: From the upper bound (`lines 925–931`), $D_g(P_1 \| P_0) \le G_g(c, \hat{c}) \frac{\Delta \varepsilon^2}{2}$, solving for $\varepsilon$ yields $\sqrt{\frac{2 D_g(P_1 \| P_0)}{\Delta\, G_g(c, \hat{c})}} \le \varepsilon$, with $\Delta$ inside the denominator under the square root. Omitting $\Delta$ on the left-hand side of the reverse-Pinsker bound (`lines 800, 953`) — and correspondingly writing $\Delta$ instead of $\sqrt{\Delta}$ in the denominators of `line 1378` and `line 1418` when specializing to $g(t) = t^2 - 1$ ($D_g = \chi^2$, $G_g(0, 0) = 2$) — breaks scale invariance under $(\varepsilon, m, M) \mapsto (\alpha \varepsilon, m/\alpha, M/\alpha)$ ($\Delta \mapsto \Delta / \alpha^2$).
- **Lean counterexamples**:
  - `Papers.arxiv_2406_00939.erratum_theorem1_missing_delta_in_eps_lower` (`Errata.lean`): Bernoulli witness on `Bool` where $\sqrt{2 D_g / G_g(0, 0)} = 1/2 > 1/4 = \varepsilon$.
  - `Papers.arxiv_2406_00939.erratum_sec4_gaussian_missing_delta` (`Errata.lean`): local Gaussian pair $\mathcal{N}(1, 1)$ vs. $\mathcal{N}(0, 1)$ violating `line 1378`.
  - `Papers.arxiv_2406_00939.erratum_sec4_convex_comb_missing_delta` (`Errata.lean`): Bernoulli convex combination $(1 - \lambda) Q + \lambda P$ violating `line 1418`.
- **Amended Lean statements**: `theorem_one_reverse_pinsker` (`NeighborhoodBounds.lean`), `theorem_one_chiSq_of_isInGenQuasiEps` and `gaussianReal_chiSq_le_reverse_pinsker` (`GaussianApplications.lean`), and `mixMeasure_chiSq_le_reverse_pinsker` (`MixtureApplications.lean`).

---

### 4. Local Gaussian Family Identity, Integrability, Threshold, and $\tilde{c}$ Formula (`Section IV.A`)

- **Compiled source location (`arXiv:2406.00939v1`)**: Section IV.A (`lines 1330, 1334, 1349, 1357, 1373`).
- **Note**:
  1. `line 1330` writes exact equality $\mathrm{TV}(P_t, P_0) = |t| / \sqrt{2\pi}$ for $P_t = \mathcal{N}(t, 1)$ and $P_0 = \mathcal{N}(0, 1)$; the exact value is $1 - 2 Q(|t|/2)$, which is strictly less than $|t| / \sqrt{2\pi}$ for every $t \ne 0$ and satisfies $\mathrm{TV}(P_t, P_0) / (|t| / \sqrt{2\pi}) \to 1$ as $t \to 0$.
  2. `line 1334` states $D_g(P_t \| P_0) = \frac{1}{2} g''(1) t^2 + o(t^2)$ assuming only smooth convexity of $g$ and $\chi^2(P_t \| P_0) < \infty$; without growth control on $g$ at $+\infty$, $g(u) = e^u - e$ has $D_g(P_t \| P_0) = +\infty$ for every $t \ne 0$ because $e^{\exp(tx - t^2/2)}$ is non-integrable against the Gaussian density.
  3. `line 1349` states $e^{tx/2} - 1 \le e^{tx - t^2/2} - 1$ for all $x > 0$ ($t > 0$); in fact $tx/2 \le tx - t^2/2 \iff x \ge t$, so the inequality reverses on $0 < x < t$, and the upper exceedance threshold (`line 1357`) requires $x > \max(t,\, 2\ln(1 + M\varepsilon)/t)$.
  4. `line 1373` proposes an algebraic expression for $\tilde{c}$ whose second summand contains $\ln(1 - m\varepsilon) < 0$ and whose prefactor behaves like $t^{-1}$ as $t \to 0^+$, so the expression can be both negative and strictly greater than $1$, whereas Definition 2 requires an *upper* bound $\tilde{c} < 1$ on the tail $\chi^2$ ratio.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_00939.erratum_sec4a_gaussian_tv_strict_lt` (`Errata.lean`)
  - `Papers.arxiv_2406_00939.erratum_sec4a_gaussian_fDiv_top` (`Errata.lean`)
  - `Papers.arxiv_2406_00939.erratum_sec4a_exp_bound_false` (`Errata.lean`)
  - `Papers.arxiv_2406_00939.erratum_sec4a_cTilde_formula_invalid` (`Errata.lean`)
- **Amended Lean statements**: `probTvDist_gaussianReal_eq`, `probTvDist_gaussianReal_lt`, `tendsto_probTvDist_gaussianReal_div`, `fDiv_gaussianReal_ne_top`, `tendsto_fDiv_gaussianReal_taylor`, `exp_half_sub_one_le_exp_sub`, `Ioi_max_subset_exp_gt`, `gaussianReal_tail_millsRatio_bounds`, and `exists_isInGenQuasiEps_gaussianReal` (`GaussianApplications.lean`).

---

### 5. Mixture Family $\lambda^2$ Factor, Markov Measure Swap, and $\tilde{c} = 1$ (`Section IV.B`)

- **Compiled source location (`arXiv:2406.00939v1`)**: Section IV.B (`lines 1384, 1406, 1410, 1414`).
- **Note**:
  1. `line 1384` omits the factor $\lambda^2$ in $D_g((1 - \lambda) Q + \lambda P \| Q) = \frac{g''(1)}{2} \lambda^2 \chi^2(P \| Q) + o(\lambda^2)$ (and requires quadratic growth at $+\infty$ or bounded $dP/dQ$ for finiteness and dominated convergence).
  2. `lines 1406, 1410` apply Markov's inequality to $\chi^2(P \| Q) = \int (dP/dQ - 1)^2\,dQ$ using $P(\cdot)$ rather than the reference measure $Q(\cdot)$.
  3. `line 1414` sets $\tilde{c} = \lambda^2 \chi^2(P \| Q) / \chi^2((1 - \lambda) Q + \lambda P \| Q)$, which is identically equal to $1$ whenever $0 < \chi^2(P \| Q) < \infty$ and $\lambda \in (0, 1)$, violating $\tilde{c} < 1$ in Definition 2.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_00939.erratum_sec4b_mixture_missing_lam_sq` (`ErrataApplications.lean`)
  - `Papers.arxiv_2406_00939.erratum_sec4b_markov_measure_swap` (`ErrataApplications.lean`)
  - `Papers.arxiv_2406_00939.erratum_sec4b_cTilde_equals_one` (`ErrataApplications.lean`)
- **Amended Lean statements**: `chiSqDivReal_mixMeasure_eq`, `tendsto_fDiv_mixMeasure_taylor_of_quad`, `tendsto_fDiv_mixMeasure_taylor_of_bdd`, `measureReal_mixMeasure_tail_le`, and `exists_isInGenQuasiEps_mixMeasure` (`MixtureApplications.lean`).

---

### 6. Missing Square in the Sason–Verdú LinearKL Comparison (`Section V.A.1`)

- **Compiled source location (`arXiv:2406.00939v1`)**: Section V.A.1, Remark (`lines 1661–1662`).
- **Note**: Squaring both sides of $\frac{D(P_1 \| P_0)}{\varphi(\beta_1^{-1}) - \varphi(\beta_2)} \le \sqrt{\frac{\Delta D(P_1 \| P_0)}{2(1+c)\gamma^2 \log_2 e}}$ (`line 1661`) yields $D(P_1 \| P_0) \le \frac{(\varphi(\beta_1^{-1}) - \varphi(\beta_2))^2 \Delta}{2(1+c)\gamma^2 \log_2 e}$, whereas `line 1662` omits the exponent $2$ on $(\varphi(\beta_1^{-1}) - \varphi(\beta_2))$. (In addition, `line 1648` misplaces the closing parenthesis in $(\varphi(\beta_1^{-1}) - \varphi(\beta_2))\,\mathrm{TV}(P, Q)$.)
- **Lean counterexample**: `Papers.arxiv_2406_00939.erratum_sec5a1_missing_sq_in_comparison` (`ErrataApplications.lean`), exhibiting Bernoulli measures $P_0 = \mathrm{Ber}(1/2)$, $P_1 = \mathrm{Ber}(2/3)$ satisfying the unsquared inequality of `line 1662` while violating `line 1661`.
- **Amended Lean statements**: `klDivBase2_le_verdu_linear` and `kl_reverse_pinsker_tighter_than_verdu_linear_iff` (`SpecificDivergences.lean`).

---

### 7. $\chi^2$-to-KL Cubic Remainder Threshold $c_2$ (`Section V.A.5`)

- **Compiled source location (`arXiv:2406.00939v1`)**: Section V.A.5 (`lines 1865, 1873, 1878–1879`).
- **Note**: For $g_1(t) = t^2 - 1$ and $g_2(t) = t \log_2 t$, one has $g_1'''(\theta) = 0$ identically (rather than $g_1'''(\theta) < 0$ as printed on `line 1865`), and substituting $\Gamma_{\sup}^{(2)} = \frac{m \log_2 e}{(1 - \varepsilon m)^2}$, $\Gamma_{\inf}^{(2)} = \frac{-M \log_2 e}{(1 - \varepsilon m)^2}$, and $g_2''(1) = \log_2 e$ into Theorem 2 / Corollary 2 cancels $\log_2 e$ and gives $c_2 \ge \frac{\varepsilon m}{3(1 - \varepsilon m)^2}$ and $\bar{c}_2 \le -\frac{\varepsilon M}{3(1 - \varepsilon m)^2}$ (matching `lines 1825, 1944`). `line 1873` instead prints $\frac{\varepsilon m \log_2 e}{6(1 - \varepsilon m)^2}$, differing by a factor of $(\log_2 e)/2 \approx 0.7213 < 1$, yielding a smaller $c_2$ for which the lower bound $\frac{2\ln 2}{1 + c_2} \le \frac{\chi^2(P_1 \| P_0)}{D(P_1 \| P_0)}$ (`line 1878`) need not hold.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_00939.erratum_sec5a5_thirdDeriv_not_neg` (`ErrataApplications.lean`)
  - `Papers.arxiv_2406_00939.erratum_sec5a5_chiSq_kl_factor` (`ErrataApplications.lean`)
- **Amended Lean statements**: `chiSq_kl_c_bounds` and `chiSq_kl_ratio_bounds` (`DivergenceRatios.lean`).

---

### 8. Infimum Endpoint in $\Gamma_{\inf}(g_{H,\alpha})$ for $0 < \alpha < 2$, $\alpha \ne 1$ (`Section V.A.6`)

- **Compiled source location (`arXiv:2406.00939v1`)**: Section V.A.6 (`lines 1906, 1917, 1930, 1949`).
- **Note**: For $0 < \alpha < 2$ ($\alpha \ne 1$), $\alpha(\alpha - 2) < 0$ is negative, so pulling the negative factor $M \alpha(\alpha - 2)$ outside $\inf_{\theta \in (1 - \varepsilon m, 1 + \varepsilon M)} [\alpha(\alpha - 2)\theta^{\alpha - 3}]$ flips $\inf$ to $\sup$:
  $$\Gamma_{\inf}^{(1)} = M \alpha(\alpha - 2) \sup_{\theta \in (1 - \varepsilon m, 1 + \varepsilon M)} \frac{1}{\theta^{3 - \alpha}} = \frac{M \alpha(\alpha - 2)}{(1 - \varepsilon m)^{3 - \alpha}}.$$
  `lines 1906, 1917, 1930` keep $\inf$ and evaluate at $1 + \varepsilon M$ rather than $1 - \varepsilon m$, yielding a less negative $\bar{c}_1$ for which the lower bound on $H_\alpha(P_1 \| P_0) / D(P_1 \| P_0)$ (`line 1949`) need not hold.
- **Lean counterexamples**:
  - `Papers.arxiv_2406_00939.erratum_sec5a6_gammaInf_gt` (`ErrataApplications.lean`)
  - `Papers.arxiv_2406_00939.erratum_sec5a6_hellinger_kl_counterexample` (`ErrataApplications.lean`)
- **Amended Lean statements**: `gammaInf_gHell_of_lt_two` and `hellinger_kl_ratio_bounds` (`DivergenceRatios.lean`).

---

### 9. Categorical Example Parameter Regime $k < m$ vs. $c = 1$ (`Section V.B`)

- **Compiled source location (`arXiv:2406.00939v1`)**: Section V.B, Categorical Example (`lines 2300, 2323–2325, 2339`).
- **Note**: `line 2300` fixes $\varepsilon = 1/k$ with $10 < k < m$ and $\gamma = 1$, for which Section V.A.1 sets $c = 1$ when $\varepsilon = 0.1$; however, under $k < m$, $2k^2 < 2m^2 < (1 + 1)m^2 + \frac{2(1+1)}{n}$, so the dominance condition $2k^2 > (1 + c)m^2 + \frac{2(1+c)}{n}$ (`line 2339`) is impossible at $c = 1$ (and indeed $\log_2(1 + \frac{2}{m^2 n}) < \frac{2}{n k^2 \ln 2}$). The dominance condition holds non-vacuously when using a valid smaller cubic-remainder parameter $c \ge \frac{\varepsilon m}{3(1 - \varepsilon m)^2}$ (for instance $k$ close to $m$ with $c \approx \frac{1}{3k(1 - 1/k)^2} < 1$).
- **Lean counterexample**: `Papers.arxiv_2406_00939.erratum_sec5b_c_one_vacuous` (`ErrataApplications.lean`).
- **Amended Lean statements**: `categorical_c_one_fails_of_lt`, `categorical_reverse_pinsker_lt_verdu_logb`, and `exists_categorical_reverse_pinsker_tighter_witness` (`DiscreteDivergences.lean`).

---

### 10. Growing-Cells Asymptotic Normality Rate Condition (`Section VI, Corollary 5`)

- **Compiled source location (`arXiv:2406.00939v1`)**: Section VI, Corollary 5 (`lines 2409–2418`).
- **Note**: Tumanyan's theorem gives $\frac{T_n - (k - 1)}{\sqrt{2(k - 1)}} \xrightarrow{d} \mathcal{N}(0, 1)$ for Pearson's $T_n = n \chi^2(\hat{p}_n \| p)$ whenever $k \to \infty$ and $\min_{1 \le i \le k} n p_i \to \infty$. However, for a general generator $g \in D_2$ (beyond quadratic $\chi^2$), the higher-order Taylor difference $\frac{2n}{g''(1)} D_g(\hat{p}_n \| p) - T_n$ divided by $\sqrt{2(k - 1)}$ can have non-vanishing positive drift when $k$ grows faster than $\sqrt{\min_i n p_i}$: for $g(t) = (t - 1)^2 + (t - 1)^4$ on $k_r = (r + 2)^4$ uniform cells with $n_r = (r + 2)^5$ samples, $\min_i n_r p_{r,i} = r + 2 \to \infty$, yet the fourth-order remainder exceeds $\frac{T_{n_r}^2}{m_r \sqrt{2(k_r - 1)}} \asymp (r + 2)^3 \to +\infty$ in probability. Under the strengthened cell-growth condition $k_r^2 = o(\min_i n_r p_{r,i})$, the normalized remainder converges to $0$ in probability and Slutsky's theorem yields standard normal convergence for every $g \in D_2$.
- **Lean counterexample**: `Papers.arxiv_2406_00939.erratum_sec6_cor5_min_np_insufficient` (`ErrataApplications.lean`).
- **Amended Lean statements**: `tendstoInDistribution_tumanyanNormalized_fDiv_multinomialMeasure`, `tendstoInDistribution_tumanyanNormalized_fDiv`, and `exists_tumanyanNormalized_fDiv_witness` (`GoodnessOfFit.lean`).

## Source & Attribution

- **Title**: *Bounds on f-Divergences between Distributions within Generalized Quasi-$\varepsilon$-Neighborhood*
- **Author(s)**: Xinchun Yu, Shuangqing Wei, Xiao-Ping Zhang
- **Copyright**: Copyright © 2025 Xinchun Yu, Shuangqing Wei, Xiao-Ping Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00939 (`arXiv:2406.00939v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2406.00939v1` (Sections II–VI and Figure 1, `V.pdf`) inside `namespace Papers.arxiv_2406_00939` and exported via `Papers/arxiv-2406.00939.lean`.

- **Axiomatic foundation**: Every declaration in `Papers/arxiv-2406.00939/` and its supporting goodness-of-fit prerequisites (`PaperLib/Statistics/GoodnessOfFit/PearsonChiSquared.lean` and `PaperLib/Statistics/GoodnessOfFit/TumanyanChiSquared.lean`) is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.
- **Statement discrepancies & repairs**: Ten mathematical statement discrepancies in `arXiv:2406.00939v1` (such as omitted Taylor remainder factors, cubic-tail sign cases, missing `deltaCoeff` / $\lambda^2$ / square factors, Gaussian tail and mixture formulas, and the growing-cells rate condition in Corollary 5) are documented in `## Formalization Notes`, accompanied by machine-checked counterexamples on genuine probability measures and $C^3$ convex generators in `Errata.lean` and `ErrataApplications.lean` together with sharp amended theorems in the corresponding section modules.
- **Canonical mathematical carriers**:
  - Probability, Radon–Nikodym derivatives, total variation, and weak convergence: `MeasureTheory.Measure`, `MeasureTheory.IsProbabilityMeasure`, `MeasureTheory.Measure.rnDeriv`, `ProbabilityTheory.probTvDist`, and `MeasureTheory.TendstoInDistribution`.
  - Information divergences: `InformationTheory.fDiv`, `InformationTheory.chiSqDiv`, `InformationTheory.klDiv`, `InformationTheory.jeffreysDiv`, `InformationTheory.jensenShannonDiv`, and `InformationTheory.hellingerIntegral`.
  - Parametric & discrete distributions and special functions: `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.gaussianQ`, `ProbabilityTheory.millsRatio`, `TauCeti.regularizedGamma`, `Real.regularizedUpperGamma`, `TauCeti.Probability.categoricalMeasure`, `TauCeti.Probability.multinomialMeasure`, `TauCeti.Probability.chiSquaredMeasure`, `Statistics.pearsonChiSquaredStat`, `Statistics.tumanyanNormalizedChiSq`, and `Statistics.empiricalCategoricalMeasure`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2406.00939v1`) | Lean 4 Module | Highlights |
|:--- |:--- |:--- |
| **Sec. II.A–II.C**: Convex functions, $f$-divergences, generalized quasi-$\varepsilon_{(M,m)}$-neighborhoods | `Neighborhood.lean` | One-sided convex derivatives (`convexLeftDeriv`, `convexRightDeriv`), Taylor remainders, canonical bridges (`klDivBase2`, `chiSqDivReal`, `jeffreysDivBase2`, `hellingerOrderDiv`, `jsDivBase2`), `IsInGenQuasiEps`, `GenQuasiEpsRemainderBound`, `IsInLocalQuasiEps`, Remarks 1 & 3 |
| **Sec. III (Part 1)**: Generator classes $D_1, D_2$, Lemma 1, $\Gamma_{\sup}$ & $\Gamma_{\inf}$ | `TaylorBounds.lean` | `IsD1Generator`, `IsD2Generator`, third-order integral Taylor decomposition `fDiv_toReal_eq_deltaCoeff_add_remainder`, cubic remainder extrema `gammaSup`, `gammaInf`, third-derivative sign formulas, and $(m, M) \to (0^+, 0^+)$ limits |
| **Sec. III (Part 2)**: Theorems 1–2, Corollaries 1–2, Remark 4, literature comparisons | `NeighborhoodBounds.lean` | Repaired `GUpperBound` & `GLowerBound`, `theorem_one_reverse_pinsker`, `theorem_two_ratio_bounds`, `tendsto_theorem_two_ratio_bounds`, `local_reverse_pinsker`, `local_fDiv_ratio_bounds`, and Basu–Shioya–Park / Binette / Sason–Verdú comparisons |
| **Sec. IV.A**: Local Gaussian shift family $\mathcal{N}(t, 1)$ vs. $\mathcal{N}(0, 1)$ | `GaussianApplications.lean` | Exact `probTvDist_gaussianReal_eq` and `chiSqDivReal_gaussianReal_eq`, local Taylor asymptotics `tendsto_fDiv_gaussianReal_taylor`, Mills-ratio tail bounds, `exists_isInGenQuasiEps_gaussianReal`, and `gaussianReal_chiSq_le_reverse_pinsker` |
| **Sec. IV.B**: Linear convex combinations $(1 - \lambda) Q + \lambda P$ | `MixtureApplications.lean` | `mixMeasure`, exact $\chi^2$ and TV scalings, local Taylor asymptotics `tendsto_fDiv_mixMeasure_taylor_of_quad` / `_of_bdd`, Markov tail bound under $Q$, `exists_isInGenQuasiEps_mixMeasure`, and `mixMeasure_chiSq_le_reverse_pinsker` |
| **Sec. IV.C & Fig. 1 (`V.pdf`)**: Truncated Gaussians and sphere hardening | `TruncatedGaussians.lean` | `truncatedMeasure`, `isInGenQuasiEps_truncatedMeasure`, low-dimensional ball-truncated Gaussians (`lowDimBall`, `isInGenQuasiEps_lowDim_truncated`), and high-dimensional annular sphere hardening (`highDimAnnulus`, exponential tail decay `sphere_hardening_tail_le_exp_add_exp`, `eventually_isInGenQuasiEps_highDim_truncated`) |
| **Sec. V.A.1–V.A.2**: KL and $\chi^2$ divergences vs. total variation | `SpecificDivergences.lean` | `gKL`, `kl_reverse_pinsker_sandwich`, Sason–Verdú slope function `verduPhi`, repaired quadratic comparison `kl_reverse_pinsker_tighter_than_verdu_linear_iff`, finite-alphabet logarithmic bound `klDivBase2_le_logb_two_one_add_tv_sq_div`, `gChiSq`, and `chiSq_local_equiv_verdu` |
| **Sec. V.A.3–V.A.6**: Order-$\alpha$ Hellinger bounds and local $f$-divergence ratios | `DivergenceRatios.lean` | `gHell`, piecewise `gammaSup` and repaired `gammaInf`, `hellinger_reverse_pinsker`, `gRevKL`, `kl_rev_kl_ratio_bounds`, `verduKappa`, repaired `chiSq_kl_ratio_bounds`, and `hellinger_kl_ratio_bounds` |
| **Sec. V.B**: Discrete alphabet equivalence and categorical distribution example | `DiscreteDivergences.lean` | `discreteProbMeasure`, `categoricalMeasure_eq_discreteProbMeasure`, `isInLocalQuasiEps_iff_ratio_bounds`, categorical family (`catUniformSimplex`, `catPerturbedSimplex`), and `categorical_reverse_pinsker_lt_verdu_logb` |
| **Sec. VI**: Asymptotic goodness-of-fit distributions (Corollaries 3–6) | `GoodnessOfFit.lean` | Fixed-cell $\chi^2_{k-1}$ limits `tendstoInDistribution_scaled_fDiv` (Corollary 3) and `tendstoInDistribution_scaled_probTvDist_sq` (Corollary 4), and growing-cells $\mathcal{N}(0, 1)$ limits `tendstoInDistribution_tumanyanNormalized_fDiv` (amended Corollary 5 under $k_r^2 = o(\min_i n_r p_{r,i})$) and `tendstoInDistribution_tumanyanNormalized_probTvDist_sq` (Corollary 6) |
| **Discrepancies 1–10**: Verified counterexamples on genuine carriers | `Errata.lean`, `ErrataApplications.lean` | Machine-checked disproofs on `Bool`, `Fin 3`, finite categorical spaces, and `gaussianReal` pairing with `## Formalization Notes` |
| **Textbook Goodness-of-Fit Prerequisites** (`PaperLib`) | `PaperLib/Statistics/GoodnessOfFit/PearsonChiSquared.lean`, `TumanyanChiSquared.lean` | Pearson's fixed-cell $\chi^2_{k-1}$ limit theorem via multivariate Gaussian projection and Tumanyan's (1956) growing-cells $\mathcal{N}(0, 1)$ limit theorem via Poissonization and characteristic-function inversion |
