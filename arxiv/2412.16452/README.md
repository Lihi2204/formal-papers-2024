# Sharp Results for Hypothesis Testing with Risk-Sensitive Agents (`arXiv:2412.16452v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Sharp Results for Hypothesis Testing with Risk-Sensitive Agents* by Flora
C. Shi, Stephen Bates, and Martin J. Wainwright (`arXiv:2412.16452v1`), proved entirely **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Sharp Results for Hypothesis Testing with Risk-Sensitive Agents*
- **Author(s)**: Flora C. Shi, Stephen Bates, Martin J. Wainwright
- **Copyright**: Copyright © 2024 Flora C. Shi, Stephen Bates, Martin J. Wainwright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.16452 (`arXiv:2412.16452v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every mathematical definition, construction, intermediate lemma,
proposition, theorem, corollary, and proof argument** in `main.tex`
(Sections 2–4 and Appendices A.1–A.4) under standard Lean axioms, using canonical measure-theoretic,
probability-kernel, CRRA utility, stochastic-order, Jensen inequality, and Gaussian quantile/CDF
formalisms:

- **Section 2 (`Defs.lean`)**: Measurable hypothesis partitions (`HypothesisPartition`), mixture
  priors (`mixturePrior`), conditional evidence-and-reward Markov kernels `Q ⊗ₘ P`, super-uniform
  null p-values (`IsSuperUniformNull`), non-dominating costs (`HasNonDominatingCost`), stochastic
  monotonicity (`IsStochasticallyMonotoneReward`), conditional independence
  (`HasCondIndepEvidenceReward`), CRRA utilities (`crraUtility`, with concavity and monotonicity on
  `(0, ∞)`), agent opt-in rules (`OptsIn`), and Bayes FDR (`bayesFDR`).
- **Section 3.2 & Appendices A.1–A.2 (`StochasticAndComposite.lean`, `PriorElicitationAndFDR.lean`)**:
  First-order stochastic dominance expectation monotonicity (`integral_mono_of_tail_le`), composite
  approval/utility gains, explicit within-regime factorization (`HasUncorrelatedRegimeGain`), exact
  decomposition of expected opt-in utility, monotonicity of `fdrCurve`, bivariate monotonicity of
  `priorNullBound` and `knownBetaBound` via the log-domain function `logBoundPhi`, Proposition 1
  (`propPriorElicit_partOne`, `propPriorElicit_partTwo`), and Theorem 1 (`thmBound_upper`,
  `thmBound_upper_of_prior`, `thmBound_sharpness`).
- **Section 3.1 & Section 3.2.2 (`ConservativeAndLinear.lean`)**: Jensen's inequality upper bound
  (`jensenRewardUpperBound`), Corollary 2 (`corPosNull`, `corPosNull_sSup`), Corollary 1
  (`corLinearBound_partOne`, `corLinearBound`), the refinement chain (`linearBound_chain`),
  risk-neutral prior elicitation (`linearPriorElicitation`), and Gaussian mean testing formulas
  (`gaussianMeanPValue`, `gaussianMean_nullApprovalProb_eq`, `gaussianMean_isSuperUniformNull`,
  `gaussianMeanTestPower_eq`).
- **Section 3.3 & Appendix A.4 (`StaircaseSharpness.lean`)**: Multi-agent mixture Bayes FDR
  (`agentOptInIndicator`, `agentFDR`, `mixtureAgentFDR`, `simplePsi`) and Theorem 2
  (`thmStaircase`, `thmStaircase_strictMono`) via recursive geometric-style weights.
- **Section 3.4 (`MaximinOptimality.lean`)**: Principal's utility (`principalUtility`), worst-case
  guarantee (`worstCasePrincipalUtility`), maximin optimality (`IsMaximinOptimal`), regime suprema
  (`supNullApprovalProb`, `supAltApprovalProb`, `tildePsi`), and Proposition 2 (`propMaximin`).
- **Section 4 & Formalization Notes (`NonVacuity.lean`, `Errata.lean`)**: Joint intended-domain
  non-vacuity witnesses for continuous Gaussian mean testing with CRRA `γ = 1/2` utility,
  non-constant stochastic rewards, risk-neutral testing, multi-threshold staircase sharpness
  (`K = 2`), and maximin-optimal vs. suboptimal thresholds, plus four formal counterexamples
  verifying the sharp hypotheses documented under `## Formalization Notes` below.
  (Empirical plot generation and Monte Carlo figures in Section 4 are not plotted; instead, the
  analytic models underlying Section 4.1 are verified directly.)

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2412_16452/Defs.lean` | Section 2 partitions, mixture priors, CRRA utilities, opt-in, Bayes FDR |
| `Papers/arxiv_2412_16452/StochasticAndComposite.lean` | FSD monotonicity, composite gains, linear decomposition, `fdrCurve` |
| `Papers/arxiv_2412_16452/PriorElicitationAndFDR.lean` | `priorNullBound`, `logBoundPhi`, Proposition 1, Theorem 1 |
| `Papers/arxiv_2412_16452/ConservativeAndLinear.lean` | Jensen bound, Corollary 2, Corollary 1, Gaussian mean testing |
| `Papers/arxiv_2412_16452/StaircaseSharpness.lean` | Mixture Bayes FDR and Theorem 2 (Staircase Sharpness) |
| `Papers/arxiv_2412_16452/MaximinOptimality.lean` | Principal utility, worst-case bound, Proposition 2 (Maximin) |
| `Papers/arxiv_2412_16452/NonVacuity.lean` | Continuous Gaussian/CRRA, stochastic-reward, and linear witnesses |
| `Papers/arxiv_2412_16452/Errata.lean` | Counterexamples to four compiled-source boundary conditions and Section 3.3–3.4 witnesses |

## Formalization Notes

The following statement refinements were identified when formalizing `arXiv:2412.16452v1`
(`main.tex`). The four counterexample-backed items below are verified by theorems
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine
models satisfying all standing Section 2–3 hypotheses in `Papers/arxiv_2412_16452/Errata.lean`,
together with the corresponding sharp theorem and all downstream results. In addition, the main
utility-based results assume almost-surely non-negative rewards (`0 ≤ R` a.e.) in place of
`HasNonDominatingCost` alone so that `W₀ + R - C ≥ W₀ - C` stays within the utility domain
`[W₀ - C, ∞)` (required for CRRA positivity and `Δ_j ≥ 0`).

1. **Composite prior-regime factorization in Proposition 1 and Theorem 1 (Appendix A.1,
   Proposition 1, and Theorem 1; `arXiv:2412.16452v1`)**:
   In Appendix A.1, steps `(i)`–`(ii)` factor the conditional expectation
   $\mathbb{E}[\mathbf{1}(X \le \tau)(u(W_0 + R - C) - u(W_0 - C)) \mid \theta \in \Theta_j]$ as
   $\bar\beta_j(\tau)\Delta_j$ by citing conditional independence $X \perp R \mid \theta$. When
   $\Theta_0$ is composite (non-singleton), $X \perp R \mid \theta$ decouples $X$ and $R$
   pointwise at each $\theta$ rather than unconditionally given $\theta \in \Theta_j$; if
   $\theta \mapsto \beta_\theta(\tau)$ and $\theta \mapsto \Delta_\theta$ co-vary positively under
   $\mathbb{Q}_0$, the actual opt-in gain on $\Theta_0$ exceeds $\bar\beta_0(\tau)\Delta_0$,
   violating Proposition 1(I) and Theorem 1(a).
   - *Counterexample*: `Papers.arxiv_2412_16452.erratum_composite_condIndep_counterexample`
     constructs a three-point space $\Theta = \{0, 1, 2\}$ ($\Theta_0 = \{0, 1\}$, $\Theta_1 =
     \{2\}$), linear utility, $W_0 = 10$, $C = 1$, $\tau = 1/5$, $\mathbb{Q}_0 =
     \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, $\mathbb{Q}_1 = \delta_2$, rewards $1, 10, 10$,
     and $q_0 = 99/100$. All standing assumptions (`IsMarkovKernel`, `HasNonDominatingCost`,
     `IsStochasticallyMonotoneReward`, `HasCondIndepEvidenceReward`, `IsSuperUniformNull`, strict
     composite power across $[0, 1]$, $\bar\beta_0(\tau) = 1/10 < 2/11 = \Delta^{\mathrm{deny}} /
     \Delta_0$, and `OptsIn`) hold, yet `priorNullBound` $= 80/89 < 99/100 = q_0$ and
     `knownBetaBound` $= 16/25 < 99/104 =$ `bayesFDR`.
   - *Sharp formalization*: `propPriorElicit_partOne`, `thmBound_upper`, and `thmBound_sharpness`
     include `HasUncorrelatedRegimeGain` on $\mathbb{Q}_0$ and $\mathbb{Q}_1$ (which holds
     automatically on singleton or constant-gain regimes, such as simple-vs.-simple tests or
     risk-neutral constant-reward models). By contrast, Corollary 2 holds
     without `HasUncorrelatedRegimeGain` whenever $\tau < \kappa$ because pointwise Jensen bounds
     $\Delta_\theta \le \bar\Delta_j$ yield $\bar\gamma_j(\tau) \le \bar\beta_j(\tau)\bar\Delta_j$,
     so `corPosNull` and `corPosNull_sSup` do not assume `HasUncorrelatedRegimeGain`.

2. **Threshold range for Bound `(II)` in Corollary 1 (Corollary 1 and Equation (8);
   `arXiv:2412.16452v1`)**:
   Corollary 1 states inequality `(II)` for arbitrary $\tau \in [0, 1]$. At $\tau = 1$, the
   denominator $(1 - \tau) R$ vanishes, and whenever $\tau < 1$ satisfies $\tau R > C$, Bound
   `(II)` can be strictly smaller than Bound `(I)`.
   - *Counterexample*: `Papers.arxiv_2412_16452.erratum_corLinearBound_partTwo_counterexample`
     exhibits a simple-vs.-simple model with $C = 1$, $R = 2$, $\tau = 4/5$, $\beta_0 = 4/5$,
     $\beta_1 = 9/10$, and $q_0 = 1/10$, satisfying all standing hypotheses and `OptsIn`, where
     Bound `(II)` $= 4 < 32/5 =$ Bound `(I)`, together with $(1 - 1) \cdot 2 = 0$ at $\tau = 1$.
   - *Sharp formalization*: `corLinearBound` assumes $\tau < 1$ and $\tau R \le C$ (matching
     Equation `(9)`), while `corLinearBound_partOne` holds unconditionally
     for all $\tau \in [0, 1]$.

3. **Ideal-agent participation condition in Theorem 1(b) and Theorem 2 (Theorem 1(b) and
   Theorem 2; `arXiv:2412.16452v1`)**:
   Both sharpness theorems assume only $\bar\beta_0(\tau) \in (0, \Delta^{\mathrm{deny}} /
   \Delta_0)$, omitting the condition $\Delta^{\mathrm{deny}} \le \bar\beta_1(\tau)\Delta_1$ (at
   the first threshold $\tau_1$ in Theorem 2). When $\bar\beta_0(\tau)\Delta_0 <
   \Delta^{\mathrm{deny}}$ and $\bar\beta_1(\tau)\Delta_1 < \Delta^{\mathrm{deny}}$, even the
   ideal alternative-only agent ($q_0 = 0$) does not opt in, no prior $q_0 \in [0, 1]$ attains
   opt-in, and $\Psi(\tau) < 0$.
   - *Counterexample*: `Papers.arxiv_2412_16452.erratum_sharpness_missing_idealOptIn_counterexample`
     constructs a simple-vs.-simple test with $C = 5$, $R = 6$, $\tau = 1/10$, $\beta_0 = 1/20$,
     and $\beta_1 = 1/5$, satisfying $\beta_0 \in (0, C/R)$ and all standing assumptions, where no
     $q_0 \in [0, 1]$ opts in, `knownBetaBound` $= -19/75 < 0 \le$ `bayesFDR`, and for $K = 1$ no
     mixture attains `simplePsi = mixtureAgentFDR`.
   - *Sharp formalization*: `thmBound_sharpness` includes `hideal : Δ^deny ≤ β̄₁ * Δ₁`, and
     `thmStaircase` / `thmStaircase_strictMono` include `hideal` at $\tau_0$ (which propagates by
     monotonicity to all $\tau_i$).

4. **Envelope separation in Corollary 2 and Proposition 1(II) (Corollary 2 and Proposition 1(II);
   `arXiv:2412.16452v1`)**:
   Corollary 2 and Proposition 1(II) retain the assumption $\bar\beta_0(\tau) <
   \Delta^{\mathrm{deny}} / \Delta_0$ without requiring the envelope separation $\tau <
   \kappa(\tau)$ (respectively $\tau \Delta_0 < \kappa(\tau) \Delta_1$). When
   $\bar\beta_0(\tau)\Delta_0 < \Delta^{\mathrm{deny}}$ holds alongside $\kappa(\tau) < \tau$,
   both `knownBetaBound τ κ Δ̄₀ Δ̄₁ Δ^deny` and `priorNullBound τ κ Δ₀ Δ₁ Δ^deny` become
   negative while `bayesFDR > 0` and $q_0 > 0$.
   - *Counterexample*: `Papers.arxiv_2412_16452.erratum_corPosNull_kappa_lt_tau_counterexample`
     gives a simple-vs.-simple model with $C = 1$, $R = 2$, $\tau = 4/5$, $\kappa = 3/5$,
     $\beta_0 = 1/10$, $\beta_1 = 3/5$, and $q_0 = 1/10$ where `OptsIn` holds, yet
     `knownBetaBound` $= -4/5 < 1/55 =$ `bayesFDR` and `priorNullBound` $= -1/2 < 1/10 = q_0$.
   - *Sharp formalization*: `corPosNull` and `corPosNull_sSup` require only $\tau < \kappa$, and
     `propPriorElicit_partTwo` requires $\tau \Delta_0 < \kappa \Delta_1$ together with
     $\bar\beta_0(\tau) \Delta_0 \le \Delta^{\mathrm{deny}}$ to chain `q₀ ≤ (I) ≤ (II)` (when
     $\tau \Delta_0 > \Delta^{\mathrm{deny}}$ under envelope separation, both conservative bounds
     exceed $1$ and hold automatically).
