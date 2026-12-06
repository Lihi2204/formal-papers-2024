# Improved Model-Free Bounds for Multi-Asset Options Using Option-Implied Information and Deep Learning

Lean 4 formalization of Evangelia Dragazi, Shuaiqiang Liu, and Antonis Papapantoleon, *"Improved model-free bounds for multi-asset options using option-implied information and deep learning"* (`arXiv:2404.02343v1`).

## Formalization Notes

The notes below record mathematical statement and proof discrepancies identified while formalizing Evangelia Dragazi, Shuaiqiang Liu, and Antonis Papapantoleon, *"Improved model-free bounds for multi-asset options using option-implied information and deep learning"*, `arXiv:2404.02343v1` (`main.tex`), together with verified Lean 4 counterexamples on genuine market objects satisfying all standing assumptions and the corresponding sharp amended theorems.

### 1. Section 3 (Proposition 3.1, `main.tex:775–789`): Primal Attainment in $C_b(\mathbb{R})$ and Unconditional `(2) ⇒ (1)`

- **Source statements (`arXiv:2404.02343v1`, `main.tex:775–789`)**:
  1. Lines 775–776 cite Bartl, Cheridito, Kupper, and Tangpi (2017, Proposition 2.8) to conclude that there exists an optimal trading strategy $(\psi^\star, b^\star) \in \Theta(f)$ with bounded continuous single-asset components $\psi^\star_j \in C_b(\mathbb{R})$ attaining $\Phi(f) = \pi(\psi^\star, b^\star)$.
  2. Proposition 3.1 (lines 779–789) states unconditionally for any bounded continuous payoff $f$, nonempty $\mathcal{Q}$, and coercive couplings that for any $\mu^\star \in \mathcal{Q}$:
     - (1) there exists $(\psi, b) \in \Theta(f)$ with $\sum_j \psi_j(x_j) + \sum_i b_i \phi_i(x) = f(x)$ $\mu^\star$-almost everywhere, if and only if
     - (2) $\Phi(f) = \int_{\mathbb{R}^d} f \, \mathrm{d}\mu^\star$.
     The proof of `(2) ⇒ (1)` (lines 791–802) invokes the existence of an attaining strategy $(\psi, b) \in \Theta(f)$ from line 776.
- **Note**: In Bartl, Cheridito, Kupper, and Tangpi (2017, Proposition 2.8), primal attainment is established in the larger class of $L^1(\nu_j)$ Borel-measurable single-asset payoffs rather than in $C_b(\mathbb{R})$. When $\Theta(f)$ is restricted to bounded continuous single-asset legs $\psi_j \in C_b(\mathbb{R})$ as defined in Section 2 (`main.tex:397–402`), both primal attainment in $\Theta(f)$ and the implication `(2) ⇒ (1)` can fail even when all standing, no-arbitrage, and derivative-portfolio coercivity assumptions hold.
- **Verified Lean Counterexample (`StaircaseSetup.lean`, `StaircaseCoercivity.lean`, `StaircaseCounterexample.lean`)**:
  In `section3_optimalStrategies_counterexample` (combining `ceOptimalMeasure_mem`, `ce_not_existsUniformStrongArbitrage`, `ce_coercive`, `ceOptimalMeasure_optimal`, `ce_not_exists_attaining_strategy`, and `ce_not_exists_ae_replicating_strategy`), we construct a 2-asset market `(ceMarginals, ceOption, cePrice, ceTarget)` with one bounded continuous multi-asset option `ceOption 0` and bounded continuous target `ceTarget` supported on staircase atoms `ceX n = 1 / (n + 1)` and `ceY n = n`:
  - `ceMarginals 0` and `ceMarginals 1` are Borel probability measures (`instIsProbabilityMeasureCeMarginals`), `cePrice 0 ≥ 0` (`cePrice_nonneg`), and `ceOptimalMeasure ∈ consistentMeasures ceMarginals ceOption cePrice` (`ceOptimalMeasure_mem`), whence uniform strong arbitrage does not exist (`ce_not_existsUniformStrongArbitrage`).
  - Derivative portfolio coercivity holds for every nonzero $b \in \mathbb{R}^1$: there exist couplings $\mu_{\mathrm{neg}}, \mu_{\mathrm{pos}}$ of `ceMarginals` with $\int b_0 \phi_0 \, \mathrm{d}\mu_{\mathrm{neg}} < b_0 p_0 < \int b_0 \phi_0 \, \mathrm{d}\mu_{\mathrm{pos}}$ (`ce_coercive`).
  - `ceOptimalMeasure` attains the superhedging price: `superhedgingPrice ceMarginals ceOption cePrice ceTarget = ∫ x, ceTarget x ∂ceOptimalMeasure = 10 / 9` (`ceOptimalMeasure_optimal`).
  - Yet every `ceOptimalMeasure`-a.e. replicating strategy would force $\psi_0(\mathrm{ceX}(2k+1)) - \psi_0(\mathrm{ceX}(2k+2)) \ge 1$ for all $k \ge 2$ while $\mathrm{ceX}(2k+1), \mathrm{ceX}(2k+2) \to 0$, contradicting continuity of $\psi_0$ at $0$. Hence neither a `ceOptimalMeasure`-a.e. replicating strategy (`ce_not_exists_ae_replicating_strategy`) nor an attaining strategy (`ce_not_exists_attaining_strategy`) exists in `superhedgingStrategies ceOption ceTarget`.
- **Adjusted formulations (`OptimalStrategies.lean`, `StaircaseCounterexample.lean`)**:
  - **Sound sufficiency**: Direction `(1) ⇒ (2)` holds unconditionally over $C_b(\mathbb{R})$ (`integral_eq_superhedgingPrice_of_ae_eq`).
  - **Attainment-conditional equivalence**: Under the additional assumption that an attaining strategy exists in `superhedgingStrategies φ f`, `(1) ↔ (2)` holds over $C_b(\mathbb{R})$ (`exists_strategy_ae_eq_iff_integral_eq`).
  - **Unconditional $L^1(\mu^\star)$ $\varepsilon$-replication characterization**: Without assuming primal attainment over $C_b(\mathbb{R})$, $\Phi(f) = \int f \, \mathrm{d}\mu^\star$ if and only if for every $\varepsilon > 0$ there exists $(\psi, b) \in \Theta(f)$ with $\int |\sum_j \psi_j(x_j) + \sum_i b_i \phi_i(x) - f(x)| \, \mathrm{d}\mu^\star(x) < \varepsilon$ (`forall_pos_exists_strategy_integral_abs_sub_lt_iff`), verified on the staircase market in `ce_forall_pos_exists_strategy_integral_abs_sub_lt`.
  - **Relaxed $L^1(\nu)$ Borel strategy class**: Extending single-asset strategies to Borel-measurable functions $\psi_j \in L^1(\nu_j)$ (`measurableSuperhedgingStrategies`) restores both primal attainment (`ceBorelPsi`, `ce_exists_measurableStrategy_attaining`) and the exact equivalence `(1) ↔ (2)` (`exists_measurableStrategy_ae_eq_iff_integral_eq`, `ce_measurableStrategy_ae_eq_iff_integral_eq`).

### 2. Section 2 (Proposition 2.4, Steps I–II, `main.tex:481–531`): Additivity and Linearity Claims for $\Theta$ and $\Phi$

- **Source statements (`arXiv:2404.02343v1`, `main.tex:481–531`)**:
  - Step I (lines 481, 492–501) writes $\Theta(f) + \Theta(g) = \Theta(f + g)$, arguing for $\Theta(f + g) \subset \Theta(f) + \Theta(g)$ by writing $\psi = \psi^+ - \psi^-$ and $b = b^+ - b^-$; however, $(\psi^+, b^+)$ and $(-\psi^-, -b^-)$ do not generally lie in $\Theta(f)$ and $\Theta(g)$, respectively.
  - Step II (lines 503, 521–531) concludes that $\Phi$ is linear and $\Phi(f + g) = \Phi(f) + \Phi(g)$.
- **Note**: In general, $\Theta$ satisfies only the inclusion $\Theta(f) + \Theta(g) \subseteq \Theta(f + g)$ and $\Phi$ is sublinear (subadditive and positively homogeneous) rather than linear or additive. Indeed, linearity would yield $\Phi(f) + \Phi(-f) = \Phi(0) = 0$, whereas by Theorem 2.3, $\Phi(f) + \Phi(-f) = \sup_{\mu \in \mathcal{Q}} \int f \, \mathrm{d}\mu - \inf_{\mu \in \mathcal{Q}} \int f \, \mathrm{d}\mu > 0$ whenever the model-free upper and lower bounds do not coincide.
- **Verified Lean Counterexamples (`Experiments1.lean`)**:
  In the 3-asset two-point marginal market (`threeAssetMarginal`, no extra traded options) with bounded continuous payoff `f = threeAssetTargetPayoff`:
  - `superhedgingPrice_not_additive_witness` proves absence of uniform strong arbitrage and $\Phi(f + (-f)) = 0 < 3 / 2 \le \Phi(f) + \Phi(-f)$.
  - `superhedgingStrategies_not_additive_witness` proves $(0, 0) \in \Theta(f + (-f)) \setminus (\Theta(f) + \Theta(-f))$, so $\Theta(f + (-f)) \neq \Theta(f) + \Theta(-f)$.
- **Adjusted formulations (`Market.lean`, `Duality.lean`)**:
  `Market.lean` establishes positive homogeneity for $\lambda > 0$ (`superhedgingStrategies_smul`, `superhedgingPrice_smul_of_nonneg`), superadditivity $\Theta(f) + \Theta(g) \subseteq \Theta(f + g)$ (`add_mem_superhedgingStrategies`), and subadditivity $\Phi(f + g) \le \Phi(f) + \Phi(g)$ (`superhedgingPrice_add_le`), from which convexity (`convexOn_superhedgingPrice`) follows directly without additivity of $\Theta$ or $\Phi$.

### 3. Formalization Notes on Section 2 Proofs

The statements of Lemma 2.5 (`main.tex:553–555`), Proposition 2.4 (`main.tex:443–449`), and Proposition 2.6 (`main.tex:594–603`) hold as stated (assuming $d \ge 1$ primary assets as set in $\mathcal{J} = \{1, \dots, d\}$). In formalizing their proofs in `Market.lean` and `Duality.lean`, several minor proof-text steps were handled directly:
- In Step IV of Proposition 2.4 (`main.tex:544–548`), linearity is invoked to deduce continuity from above (with a sign typo writing $\Phi(f) \ge 1$ instead of $\Phi(f) \ge -1$ on line 547); `tendsto_superhedgingPrice_of_antitone` instead proves $u_n \searrow 0 \implies \Phi(u_n) \searrow 0$ directly via Dini's theorem on compact boxes and tightness of the marginal probability measures $\nu_j$.
- In the proof of Lemma 2.5 (`main.tex:564`), $\sum_i b_i \phi_i$ is written where the portfolio cost is $\sum_i b_i p_i$; `superhedgingPrice_const` uses the market cost functional `strategyCost`.
- In Proposition 2.6 (`main.tex:605–723`), Case (i) (`line 609`) treats only $\mu(\mathbb{R}^d) > 1$ (omitting $0 \le \mu(\mathbb{R}^d) < 1$), and Cases (iii)–(iv) (`lines 641–723`) restrict $\phi_i$ without loss of generality to an orthant $A^i$. `measureConvexConjugate_superhedgingPrice_of_notMem` proves the full indicator characterization unconditionally across all finite Borel measures by testing with constant payoffs $m = \pm 1$ when $\mu(\mathbb{R}^d) \neq 1$ and directly with $\pm \phi_i$ when $\int \phi_i \, \mathrm{d}\mu \neq p_i$.

## Source & Attribution

- **Title**: *Improved model-free bounds for multi-asset options using option-implied information and deep learning*
- **Author(s)**: Evangelia Dragazi, Shuaiqiang Liu, Antonis Papapantoleon
- **Copyright**: Copyright © 2024 Evangelia Dragazi, Shuaiqiang Liu, Antonis Papapantoleon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02343 (`arXiv:2404.02343v1`); arXiv q-fin.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean declarations in `Papers/arxiv_2404_02343.lean`, `Papers/arxiv_2404_02343/*.lean`, and the supporting module `PaperLib/MeasureTheory/DaniellStone/BoundedContinuous.lean` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or megatheorems.

- **Section 2**: Formalizes the $d$-asset market setup (`consistentMeasures`, `strategyPayoff`, `superhedgingStrategies`, `strategyCost`, `superhedgingPrice`, `erealSuperhedgingPrice`), uniform strong arbitrage (`IsUniformStrongArbitrage`, `ExistsUniformStrongArbitrage`), constant calibration (Lemma 2.5, `superhedgingPrice_const`), structural properties of $\Phi$ (monotonicity, positive homogeneity, subadditivity, convexity, norm bound, and order-continuity from above via Dini's theorem and marginal tightness), the Fenchel–Legendre dual representation (Proposition 2.4) via a standalone proof of Bartl–Cheridito–Kupper–Tangpi convex duality in `PaperLib.MeasureTheory.DaniellStone.BoundedContinuous`, the convex conjugate indicator formula (Proposition 2.6), superhedging and subhedging duality with dual attainment (Theorem 2.3), and the Fundamental Theorem of Asset Pricing (Theorem 2.2).
- **Section 3**: Formalizes the sound sufficiency direction `(1) ⇒ (2)` of Proposition 3.1 (`integral_eq_superhedgingPrice_of_ae_eq`), repaired equivalences both under primal attainment in $C_b(\mathbb{R})$ (`exists_strategy_ae_eq_iff_integral_eq`) and unconditionally via $L^1(\mu^\star)$ $\varepsilon$-replication (`forall_pos_exists_strategy_integral_abs_sub_lt_iff`), and the relaxed $L^1(\nu)$ Borel strategy class (`measurableSuperhedgingStrategies`, `exists_measurableStrategy_ae_eq_iff_integral_eq`). An explicit 2-asset staircase counterexample (`section3_optimalStrategies_counterexample`) shows that $C_b(\mathbb{R})$ primal attainment and unconditional `(2) ⇒ (1)` in Proposition 3.1 fail under all standing, no-arbitrage, and coercivity hypotheses while holding in the $L^1(\nu)$ Borel class. See `## Formalization Notes`.
- **Section 4**: Formalizes restricted and exterior-penalized superhedging problems (`approxSuperhedgingPrice`, `penalizedSuperhedgingPrice`, `compactReLuApproxPrice`, `compactReLuPenalizedPrice`), comparison and penalty-monotonicity theorems, the neural-network hypothesis classes (`boundedMlpHypothesisClass`, `experimentReLuMlpSpec` matching Table 1, `reluHypothesisClass`), unconditional universal-approximation convergence for 1-hidden-layer ReLU networks (`tendsto_approxSuperhedgingPrice_reluHypothesisClass`, `tendsto_compactReLuApproxPrice_atTop`), fixed-width exterior-penalty convergence (`tendsto_compactReLuPenalizedPrice_atTop_penalty`), and joint width-and-penalty schedule convergence (`exists_schedule_tendsto_compactReLuPenalizedPrice`).
- **Section 5**: Formalizes option payoffs (call-on-max, call-on-min, put-on-min, equally weighted basket call, and bounded capped variants with pointwise payoff orderings), nested option-implied information monotonicity (`superhedgingPrice_anti_of_embed`, `superhedgingPrice_anti_of_subset`, `reference_le_superhedgingPrice`), the multivariate Gaussian benchmark model (`gaussianBenchmarkMeasure`), verified positive semidefiniteness of the 3-asset and 6-asset correlation and covariance matrices (`posSemidef_exp1CorrelationMatrix`, `posSemidef_exp2CorrelationMatrix`), the full monotonicity lattices for Experiment 1 (`exp1CaseBound_chain_one`, `exp1CaseBound_chain_two`, `exp1CaseBound_supersedes`) and Experiment 2 (`exp2CaseBound_chain_additional`, `exp2CaseBound_chain_relevant`, `exp2CaseBound_cross_lattice`), concrete solved market witnesses (`twoAssetCallOnMaxWitness`, `threeAssetCallOnMaxWitness`, `sixAssetRelevantBasketWitness`), and subadditivity counterexamples for Proposition 2.4 (`superhedgingPrice_not_additive_witness`, `superhedgingStrategies_not_additive_witness`). Empirical Adam/SGD training trajectories (Figures 5.1–5.4) and CPU wall-clock timings (Section 5.3, Table 2) are numerical measurements rather than mathematical theorems and are not formalized as runtime claims.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2404_02343.lean`](Papers/arxiv_2404_02343/) | Root export importing all modules of the formalization |
| [`Market.lean`](Papers/arxiv_2404_02343/Market.lean) | Consistent measures, semi-static strategies, arbitrage, structural properties of $\Phi$, constant calibration (Lemma 2.5) |
| [`Duality.lean`](Papers/arxiv_2404_02343/Duality.lean) | Proposition 2.4, Proposition 2.6, Theorem 2.3, subhedging duality, Theorem 2.2 |
| [`OptimalStrategies.lean`](Papers/arxiv_2404_02343/OptimalStrategies.lean) | Section 3 / Proposition 3.1 sufficiency `(1) ⇒ (2)`, $L^1(\mu^\star)$ $\varepsilon$-replication, $L^1(\nu)$ Borel strategy framework |
| [`StaircaseSetup.lean`](Papers/arxiv_2404_02343/StaircaseSetup.lean) | 2-asset staircase market data, probability normalization, consistency, no-arbitrage |
| [`StaircaseCoercivity.lean`](Papers/arxiv_2404_02343/StaircaseCoercivity.lean) | Derivative portfolio coercivity of the 2-asset staircase market |
| [`StaircaseCounterexample.lean`](Papers/arxiv_2404_02343/StaircaseCounterexample.lean) | Dual optimality, $C_b(\mathbb{R})$ non-attainment/non-replication, $L^1(\nu)$ Borel attainment |
| [`Penalization.lean`](Papers/arxiv_2404_02343/Penalization.lean) | Table 1 ReLU MLP spec, $\Phi^m \to \Phi$, exterior penalization, joint $m, \gamma_m \to \infty$ convergence |
| [`Experiments1.lean`](Papers/arxiv_2404_02343/Experiments1.lean) | Payoffs, nested monotonicity, Gaussian benchmark, Experiment 1 hierarchy, 2/3-asset & Proposition 2.4 witnesses |
| [`Experiments2.lean`](Papers/arxiv_2404_02343/Experiments2.lean) | Experiment 2 $6\times 6$ PSD covariance, additional vs. relevant info lattice, 6-asset basket witness |
| [`PaperLib.MeasureTheory.Integral.Daniell.BoundedContinuous`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Integral/Daniell/BoundedContinuous.lean) | Borel Daniell–Stone representation on $C_b(X)$ and Bartl–Cheridito–Kupper–Tangpi convex duality |
