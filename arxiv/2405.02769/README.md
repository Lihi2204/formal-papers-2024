# Linear Convergence of Independent Natural Policy Gradient in Games with Entropy Regularization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of the preprint:

- **Authors**: Youbang Sun, Tao Liu, P. R. Kumar, Shahin Shahrampour
- **Title**: *Linear Convergence of Independent Natural Policy Gradient in Games with Entropy Regularization*
- **arXiv**: `arXiv:2405.02769v1` (https://arxiv.org/abs/2405.02769)

## Source & Attribution

- **Title**: *Linear Convergence of Independent Natural Policy Gradient in Games with Entropy Regularization*
- **Author(s)**: Youbang Sun, Tao Liu, P. R. Kumar, Shahin Shahrampour
- **Copyright**: Copyright © 2024 Youbang Sun, Tao Liu, P. R. Kumar, Shahin Shahrampour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.02769 (`arXiv:2405.02769v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying documentation in this README are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every mathematical definition, equation, lemma, and theorem in `arXiv:2405.02769v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2405_02769`, with zero external megatheorems and zero open-conjecture assumptions, stated directly on canonical `Mathlib` and `PaperLib` carriers (`ProbabilityTheory.IsProbDist`, `Finset.softmax`, `Finset.logSumExp`, `GameTheory.multilinearPayoff`, `GameTheory.IsNashEquilibriumOn`, `GameTheory.playerRegretOn`, `GameTheory.l1NormVec`, `InformationTheory.discreteKLDiv`, `Matrix.pinv`, `Real.negMulLog`, `dotProduct`, and the Pi sup norm `‖·‖`):

- **Section II (Problem Formulation)**: Multi-agent tabular strategic games $\mathcal{G} = (n, \mathcal{A}, \{r_i\}_{i \in [n]})$ with finite non-empty action spaces $\mathcal{A}_i$ and rewards $r_i : \mathcal{A} \to [0, 1]$, decentralized joint policies $\pi \in \prod_{i \in [n]} \Delta(\mathcal{A}_i)$, expected rewards $r_i(\pi)$ via `GameTheory.multilinearPayoff`, marginalized rewards $\bar{r}_i(a_i)$, Definition 2.1 (Nash Equilibrium via `GameTheory.IsNashEquilibriumOn`, with existence via `GameTheory.exists_isMixedNashEquilibrium`), Shannon entropy $\mathcal{H}(\pi_i)$ via `Real.negMulLog`, entropy-regularized rewards $\hat{r}_i(\pi) = r_i(\pi) + \tau \mathcal{H}(\pi_i)$, Definition 2.2 (Quantal Response Equilibrium), and the Boltzmann fixed-point characterization $\pi_i^*(a_i) \propto \exp(\bar{r}_i(a_i)/\tau)$.
- **Section III.A & Appendix A (Algorithm Update & Policy Gradient Calculation)**: Softmax parameterization via `Finset.softmax`, exact coordinate derivative of the softmax map ($\frac{\partial \pi_i(a_j)}{\partial \theta_i(a_k)} = \mathbb{1}_{j=k}\pi_i(a_j) - \pi_i(a_j)\pi_i(a_k)$), exact policy gradient of the entropy-regularized reward ($\frac{\partial \hat{r}_i(\pi)}{\partial \theta_i(a_k)} = \pi_i(a_k)(\bar{r}_i(a_k) - \tau \log \pi_i(a_k) - \hat{r}_i(\pi))$), Fisher information matrix $\mathcal{F}_{\theta_i}$ and its equality with the softmax Jacobian, the parameter-space NPG update (Equation (1)) using the Moore–Penrose pseudoinverse `Matrix.pinv`, exact equivalence with the multiplicative independent NPG update rule $\pi_i^{k+1}(a_i) \propto \pi_i^k(a_i)^{1 - \eta \tau} \exp(\eta \bar{r}_i^k(a_i))$ (Equation (2)), Boltzmann best-response stationarity, and single-agent convergence (Equation (3)) for $0 < \eta \tau < 1$.
- **Section III.B & Appendix B (Convergence Analysis)**: Definition of $\mathrm{QRE\text{-}gap}(\pi)$ via `GameTheory.playerRegretOn`, recovery of $\mathrm{NE\text{-}gap}(\pi)$ at $\tau = 0$, equivalence $\mathrm{QRE\text{-}gap}(\pi) = 0 \iff \text{QRE}$, the KL-divergence identity $\mathrm{QRE\text{-}gap}^k = \tau \max_{i \in [n]} \mathrm{KL}(\pi_i^k \| \pi_i^{k*})$ via `InformationTheory.discreteKLDiv` (Equation (4)), the auxiliary sequence $\{\xi_i^k\}$ and its log-recurrence (Equations (5)–(6)), Lemma 3.1 ($2$-Lipschitz bound for log-softmax), Lemma 3.2 ($L^1$ subadditivity for product policies), and Theorem 3.3 (linear convergence of $\mathrm{QRE\text{-}gap}^k$ under sufficient entropy regularization $\tau > 2 \sum_{i \in [n]} |\mathcal{A}_i|$).
- **Section IV (Benchmark Game Settings & Markov Game Update)**: Concrete models for the 3-agent synthetic game setting ($|\mathcal{A}_1| = 3, |\mathcal{A}_2| = 4, |\mathcal{A}_3| = 5$) with learning rate $\eta_\tau = \frac{1}{2(\tau - 2\sum_i |\mathcal{A}_i|)}$, the 5-agent ring network zero-sum polymatrix game setting ($|\mathcal{A}_1| = \dots = |\mathcal{A}_5| = 10$), and the state-conditioned entropy-regularized NPG update rule for Markov games. Numerical simulation plots in Section IV are empirical illustrations and are not replicated as raw data tables.

## Section-to-Module Mapping

| Paper section (`arXiv:2405.02769v1`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section II (Notations, Multi-Agent Games, Entropy Regularization, Definitions 2.1–2.2) | `Papers/arxiv-2405.02769/Defs.lean` | `IsPosProbDist`, `IsProportionalExp`, `StrategicGame`, `IsJointPolicy`, `IsPosJointPolicy`, `jointDist`, `StrategicGame.expectedReward`, `StrategicGame.marginalReward`, `StrategicGame.IsNashEquilibrium`, `StrategicGame.exists_isNashEquilibrium`, `shannonEntropy`, `StrategicGame.regReward`, `StrategicGame.IsQRE`, `StrategicGame.qreBestResponse` |
| Section II.B (QRE Characterization), Section III.B (Lemmas 3.1–3.2), Appendix B | `Papers/arxiv-2405.02769/GameFormulation.lean` | `l1NormVec_le_card_mul_norm`, `norm_sub_le_norm_log_sub`, `norm_log_softmax_sub_le`, `norm_log_sub_le_two_mul_of_isProportionalExp`, `regReward_qreBestResponse_sub_update`, `regReward_update_le_qreBestResponse`, `isQRE_iff_eq_qreBestResponse`, `l1NormVec_jointDist_sub_le`, `sum_abs_prod_sub_le`, `StrategicGame.norm_marginalReward_sub_le_sum` |
| Section III.A (Algorithm Update, Equations (1)–(3)), Appendix A | `Papers/arxiv-2405.02769/PolicyGradient.lean` | `softmaxJacobian`, `hasDerivAt_softmax_coord`, `hasDerivAt_log_softmax_coord`, `StrategicGame.policyGradient`, `hasDerivAt_regReward_softmax_coord`, `fisherMatrix`, `fisherMatrix_eq_softmaxJacobian`, `StrategicGame.npgParamStep`, `softmax_npgParamStep_eq_npgAgentStep`, `StrategicGame.npgAgentStep`, `StrategicGame.npgStep`, `StrategicGame.npgIter`, `npgAgentStep_qreBestResponse_fixedPoint`, `StrategicGame.singleAgentNpgIter`, `tendsto_singleAgentNpgIter` |
| Section III.B (Convergence Analysis, Equations (4)–(6), Theorem 3.3) | `Papers/arxiv-2405.02769/Convergence.lean` | `StrategicGame.agentQreGap`, `StrategicGame.qreGap`, `StrategicGame.neGap`, `qreGap_zero_eq_neGap`, `qreGap_eq_tau_mul_max_kl`, `qreGap_eq_tau_mul_max_dotProduct_log_sub`, `qreGap_eq_zero_iff_isQRE`, `StrategicGame.auxSeq`, `log_auxSeq_succ_sub_div_tau`, `qreGap_npgIter_le`, `qreGap_npgIter_le_abs`, `npgContractionRate_pos`, `npgContractionRate_lt_one`, `tendsto_qreGap_npgIter_zero` |
| Theorem 3.3 Step-Size Overshoot Counterexample | `Papers/arxiv-2405.02769/Counterexample.lean` | `overshootGame`, `overshootGame_nonconstant`, `overshootInitPolicy`, `overshootGame_npgIter_one`, `overshootGame_qreGap_npgIter_one`, `thm_static_overshoot_counterexample` |
| Section IV.A–C (Synthetic 3-Agent Game, 5-Agent Ring Network Zero-Sum Game, Markov Game Update) | `Papers/arxiv-2405.02769/Benchmarks.lean` | `SynAction`, `paperLearningRate`, `qreGap_npgIter_paperLearningRate_le`, `synBenchmarkGame`, `synBenchmarkGame_qreGap_le`, `RingAction`, `ringPolymatrixGame`, `ringZeroSumGame`, `sum_ringZeroSumGame_reward_sub_half`, `ringZeroSumGame_qreGap_le`, `markovNpgAgentStep`, `markovNpgStep`, `markovNpgAgentStep_zero_gamma_eq_npgAgentStep` |
| Top-level umbrella re-export | `Papers/arxiv-2405.02769.lean` | Re-exports `Defs`, `GameFormulation`, `PolicyGradient`, `Convergence`, `Counterexample`, and `Benchmarks` |

## Formalization Notes

This section records statement adjustments identified while formalizing **Youbang Sun, Tao Liu, P. R. Kumar, and Shahin Shahrampour**, *"Linear Convergence of Independent Natural Policy Gradient in Games with Entropy Regularization"*, `arXiv:2405.02769v1` (`main.tex`).

### Theorem 3.3 (`thm:static`, `main.tex` lines 359–368): Step-Size Upper Bound $0 < \eta \le 1 / \tau$ and Maximum over Agents $i \in [n]$

- **Statement location**: Section III.B, `thm:static` (`main.tex`, lines 359–368):
  > Consider a static game with independent NPG update shown in (2), with the regularization factor $\tau > 2 \sum_{i \in [n]} |\mathcal{A}_i|$ and learning rate $\eta < \frac{1}{\tau - 2 \sum_{i \in [n]} |\mathcal{A}_i|}$. We have
  > $$\textit{QRE-gap}^k \le 2\tau \left(1 - \eta \tau + 2\eta \sum_i |\mathcal{A}_i|\right)^k \|\log \pi_i^0 - \log \pi_i^{0*}\|_\infty,$$
  > where $\pi_i^{0*} \propto \exp(\bar{r}_i^0 / \tau)$.
- **Proof location**: Section III.B, proof of `thm:static` (`main.tex`, lines 389–395 and line 409).

#### Description of the adjustment

1. **Step-size condition $0 < \eta \le 1 / \tau$ vs. $\eta < \frac{1}{\tau - 2\sum_{i \in [n]} |\mathcal{A}_i|}$**:
   The single-agent convergence display `eq:optimal_pi` (`main.tex`, line 273) states the step-size regime $0 < \eta \tau < 1$ (so $1 - \eta \tau > 0$). In the multi-agent proof (`main.tex`, lines 389–391), applying the triangle inequality to the auxiliary-sequence recurrence `eq:aux-iter` (`main.tex`, lines 324–326),
   $$\log \xi_i^{k+1}(a_i) - \frac{\bar{r}_i^{k+1}(a_i)}{\tau} = (1 - \eta \tau)\left(\log \xi_i^k(a_i) - \frac{\bar{r}_i^k(a_i)}{\tau}\right) + \frac{\bar{r}_i^k(a_i) - \bar{r}_i^{k+1}(a_i)}{\tau},$$
   yields the factor $|1 - \eta \tau|$ rather than $(1 - \eta \tau)$. Replacing $|1 - \eta \tau|$ by $1 - \eta \tau$ on line 390 requires $1 - \eta \tau \ge 0$, i.e., $\eta \le \frac{1}{\tau}$.

   Because $\tau > \tau - 2 \sum_{i \in [n]} |\mathcal{A}_i| > 0$, one always has
   $$\frac{1}{\tau} < \frac{1}{\tau - 2 \sum_{i \in [n]} |\mathcal{A}_i|}.$$
   When $\eta$ is chosen in the interval $\left(\frac{1}{\tau}, \frac{1}{\tau - 2\sum_{i \in [n]} |\mathcal{A}_i|}\right)$, the exponent $1 - \eta \tau$ is negative while $1 - \eta \tau + 2\eta \sum_{i \in [n]} |\mathcal{A}_i| = 1 - \eta\left(\tau - 2\sum_{i \in [n]} |\mathcal{A}_i|\right) \in (0, 1)$, and for $\eta \tau > 2$ the multiplicative update overshoots and amplifies log-policy deviations instead of contracting them.

2. **Maximum over agents $i \in [n]$ on the right-hand side**:
   In the theorem display on line 363, the index $i$ in $\|\log \pi_i^0 - \log \pi_i^{0*}\|_\infty$ is written without $\max_{i \in [n]}$, whereas the concluding line of the proof (`main.tex` line 409) writes the intended quantity $\max_{i \in [n]} \|\log \pi_i^0 - \log \pi_i^{0*}\|_\infty$.

### Compiling counterexample on genuine carriers

In `Papers/arxiv-2405.02769/Counterexample.lean`, `overshootGame` is a non-constant 2-player $2 \times 2$ tabular strategic game ($n = 2$, $|\mathcal{A}_1| = |\mathcal{A}_2| = 2$, $\sum_{i \in [2]} |\mathcal{A}_i| = 4$) with rewards in $\{0, 1\} \subset [0, 1]$ given by $r_1(a_1, a_2) = \mathbb{1}_{a_2 = 0}$ and $r_2(a_1, a_2) = \mathbb{1}_{a_1 = 0}$. With $\tau = 10 > 8 = 2 \sum_{i \in [2]} |\mathcal{A}_i|$, $\eta = \frac{2}{5} \in \left(0, \frac{1}{\tau - 2\sum_{i \in [2]} |\mathcal{A}_i|}\right) = \left(0, \frac{1}{2}\right)$, and strictly positive initial policies $\pi_1^0 = \pi_2^0 = \left(\frac{2}{3}, \frac{1}{3}\right) \in \Delta(\mathcal{A}_i)$ (`overshootInitPolicy`):

- At $k = 0$, $\pi_i^{0*} = \left(\frac{1}{2}, \frac{1}{2}\right)$ and $\|\log \pi_i^0 - \log \pi_i^{0*}\|_\infty = \log\left(\frac{3}{2}\right)$ for both agents, so the right-hand side of Theorem 3.3 at $k = 1$ evaluates to
  $$2\tau \left(1 - \eta \tau + 2\eta \sum_{i \in [2]} |\mathcal{A}_i|\right)^1 \max_{i \in [2]} \|\log \pi_i^0 - \log \pi_i^{0*}\|_\infty = 20 \cdot \frac{1}{5} \log\left(\frac{3}{2}\right) = 4 \log\left(\frac{3}{2}\right).$$
- Because $1 - \eta \tau = -3$, the first NPG iterate is $\pi_i^1 = \left(\frac{1}{9}, \frac{8}{9}\right)$, with actual QRE-gap
  $$\mathrm{QRE\text{-}gap}(\pi^1) = 10 \left(\frac{1}{9} \log\left(\frac{2}{9}\right) + \frac{8}{9} \log\left(\frac{16}{9}\right)\right) > 4 \log\left(\frac{3}{2}\right).$$

This is formalized in `Papers.arxiv_2405_02769.thm_static_overshoot_counterexample` (`Papers/arxiv-2405.02769/Counterexample.lean`).

### Repaired statements

In `Papers/arxiv-2405.02769/Convergence.lean`, we formalize both sharp versions of Theorem 3.3:

- `Papers.arxiv_2405_02769.qreGap_npgIter_le`: Under $\tau > 2 \sum_{i \in [n]} |\mathcal{A}_i|$ and $0 < \eta \le \frac{1}{\tau}$ (which automatically implies $\eta < \frac{1}{\tau - 2\sum_{i \in [n]} |\mathcal{A}_i|}$ via `eta_lt_inv_tau_sub_two_mul_sum_card` and $0 < 1 - \eta \tau + 2\eta \sum_{i \in [n]} |\mathcal{A}_i| < 1$ via `npgContractionRate_pos` and `npgContractionRate_lt_one`),
  $$\mathrm{QRE\text{-}gap}(\pi^k) \le 2\tau \left(1 - \eta \tau + 2\eta \sum_{i \in [n]} |\mathcal{A}_i|\right)^k \max_{i \in [n]} \|\log \pi_i^0 - \log \pi_i^{0*}\|_\infty.$$
- `Papers.arxiv_2405_02769.qreGap_npgIter_le_abs`: For all $\tau > 0$ and $\eta > 0$, keeping $|1 - \eta \tau|$ in the triangle inequality,
  $$\mathrm{QRE\text{-}gap}(\pi^k) \le 2\tau \left(|1 - \eta \tau| + 2\eta \sum_{i \in [n]} |\mathcal{A}_i|\right)^k \max_{i \in [n]} \|\log \pi_i^0 - \log \pi_i^{0*}\|_\infty.$$
- In addition, `Papers.arxiv_2405_02769.qreGap_npgIter_paperLearningRate_le` (`Papers/arxiv-2405.02769/Benchmarks.lean`) verifies that the learning rate $\eta_\tau = \frac{1}{2(\tau - 2\sum_{i \in [n]} |\mathcal{A}_i|)}$ used in Section IV.A (`main.tex` line 471) satisfies $0 < \eta_\tau \le \frac{1}{\tau}$ for all $\tau \ge 4 \sum_{i \in [n]} |\mathcal{A}_i|$, yielding a constant geometric contraction factor of $\frac{1}{2}$ per iteration.
