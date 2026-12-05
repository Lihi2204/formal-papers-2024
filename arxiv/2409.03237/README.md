# Robust Q-Learning under Corrupted Rewards (`arXiv:2409.03237v1`)

Lean 4 formalization of Sreejeet Maity and Aritra Mitra, *Robust Q-Learning under Corrupted
Rewards* (`arXiv:2409.03237v1`).

## Formalization Notes

The notes below record minor discrepancies and formalization choices identified when formalizing
Sreejeet Maity and Aritra Mitra, *Robust Q-Learning under Corrupted Rewards*
(`arXiv:2409.03237v1`), in Lean 4, together with a compiling counterexample and adjusted
formulations.

### 1. Off-by-One in the Case-I Burn-In Error Bound (Eq. `(19)`)

- **Source location**: `main.tex`, lines 533–537 (Case I of the proof of Lemma 5 in
  `arXiv:2409.03237v1`).
- **Note**: For $t \in \{0, \dots, T_{\lim}\}$ and $(s, a) \in \mathcal{S} \times
  \mathcal{A}$, the proof bounds $|\mathcal{E}_k(s, a)| \le 3\bar{r}$ and $(1 - \alpha)^{t - k}
  \le 1$, and then writes
  $$\sum_{k=0}^{T_{\lim}} (1 - \alpha)^{t - k} \le T_{\lim},$$
  concluding in Eq. `(19)` that
  $$\left\| \sum_{k=0}^{t} \alpha (1 - \alpha)^{t - k} \mathcal{E}_k \right\|_\infty \le 3 \alpha \bar{r} T_{\lim}.$$
  Because the summation index $k$ runs over $\{0, 1, \dots, T_{\lim}\}$, there are $T_{\lim} + 1$
  terms rather than $T_{\lim}$ terms, so the valid upper bound for $t \le T_{\lim}$ is
  $3 \alpha \bar{r} (T_{\lim} + 1)$.
- **Formalized counterexample**: `Papers.arxiv_2409_03237.errata_eqn_errbnd_counterexample`
  (`Papers/arxiv-2409.03237/Convergence.lean`) constructs a 1-state, 1-action MDP (`Unit`, `Unit`)
  with $\bar{r} = 1$, $\varepsilon = 0$, $\delta = 1 / 2$, $\delta_1 = 1 / 4$,
  $T = T_{\lim}(\delta_1) \ge 1$, $\alpha = 1 / (2 (T_{\lim}(\delta_1) + 1)^2) \in (0, 1)$,
  clean expected reward $R(\cdot, \cdot) = -1$ (satisfying $|R(s, a)| \le \bar{r}$), and
  filtered rewards $\tilde{r}_k(\cdot, \cdot) = 2 = G_k$ for $0 \le k \le T_{\lim}(\delta_1)$
  (satisfying $|\tilde{r}_k(s, a)| \le G_k$). At $t = T_{\lim}(\delta_1)$, the sum has
  $T_{\lim}(\delta_1) + 1$ positive terms and satisfies
  $$3 \alpha \bar{r} T_{\lim}(\delta_1) < \left\| \sum_{k=0}^{T_{\lim}(\delta_1)} \alpha (1 - \alpha)^{T_{\lim}(\delta_1) - k} \mathcal{E}_k \right\|_\infty.$$
- **Formalization**: Replacing $T_{\lim}$ by $T_{\lim} + 1$ (and subsequently $T_{\mathrm{burn}} + 1$ in
  Item 2 below) preserves the overall convergence bound of Lemma 5 and Theorem 4 up to the
  explicit burn-in constant `advBurnConst ε`.

### 2. Effective Burn-In Threshold in Lemma 5

- **Source location**: `main.tex`, lines 514–568 (Lemma 5 and Eq. `(22)` in `arXiv:2409.03237v1`).
- **Note**:
  1. In Case II of Lemma 5, Theorem 3 is invoked for every
     $t \ge T_{\lim}(\delta_1) + 1$ with $T_{\lim}(\delta_1) = \lceil 2 \log(4 / \delta_1) \rceil$.
     However, `Algorithm 1` requires the trimming level
     $\zeta = 8\varepsilon + 24 \log(4 / \delta_1) / M$ on $M = 2\lfloor(t + 1) / 2\rfloor$ samples
     to satisfy $\zeta < 1 / 2$ (so that the lower and upper quantile indices do not cross). For
     arbitrary $\varepsilon \in [0, 1/16)$, this holds once
     $M > 24 \log(4 / \delta_1) / (1 / 2 - 8\varepsilon)$, whereas at $t = T_{\lim}(\delta_1) + 1$
     one has $24 \log(4 / \delta_1) / M \approx 12 > 1 / 2$.
  2. Step `(a)` of Eq. `(22)` (`main.tex`, line 561) also uses $T_{\lim} \le T$, which is not
     listed among the hypotheses of Lemma 5 for arbitrary $T \ge 1$.
- **Formalization**: Defining the effective burn-in threshold
  $$T_{\mathrm{burn}}(\varepsilon, \delta_1) \triangleq \max\!\left(T_{\lim}(\delta_1),\; \left\lceil \frac{24 \log(4 / \delta_1)}{1 / 2 - 8\varepsilon} \right\rceil + 2\right)$$
  (`Papers.arxiv_2409_03237.tBurn` in `Papers/arxiv-2409.03237/Convergence.lean`) guarantees both
  $t \ge T_{\lim}(\delta_1) + 1$ and $\zeta < 1 / 2$ for every
  $t \ge T_{\mathrm{burn}}(\varepsilon, \delta_1) + 1$, while satisfying
  $T_{\mathrm{burn}}(\varepsilon, \delta_1) + 1 \le 52 \log(4 / \delta_1) / (1 - 16\varepsilon)$.
  Splitting at $T_{\mathrm{burn}}(\varepsilon, \delta_1)$ instead of $T_{\lim}(\delta_1)$ handles
  all $T \ge 1$ and all $\varepsilon \in [0, 1/16)$ unconditionally (when $T \le
  T_{\mathrm{burn}}(\varepsilon, \delta_1)$, every $t \le T$ is in the burn-in regime and
  satisfies $t + 1 \le \sqrt{104 / (1 - 16\varepsilon)} \sqrt{T \log(4 / \delta_1)}$) and yields
  `Papers.arxiv_2409_03237.lemma_adversarialbnd` with the explicit constant
  $C_{\mathrm{burn}}(\varepsilon) = 4\sqrt{104 / (1 - 16\varepsilon)} + 2$ (`advBurnConst ε`)
  replacing the numerical factor $8$ in Lemma 5 and Theorem 4.

### 3. Non-Crossing Quantile Condition in Theorem 3 (`trimMeanSplit_high_prob`)

- **Source location**: `main.tex`, Theorem 3 (Eq. `(7)`) and `Algorithm 1`.
- **Note**: Theorem 3 in `main.tex` assumes $\delta \ge 4 e^{-M/2}$ (equivalently $M \ge 2 \log(4 / \delta)$), which is insufficient to prevent quantile crossing in `Algorithm 1` when $\zeta = 8\varepsilon + 24 \log(4 / \delta) / M \ge 1 / 2$.
- **Formalization**: Both `trimMeanSplit_high_prob` and `trimMeanHistory_high_prob` (`Papers/arxiv-2409.03237/TrimmedMean.lean`) replace $\delta \ge 4 e^{-M/2}$ with `trimZeta ε δ (2 * m) < 1 / 2` (respectively `trimZeta ε δ (2 * ((t + 1) / 2)) < 1 / 2`), ensuring non-crossing quantile indices and yielding Eq. `(7)` with explicit universal constant `trimMeanConst = 256`.

### 4. `Q₀ = 0` Specialization and Step-Size Domain in Theorem 4

- **Source location**: `main.tex`, Theorem 4 and Section 5 (before Lemma 2).
- **Note**: Section 5 of `main.tex` sets $Q_0 = 0$ without loss of generality prior to Lemma 2, and Theorem 4 uses the step size $\alpha = \frac{\log T}{(1 - \gamma) T}$.
- **Formalization**: Both `theorem_main_result_bounded` and `theorem_main_result_unbounded` (`Papers/arxiv-2409.03237/Convergence.lean`) specialize the initial iterate to $Q_0 = 0$ (matching Lemma 2 and Lemma 4) and explicitly assume $T \ge 3$ and $\log T / ((1 - \gamma) T) < 1$ so that $0 < \alpha < 1$.

## Source & Attribution

- **Title**: *Robust Q-Learning under Corrupted Rewards*
- **Author(s)**: Sreejeet Maity, Aritra Mitra
- **Copyright**: Copyright © 2024 Sreejeet Maity, Aritra Mitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03237 (`arXiv:2409.03237v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, counterexamples, lemmas, and theorems from Sections 2–6 of
`arXiv:2409.03237v1` are formalized inside `namespace Papers.arxiv_2409_03237` and proven
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms and zero external theorem postulates.

Minor statement discrepancies and formalization choices (including the Case-I off-by-one bound in
Eq. `(19)`, the effective burn-in threshold `T_burn(ε, δ₁)` in Lemma 5, the `trimZeta < 1 / 2`
condition in Theorem 3, and the `Q₀ = 0` specialization in Theorem 4) are documented with a
compiling counterexample and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2409.03237.lean`](Papers/arxiv_2409_03237/): Top-level umbrella module
  re-exporting all leaf modules in `Papers.arxiv_2409_03237`.
- [`Defs.lean`](Papers/arxiv_2409_03237/Defs.lean): Discounted finite MDP state-action Bellman optimality operator
  $\mathcal{T}^*$, Banach fixed point $Q^*$, vanilla synchronous Q-learning updates,
  strong-contamination and Huber reward attack models, the univariate sample-splitting
  trimmed-mean estimator (`Algorithm 1`), and the dynamically thresholded $\varepsilon$-robust
  synchronous Q-learning update (`Algorithm 2`).
- [`SyncQNoise.lean`](Papers/arxiv_2409_03237/SyncQNoise.lean): Sufficient independence/mixture criteria for
  `IsHuberSyncSampling`, adaptedness, $L^2$-integrability, and martingale-difference conditional
  second-moment bounds for vanilla synchronous Q-learning.
- [`SyncQSupermartingale.lean`](Papers/arxiv_2409_03237/SyncQSupermartingale.lean): Stopped noise-averaging process $Z_t$
  and Robbins–Siegmund almost-supermartingale drift bound.
- [`CounterexampleMDP.lean`](Papers/arxiv_2409_03237/CounterexampleMDP.lean): Explicit 5-state, 2-action MDP (`Figure 1`)
  and closed-form clean and Huber-perturbed optimal Q-functions (`Theorem 2`).
- [`Vulnerability.lean`](Papers/arxiv_2409_03237/Vulnerability.lean): Almost-sure convergence of vanilla synchronous
  Q-learning to the perturbed fixed point $\tilde{Q}^*_c$ under Huber reward attacks
  (`Theorem 1`) and arbitrary error / optimal-action flip on the 5-state MDP (`Theorem 2`).
- [`TrimmedMeanOrder.lean`](Papers/arxiv_2409_03237/TrimmedMeanOrder.lean): Universal concentration constant
  `trimMeanConst = 256` and deterministic order-statistic / interval-clamping bounds for
  `Algorithm 1`.
- [`TrimmedMeanEvents.lean`](Papers/arxiv_2409_03237/TrimmedMeanEvents.lean): Population quantile events and Bennett-type
  tail bounds for empirical order statistics and truncated sums in `Algorithm 1`.
- [`TrimmedMean.lean`](Papers/arxiv_2409_03237/TrimmedMean.lean): High-probability finite-sample concentration guarantees
  for the sample-splitting trimmed-mean estimator (`Theorem 3`) and its historical version
  `trimMeanHistory`.
- [`ErrorDecomp.lean`](Papers/arxiv_2409_03237/ErrorDecomp.lean): Algebraic and $\ell_\infty$ error decomposition
  (`Lemma 1`), deterministic uniform iterate boundedness (`Lemma 2`), and two-sided
  Azuma–Hoeffding inequality (`Lemma 3`).
- [`NoiseBound.lean`](Papers/arxiv_2409_03237/NoiseBound.lean): Simultaneous high-probability bound on the cumulative
  discounted transition sampling noise term $A_{1,t}$ (`Lemma 4`).
- [`Convergence.lean`](Papers/arxiv_2409_03237/Convergence.lean): High-probability bound on the cumulative discounted
  reward estimation error $A_{2,t}$ (`Lemma 5`), finite-time convergence under finite-variance
  unbounded rewards (`Section 6`) and bounded rewards (`Theorem 4`), and the Eq. `(19)`
  off-by-one counterexample (`errata_eqn_errbnd_counterexample`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2409_03237` |
|:--- |:--- |
| Section 2 (Background & Problem Formulation), Eq. `(3)`–`(4)` | `qBellmanOp`, `contractingWith_qBellmanOp`, `optQValue`, `qBellmanOp_optQValue`, `optQValue_unique` (`Defs.lean`) |
| Section 2, Eq. `(5)` & Strong Contamination | `empQBellmanOp`, `syncQStep`, `syncQIter`, `IsStrongContamination`, `IsStrongContaminationOnFin` (`Defs.lean`) |
| Section 3 (Motivation), Eq. `(6)` (Perturbed Bellman Operator) | `perturbedMeanReward`, `IsHuberSyncSampling` (`Defs.lean`); `isHuberSyncSampling_of_indep`, `isHuberSyncSampling_of_indep_mixture` (`SyncQNoise.lean`) |
| Section 3, Theorem 1 | `vanilla_syncQ_converges_perturbed`, `vanilla_syncQ_converges_perturbed_det` (`Vulnerability.lean`) |
| Section 3, Figure 1 & Theorem 2 | `exampleKernel`, `exampleCleanReward`, `exampleAttackSignal`, `exampleAttackReward`, `example_optQValue_clean`, `example_optQValue_perturbed`, `example_norm_optQValue_sub`, `example_optimal_action_flip`, `theorem_example` (`CounterexampleMDP.lean`, `Vulnerability.lean`) |
| Section 4 (Algorithm), Algorithm 1 | `trimZeta`, `clampInterval`, `sortSample`, `trimQuantiles`, `trimMeanSplit`, `trimMeanHistory` (`Defs.lean`) |
| Section 4, Theorem 3, Eq. `(7)` | `trimMeanConst`, `trimMeanSplit_high_prob`, `trimMeanHistory_high_prob` (`TrimmedMeanOrder.lean`, `TrimmedMean.lean`) |
| Section 4, Algorithm 2, Eq. `(8)`–`(10)` | `deltaOne`, `tLim`, `rewardThreshold`, `thresholdReward`, `robustRewardEst`, `robustQStep`, `robustQIter` (`Defs.lean`) |
| Section 4, Theorem 4 | `theorem_main_result_bounded` (`Convergence.lean`) |
| Section 5 (Proof of Theorem 4), Lemma 1, Eq. `(12)`–`(16)` | `rewardErrVec`, `noiseErrVec`, `noiseTermA1`, `advTermA2`, `robustQStep_sub_optQValue`, `unrolled_error_eq`, `lemma_errordec` (`ErrorDecomp.lean`) |
| Section 5, Lemma 2 | `rewardThreshold_le`, `abs_robustRewardEst_le`, `lemma_uniformbnd` (`ErrorDecomp.lean`) |
| Section 5, Lemma 3 | `lemma_AHinequality` (`ErrorDecomp.lean`) |
| Section 5, Lemma 4 | `lemma_noise_Icc_zero`, `lemma_noise` (`NoiseBound.lean`) |
| Section 5, Lemma 5, Eq. `(19)`–`(22)` | `tBurn`, `advBurnConst`, `lemma_adversarialbnd`, `errata_eqn_errbnd_counterexample` (`Convergence.lean`) |
| Section 5, Proof of Theorem 4 | `ind_bound_of_noise_adv`, `rate_bound_of_stepSize` (`Convergence.lean`) |
| Section 6 (Unbounded Rewards) | `theorem_main_result_unbounded` (`Convergence.lean`) |
