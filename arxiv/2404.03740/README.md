# Randomized Greedy Methods for Weak Submodular Sensor Selection with Robustness Considerations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2404.03740v2` (*Automatica*, Volume 171, 2025) by Ege C. Kaya,
Michael Hibbard, Takashi Tanaka, Ufuk Topcu, and Abolfazl Hashemi.

## Formalization Notes

The notes below record mathematical discrepancies in the compiled LaTeX source of
`arXiv:2404.03740v2` (`main.tex`), together with the corresponding
Lean 4 counterexamples (constructed on genuine domain carriers under the paper's standing
assumptions) and amended theorems inside `namespace Papers.arxiv_2404_03740`.

### 1. Lemma 1 (`main.tex:354–359`) — Symmetric vs. Interval-Width Azuma–Hoeffding Factor

- **Compiled statement**: For a martingale $\{Y_i\}$ with $Y_1 = \mu$ satisfying two-sided bounded
  differences $|Y_i - Y_{i-1}| \le \beta_i$, Lemma 1 displays
  $\Pr(Y_n - \mu \le -\lambda) \le \exp\bigl(-2\lambda^2 / \sum_{i=1}^n \beta_i^2\bigr)$.
- **Note**: Two-sided bounded differences $|Y_i - Y_{i-1}| \le \beta_i$ permit increments in
  $[-\beta_i, \beta_i]$ of total width $2\beta_i$, for which the sharp Hoeffding moment bound gives
  $\exp\bigl(-\lambda^2 / (2 \sum_{i=1}^n \beta_i^2)\bigr)$. The factor $2$ in the numerator holds
  when each increment lies in a predictable interval $[A_i, A_i + \beta_i]$ of width $\beta_i$.
- **Counterexample**: `azumaCounterexample_violates_factor_two` and
  `exists_counterexample_azuma_factor_two` (`MartingaleConcentration.lean`) construct a
  `(0, 1]`-valued process martingale on `(Bool, azumaCounterexampleMeasure)` with $Y_0 = 3/4$,
  $Y_1 \in \{1/2, 1\}$, $\beta_i = 1/4$, and $\lambda = 1/4$, where
  $\Pr(Y_1 - 3/4 \le -1/4) = 1/2 > e^{-1} > e^{-2}$.
- **Formalized repairs**: `IsProcessMartingale.measureReal_sub_le_neg_le_exp` proves the sharp bound
  $\exp(-\lambda^2 / (2\sum \beta_i^2))$ under $|Y_{i+1} - Y_i| \le \beta_i$, and
  `IsProcessMartingale.measureReal_sub_le_neg_le_exp_of_mem_Icc` proves the factor-$2$ bound
  $\exp(-2\lambda^2 / \sum \beta_i^2)$ under $Y_{i+1} - Y_i \in [A_i, A_i + \beta_i]$.

### 2. Theorem 1 (`main.tex:365–372`) under Assumption 1 (`main.tex:345–347`) — Step-Efficiency Martingale vs. Conditional Drift

- **Compiled statement**: Assumption 1 postulates that $\{\eta^{(i)}\}_{i=1}^\infty$ is a martingale
  with respect to $\{\mathcal{S}^{(0:i)}\}$ with $\mathbb{E}[\eta^{(i)}] \ge \mu$, and Theorem 1
  concludes that `MRG` achieves approximation factor
  $\bigl(1 - \exp(-\frac{1}{w_f}(\mu - \frac{c_{\max}}{B}\sqrt{\frac{U}{2}\log\frac{1}{\delta}}))\bigr) / (2 w_f^2)$
  with probability at least $1 - \delta$.
- **Note**: When $\eta$ is a martingale, an early downward move permanently lowers the
  conditional expectation of all subsequent $\eta^{(i)}$ with zero further increment variance, so
  the stopped sum $\sum_{i=1}^{i_v} c_{j_s^i} \eta^{(i)}$ need not concentrate around $\mu B$.
- **Counterexample**: `exists_counterexample_mrg_martingale_bound` (`ModifiedGreedy.lean`)
  constructs a $32$-sensor unit-cost modular polymatroid instance with $B = 16$, $U = 16$,
  $\mu = 1/2$, and $\delta = 1/4$, together with a `(0, 1]`-valued `IsStepEffMartingale` satisfying
  all hypotheses of Assumption 1, Lemma 1, and Eq. (6), for which `MRG`
  attains the claimed bound with probability $1/2 < 1 - \delta = 3/4$.
- **Formalized repairs**: `measureReal_mrgRun_approx_ge` and
  `measureReal_mrgRun_approx_ge_of_const_cost` (`ModifiedGreedy.lean`) prove the exact high-probability
  bound of Eq. (8) under conditional cost-weighted step-efficiency drift
  $0 \le \mathbb{E}[C_t(\eta_t - \mu) \mid \mathcal{F}_t]$ on active steps $\{t < \tau^\ast\}$.

### 3. Algorithm 2 (`main.tex:515–532`), Eq. (10) (`main.tex:551–554`), and Theorem 2 (`main.tex:562–574`)

- **Untruncated ratio scoring when $0 < A < f(\mathcal{N})$**:
  - *Discrepancy*: Scoring untruncated $f_j(\mathcal{S}^{(i)}) / c_j$ when $A < f(\mathcal{N})$
    rewards excess utility above $A$, allowing an expensive element to outscore a cheap feasible
    element.
  - *Counterexample*: `exists_counterexample_drg_untruncated` (`DualGreedyCounterexamples.lean`) on
    `Fin 2` with $f(\{0\}) = 100$, $c_0 = 50$, $f(\{1\}) = 1$, $c_1 = 1$, and $A = 1$.
  - *Repair*: Evaluating `DRG` on `truncSetFn f A` (or when $\forall \mathcal{S}, f(\mathcal{S}) \le A$,
    which holds automatically for $A = f(\mathcal{N})$ and for `avgTruncSetFn f k`) restores the
    linear-in-$w_f$ Wolsey dual bound (`setCost_drgDetRun_truncSetFn_div_le`,
    `measureReal_drgRun_truncSetFn_const_cost_wsc_ge`, `measureReal_drgRun_truncSetFn_cost_wsc_ge`).
- **Final-iteration-only definition of $m$ (`main.tex:554`)**:
  - *Discrepancy*: Defining $m := \min_{j \in \mathcal{N} \setminus \mathcal{S}^{(L-1)}} f_j(\mathcal{S}^{(L-1)})$
    at step $L - 1$ alone can miss strictly smaller positive marginal returns from earlier steps
    even when $A = f(\mathcal{N})$.
  - *Counterexample*: `exists_counterexample_drg_last_step_min_gain`
    (`DualGreedyCounterexamples.lean`) on a `Fin 3` coverage polymatroid with $A = f(\mathcal{N})$.
  - *Repair*: `drgMinPosGain` (`WolseyDuality.lean`) takes the minimum over all positive marginal
    returns across active iterations $t < L$.
- **Subset-trajectory martingale assumption and random stopped variance $c^2(\mathcal{S}_{\mathrm{drg}})$**:
  - *Discrepancy*: As in Theorem 1, a step-efficiency martingale can drop at step $1$ and stay
    constant below $\mu$, while the stopped squared-cost sum $c^2(\mathcal{S}_{\mathrm{drg}})$
    depends on the random trajectory.
  - *Counterexample*: `exists_counterexample_drg_martingale_assumption`
    (`DualGreedyCounterexamples.lean`) on a `Fin 32` coverage polymatroid instance.
  - *Repair*: `DualGreedy.lean` establishes the high-probability cost guarantee under conditional
    step-efficiency drift for predictable/uniform costs with variance cap `setCostSq c Finset.univ`
    (cf. `main.tex:894`), for deterministic step-cost profiles with verbatim `setCostSq c S_drg`
    (`measureReal_drgRun_det_step_cost_ge`), and for general adaptive nonuniform positive costs
    (`measureReal_drgRun_cost_ge`, `measureReal_drgRun_truncSetFn_cost_wsc_ge`).

### 4. Lemma 2 (`main.tex:774–780`) — Real-Valued vs. Integer-Valued Submodular Cardinality Bound

- **Compiled statement**: For a submodular function $f : 2^{\mathcal{N}} \to \mathbb{R}$
  (`main.tex:178`) and feasible threshold $k$, unit-cost Greedy satisfies
  $|\hat{\mathcal{S}}| / |\mathcal{S}^\ast| \le 1 + \log \max_{j \in \mathcal{N}} f(\{j\})$.
- **Note**: The unscaled logarithm holds for integer-valued polymatroid functions and integer
  thresholds (where positive truncated marginal gains are at least $1$), whereas general real-valued
  polymatroid functions can have $\max_j f(\{j\}) < 1$ so $1 + \log \max_j f(\{j\}) < 1$.
- **Counterexample**: `exists_counterexample_lemma_gpc_real` (`DualGreedyCounterexamples.lean`) on a
  $[0, 1]$-valued `Fin 3` coverage polymatroid with $k = 1$ and $\max_j f(\{j\}) = 2/3$, where
  $|\hat{\mathcal{S}}| / |\mathcal{S}^\ast| = 3/2 > 1 + \log(2/3)$.
- **Formalized repairs**: `card_drgDetRun_const_one_div_le_of_min_pos` (`DeterministicSetCover.lean`)
  proves the bound $1 + \log(\max_j f(\{j\}) / m_0)$ for general real-valued polymatroids, and
  `card_drgDetRun_const_one_div_le_of_int` proves the exact unscaled bound
  $1 + \log \max_j f(\{j\})$ for integer-valued polymatroids at integer thresholds $k \in \mathbb{N}$.

### 5. Section 5 Saturation Algorithms and Guarantees (Algorithm 3, Theorem 3, Algorithm 4, Theorem 4, `main.tex:732–888`)

- **Line-search update $k \leftarrow (k_M - k_m) / 2$ (`main.tex:742`, `main.tex:855`)**:
  - *Discrepancy*: Setting $k \leftarrow (k_M - k_m) / 2$ rather than the midpoint
    $(k_M + k_m) / 2$ can move $k$ below $k_m$ after feasible probes and prevent termination of
    $k_M - k_m \ge 1/n$.
  - *Counterexample*: `exists_counterexample_ssa_sub_bisection_nonterminating`
    (`SaturationCounterexamples.lean`) on `Fin 2` with $n = 2$ integer-valued polymatroids, proving
    $k_M(t) - k_m(t) \ge 1 > 1/2$ for every $t \in \mathbb{N}$.
  - *Repair*: `ssaRun` (`SubmodularSaturation.lean`) and `randomWssaRun` (`RobustSaturation.lean`)
    use the midpoint $(k_M + k_m) / 2$ over `bisectRounds` steps.
- **Strict inequality above the constrained minimax optimum (`main.tex:767`, `main.tex:879`)**:
  - *Discrepancy*: Theorems 3 and 4 write $\min_i f^i(\hat{\mathcal{S}}) > \mathrm{OPT}$ without
    subtracting the $1/n$ line-search stopping tolerance (and Theorem 3 writes $c(\hat{\mathcal{S}}) \le \alpha B$
    for cardinality-constrained `SSA`). Whenever a feasible subset already attains
    $\min_i f^i(\mathcal{N})$, no subset can strictly exceed $\mathrm{OPT}$.
  - *Counterexample*: `exists_counterexample_ssa_strict_inequality`
    (`SaturationCounterexamples.lean`) on the rank-$1$ uniform polymatroid over `Fin 2`.
  - *Repair*: Midpoint bisection guarantees $\min_i f^i(\hat{\mathcal{S}}) > \mathrm{OPT} - 1/n$
    with cardinality $\le \alpha K$ (`card_ssaRun_le_and_worstCaseObj_gt`) or cost $\le \alpha B$
    with probability $\ge (1 - \delta)^P$ (`measureReal_randomWssaRun_const_cost_wsc_ge`,
    `measureReal_randomWssaRun_cost_wsc_ge`), while integer-threshold bisection (`ssaIntRun`)
    attains $\min_i f^i(\hat{\mathcal{S}}) \ge \mathrm{OPT}$ for integer-valued polymatroids
    (`card_ssaIntRun_le_and_worstCaseObj_ge_of_pos_sum`).
- **Multi-objective relaxation parameter $\alpha$ (`main.tex:884–887`)**:
  - *Discrepancy*: In Theorem 4, $\alpha$ is an input to `Random-WSSA` (`main.tex:848`) yet
    references threshold-dependent $w_{\bar{f}_{(k)}}$, random $c^2(\hat{\mathcal{S}})$,
    $c(\mathcal{S}^\ast)$, and unscaled $m = \min_{j, i} f^i_j(\mathcal{N} \setminus \{j\})$, which
    omits the $1/n$ factor when $n - 1$ objectives saturate early.
  - *Counterexample*: `exists_counterexample_wssa_unscaled_min_gain`
    (`SaturationCounterexamples.lean`) on `Fin 3` with $n = 10$ integer-valued additive polymatroids.
  - *Repair*: `measureReal_randomWssaRun_const_cost_wsc_ge` and
    `measureReal_randomWssaRun_cost_wsc_ge` (`RobustSaturation.lean`) express $\alpha$ using the
    a priori family bound `maxObjWsc`, `bisectMinPosGain` over reachable truncated averages,
    $1 / (\mu B)$, and deterministic variance bounds (`setCostSq c Finset.univ` or
    `maxCost c * √(|E| / 2 * log(1 / δ))`).
- *Minor typographical note*: Lemma 4 (`main.tex:813`) writes $k \le 0$
  when defining $f_{(k)}(\mathcal{S}) := \min\{f(\mathcal{S}), k\}$; `IsWeakSubmodular.truncSetFn`
  (`SetFunctionClosure.lean`) proves weak-submodularity preservation for every $k \in \mathbb{R}$.

## Source & Attribution

- **Title**: *Randomized Greedy Methods for Weak Submodular Sensor Selection with Robustness Considerations*
- **Author(s)**: Ege C. Kaya, Michael Hibbard, Takashi Tanaka, Ufuk Topcu, Abolfazl Hashemi
- **Copyright**: Copyright © 2024 Ege C. Kaya, Michael Hibbard, Takashi Tanaka, Ufuk Topcu, Abolfazl Hashemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03740 (`arXiv:2404.03740v2`); DOI: https://doi.org/10.1016/j.automatica.2024.111984; *Automatica*, Volume 171, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, algorithms, structural lemmas, propositions, theorems, sharpness
counterexamples, and intended-domain witnesses from Sections 3–5 of `arXiv:2404.03740v2` are
formalized inside `namespace Papers.arxiv_2404_03740` and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved
conjecture hypotheses.

Several statements in the compiled `arXiv:2404.03740v2` LaTeX source require formalization
refinements (documented with finite-carrier counterexamples and sharp amended theorems in
`## Formalization Notes`):
1. One-sided Azuma–Hoeffding concentration (Lemma 1): distinguishing symmetric
   bounded-difference increments from predictable interval-width increments.
2. High-probability concentration for `MRG` (Theorem 1) and `DRG` (Theorem 2):
   using conditional step-efficiency drift on active iterations (with predictable/uniform or
   adaptive cost-variance bounds) in place of a subset-trajectory martingale assumption on raw step
   efficiencies.
3. Dual Randomized Greedy (Algorithm 2, Eq. (10), Theorem 2) and
   unit-cost Greedy (Lemma 2): evaluating ratios on the threshold-truncated objective
   `truncSetFn f A` when $0 < A < f(\mathcal{N})$ with nonuniform costs, minimizing positive
   marginal returns across all active steps rather than only step $L - 1$, and accounting for
   minimum positive marginal-return scaling on real-valued vs. integer-valued submodular functions.
4. Multi-objective saturation (Algorithm 3, Theorem 3, Algorithm 4, Theorem 4):
   using the interval midpoint $(k_M + k_m) / 2$ in place of
   $(k_M - k_m) / 2$, accounting for the $-1 / n$ bisection stopping tolerance on real-valued
   objectives (alongside exact integer-threshold bisection for integer-valued polymatroids), and
   defining an a priori relaxation factor $\alpha$ from reachable truncated-average marginal gains.

Section 6 (`main.tex:914–1221`) consists of numerical low-Earth-orbit satellite constellation
simulations and empirical runtime/MSE tables; the underlying submodularity of weighted finite
cell-coverage objectives (Section 6.2) is formalized in `isPolymatroidFn_weightedCoverage`.

## Module Overview

All declarations are exported through [`Papers/arxiv_2404_03740.lean`](Papers/arxiv_2404_03740/)
under `namespace Papers.arxiv_2404_03740`:

- [`Defs.lean`](Papers/arxiv_2404_03740/Defs.lean): proper-subset diminishing-returns characterization of
  `TauCeti.IsSubmodular` (`isSubmodular_iff_ssubset_univ_marginalReturn_ge`), extended and real
  weak-submodularity constants (`ewsc`, `IsWeakSubmodular`, `weakSubmodularityConst`), equivalence
  with submodularity (`isSubmodular_iff_isWeakSubmodular_and_wsc_le_one`), and Proposition 1
  marginal-sum bounds (`IsWeakSubmodular.sub_le_weakSubmodularityConst_mul_sum_sdiff`,
  `sub_le_wsc_mul_sum_sdiff_of_ssubset`).
- [`SelectionCosts.lean`](Papers/arxiv_2404_03740/SelectionCosts.lean): additive selection costs `setCost`, squared costs
  `setCostSq`, sorted costs `sortedCosts`, maximum sensor cost `maxCost`, prefix-sum majorization
  `sum_take_sortedCosts_le_setCost`, and budget cardinality bound `budgetCardBound` ($U$).
- [`SetFunctionClosure.lean`](Papers/arxiv_2404_03740/SetFunctionClosure.lean): conic combination closure Lemma 3
  (`isWeakSubmodular_sum_mul`, `weakSubmodularityConst_sum_mul_le`), threshold truncation Lemma 4
  (`truncSetFn`, `IsWeakSubmodular.truncSetFn`), multi-objective truncated averages
  (`avgTruncSetFn`, `k_le_avgTruncSetFn_iff`, `isWeakSubmodular_avgTruncSetFn`), and benchmark
  set functions (`synergySetFn`, `pairSynergyFinTwo`).
- [`MartingaleConcentration.lean`](Papers/arxiv_2404_03740/MartingaleConcentration.lean): observable-generated filtrations
  (`processFiltration`), process martingales (`IsProcessMartingale`), step-efficiency martingales
  (`IsStepEffMartingale`), fair-Bernoulli counterexample to factor-`2` Azuma under symmetric
  bounded differences (`exists_counterexample_azuma_factor_two`), and both symmetric and
  predictable-interval one-sided Azuma–Hoeffding inequalities.
- [`StoppedEfficiency.lean`](Papers/arxiv_2404_03740/StoppedEfficiency.lean) and
  [`PredictableEfficiency.lean`](Papers/arxiv_2404_03740/PredictableEfficiency.lean): stopped exponential supermartingale
  moment generating function bounds and high-probability lower-tail concentration for simultaneously
  adapted cost-efficiency pairs and predictable step costs, adapted candidate pools
  (`IsAdaptedPoolSeq`), and finite probability-space witnesses.
- [`BudgetGreedy.lean`](Papers/arxiv_2404_03740/BudgetGreedy.lean) and [`ModifiedGreedy.lean`](Papers/arxiv_2404_03740/ModifiedGreedy.lean):
  Modified Randomized Greedy (`mrgRun`, `mrgDetRun`), step efficiency `mrgStepEff`, stopped prefix
  contraction, deterministic Khuller–Moss–Naor specialization (`approx_le_mrgDetRun_div`,
  `submodular_approx_le_mrgDetRun_div`), counterexample under Assumption 1
  (`exists_counterexample_mrg_martingale_bound`), high-probability Theorem 1
  (`measureReal_mrgRun_approx_ge`, `measureReal_mrgRun_approx_ge_of_const_cost`), and non-degenerate
  witness (`exists_nontrivial_mrgRun_high_prob_witness`).
- [`DualTrajectory.lean`](Papers/arxiv_2404_03740/DualTrajectory.lean), [`WolseyDuality.lean`](Papers/arxiv_2404_03740/WolseyDuality.lean),
  [`DeterministicSetCover.lean`](Papers/arxiv_2404_03740/DeterministicSetCover.lean),
  [`DualGreedyCounterexamples.lean`](Papers/arxiv_2404_03740/DualGreedyCounterexamples.lean),
  [`DualGreedy.lean`](Papers/arxiv_2404_03740/DualGreedy.lean), and
  [`CoverageInstantiation.lean`](Papers/arxiv_2404_03740/CoverageInstantiation.lean): Dual Randomized Greedy (`drgRun`,
  `drgDetRun`), record-index weak-submodular Wolsey duality (`sum_cost_mul_eff_le_of_trajectory`),
  deterministic weak-submodular and submodular set-cover bounds, real-valued and integer-valued
  Lemma 2 (`card_drgDetRun_const_one_div_le_of_min_pos`, `card_drgDetRun_const_one_div_le_of_int`),
  finite-carrier sharpness counterexamples, high-probability Theorem 2
  (`measureReal_drgRun_truncSetFn_const_cost_wsc_ge`, `measureReal_drgRun_truncSetFn_cost_wsc_ge`,
  `measureReal_drgRun_det_step_cost_ge`), and `Fin 4` coverage instantiation.
- [`BisectionSearch.lean`](Papers/arxiv_2404_03740/BisectionSearch.lean),
  [`SaturationCounterexamples.lean`](Papers/arxiv_2404_03740/SaturationCounterexamples.lean),
  [`SubmodularSaturation.lean`](Papers/arxiv_2404_03740/SubmodularSaturation.lean),
  [`RobustSaturation.lean`](Papers/arxiv_2404_03740/RobustSaturation.lean), and
  [`SynergyInstantiation.lean`](Papers/arxiv_2404_03740/SynergyInstantiation.lean): worst-case multi-objective formulation
  (`worstCaseObj`, `robustBudgetOpt`, `robustCardOpt`), dyadic midpoint bisection (`bisectRounds`,
  `bisectQuerySet`, `bisectMinPosGain`), Section 5 counterexamples, `SSA` (`ssaRun`, `ssaIntRun`)
  and Theorem 3 (`card_ssaRun_le_and_worstCaseObj_gt`,
  `card_ssaIntRun_le_and_worstCaseObj_ge_of_pos_sum`), `Random-WSSA` (`randomWssaRun`) and Theorem 4
  (`measureReal_randomWssaRun_const_cost_wsc_ge`, `measureReal_randomWssaRun_cost_wsc_ge`), and a
  joint `Fin 4` strictly weak-submodular randomized instantiation.
