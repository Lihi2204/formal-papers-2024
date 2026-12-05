# SwiftCache: Model-Based Learning for Dynamic Content Caching in CDNs

Lean 4 formalization of `arXiv:2402.17111v1` (*SwiftCache: Model-Based Learning for Dynamic Content
Caching in CDNs* by Bahman Abolhassani, Atilla Eryilmaz, and Tom Hou).

## Formalization Notes

The notes below record two formula discrepancies identified while formalizing **Bahman Abolhassani,
Atilla Eryilmaz, and Tom Hou**, *"SwiftCache: Model-Based Learning for Dynamic Content Caching in
CDNs"* (`arXiv:2402.17111v1`, submitted 2024-02-26, `paper.tex`). Each item cites the exact
compiled-source location in `arXiv:2402.17111v1`, explains the mathematical discrepancy, points to a
machine-checked counterexample satisfying all standing assumptions of the paper, and describes the
amended statement proved in Lean.

---

### 1. Square-Root Radicand Sign under Tight Cache Capacity and Explicit Primal Feasibility

- **Source location (`arXiv:2402.17111v1`)**:
  - Section III, Theorem 1, Eqs. (2)–(3) (`paper.tex`, lines 352–358);
  - Section IV, SwiftCache Algorithm line 13 and Eq. (5) (`paper.tex`, lines 426 and 442);
  - Appendix, Proof of Theorem 1, Eqs. (21)–(22) (`paper.tex`, lines 809–818).
- **Note**:
  1. Equation (2) (and Eq. (21) in the Appendix) writes the optimal eviction timer for item $n$ as
     \[
       \tau_n^*(\beta, \mathbf{p}, \boldsymbol{\lambda})
       = \frac{1}{\beta p_n}
         \left[\sqrt{1 + 2\,b_n\,\frac{\beta p_n c_f - \tilde{\alpha}^*}{c_a \lambda_n}} - 1\right]^+.
     \]
     Placing the positive-part operator $[\cdot]^+$ outside $\sqrt{\cdot} - 1$ handles the range
     $-\frac{c_a \lambda_n}{2 b_n} \le \beta p_n c_f - \tilde{\alpha}^* \le 0$ (where the radicand
     lies in $[0, 1]$), but when the cache capacity $\tilde{B} > 0$ is tight on a heterogeneous
     catalog, the optimal shadow price $\tilde{\alpha}^*$ can exceed
     $\beta p_n c_f + \frac{c_a \lambda_n}{2 b_n}$ for low-popularity items, making the real
     radicand $1 + 2\,b_n\,\frac{\beta p_n c_f - \tilde{\alpha}^*}{c_a \lambda_n}$ strictly negative
     over $\mathbb{R}$.
  2. Equations (3) and (22) display only the complementary-slackness equation
     $\tilde{\alpha}^*\bigl(\sum_{n=1}^N \frac{\beta p_n \tau_n^*}{\beta p_n \tau_n^* + 1}\,b_n -
     \tilde{B}\bigr) = 0$ without repeating the primal occupancy inequality
     $\sum_{n=1}^N \frac{\beta p_n \tau_n^*}{\beta p_n \tau_n^* + 1}\,b_n \le \tilde{B}$ stated in
     the surrounding prose (`paper.tex`, lines 350 and 366); taken in isolation, $\tilde{\alpha}^* = 0$
     trivially satisfies Eq. (3) even when the unconstrained occupancy exceeds $\tilde{B}$.
- **Lean counterexample**:
  `Papers.arxiv_2402_17111.errata_negative_radicand_under_tight_cache` in
  `Papers/arxiv_2402_17111/OptimalPolicy.lean` verifies on the two-item system $N = 2$,
  $b = (1, 1)$, $p = (99/100, 1/100)$ ($p_1 + p_2 = 1$), $\beta = 10$, $\lambda = (1, 1)$,
  $c_f = 1$, $c_a = 1$, and $\tilde{B} = 1/10 > 0$ (satisfying all standing positivity and
  probability-simplex assumptions) that:
  - $\tilde{\alpha}^* = 0$ satisfies Eq. (3) while violating primal cache-occupancy feasibility; and
  - for every $\tilde{\alpha} \ge 0$ whose timers satisfy the primal occupancy bound
    $\sum_{n=1}^2 \frac{\beta p_n \tau_n}{\beta p_n \tau_n + 1}\,b_n \le \frac{1}{10}$ (in
    particular at `optimalDualMultiplier`), item $2$'s unclamped radicand satisfies
    $1 + 2\,b_2\,\frac{\beta p_2 c_f - \tilde{\alpha}}{c_a \lambda_2} < 0$.
- **Formalized statement**:
  `Papers.arxiv_2402_17111.optimalEvictionTimerItem` and `Papers.arxiv_2402_17111.optimalEvictionTimer`
  (as well as `Papers.arxiv_2402_17111.swiftCacheTimer` in `SwiftCache.lean`) clamp the net marginal
  fetching gain $\max(\beta p_n c_f - \tilde{\alpha}^*, 0)$ inside the radicand:
  \[
    \tau_n^*(\beta, \mathbf{p}, \boldsymbol{\lambda})
    = \frac{1}{\beta p_n}
      \left(\sqrt{1 + 2\,b_n\,\frac{\max(\beta p_n c_f - \tilde{\alpha}^*, 0)}{c_a \lambda_n}} - 1\right).
  \]
  `Papers.arxiv_2402_17111.optimalEvictionTimer_eq_max_sqrt_of_radicand_nonneg` proves exact agreement
  with the paper's outer-$[\cdot]^+$ display whenever the unclamped radicand is nonnegative, and
  `Papers.arxiv_2402_17111.evictionAvgOccupancy_optimal_le`,
  `Papers.arxiv_2402_17111.optimalDualMultiplier_compl_slackness`, and
  `Papers.arxiv_2402_17111.evictionAvgCost_optimal_le` establish joint primal feasibility, complementary
  slackness, and strict global optimality over the non-convex feasible set for all $\tilde{B} \ge 0$.

---

### 2. Omitted Item-Size Factor $b_n$ in Intermediate Appendix Occupancy Displays

- **Source location (`arXiv:2402.17111v1`)**:
  - Appendix, Proof of Theorem 1, Eq. (19) (`paper.tex`, line 774) and the
    definition of $\mathcal{F}_B$ (`paper.tex`, line 780), compared against Theorem 1, Eq. (3)
    (`paper.tex`, line 357) and Appendix, Eq. (22) (`paper.tex`, line 817).
- **Note**:
  Theorem 1, Eq. (3) and the conclusion of the Appendix proof in Eq. (22) weight each item's
  steady-state cache residency probability by its item size $b_n$,
  $\sum_{n=1}^N \frac{\beta p_n \tau_n}{\beta p_n \tau_n + 1}\,b_n \le \tilde{B}$, which is also
  required for $b_n$ to multiply both $\beta p_n c_f$ and $-\tilde{\alpha}^*$ in the KKT timer
  formula Eq. (2) / Eq. (21). However, the intermediate Appendix displays in Eq. (19) and
  $\mathcal{F}_B$ omit the factor $b_n$ and write
  $\sum_{n=1}^N \frac{\beta p_n \tau_n}{1 + \beta p_n \tau_n} \le \tilde{B}$. When item sizes $b_n$
  are non-uniform, minimizing $C(\boldsymbol{\tau})$ subject to the unweighted sum does not yield
  Eq. (2).
- **Lean counterexample**:
  `Papers.arxiv_2402_17111.errata_unweighted_occupancy_optimizer_ne` in
  `Papers/arxiv_2402_17111/OptimalPolicy.lean` shows on the two-item system $N = 2$ with unequal
  item sizes $b = (1, 4)$, uniform popularity $p = (1/2, 1/2)$ ($p_1 + p_2 = 1$), $\beta = 2$,
  $\lambda = (1, 1)$, $c_f = 2$, $c_a = 1$, and $\tilde{B} = 1/2 > 0$ that for every multiplier
  $\tilde{\alpha} \ge 0$, the timer vector `optimalEvictionTimer β cf ca α b p lam` fails to
  minimize `evictionAvgCost` over the unweighted feasible set
  $\{\boldsymbol{\tau} \ge 0 : \sum_{n=1}^2 \frac{\beta p_n \tau_n}{1 + \beta p_n \tau_n} \le \tilde{B}\}$.
- **Formalized statement**:
  `Papers.arxiv_2402_17111.evictionAvgOccupancy` retains the item-size weight $b_n$ from Theorem 1, Eq. (3)
  and Appendix Eq. (22) (`evictionAvgOccupancy_const_one` recovers the unweighted sum
  `unweightedEvictionOccupancy` when $b_n = 1$ for all $n$), under which `optimalEvictionTimer` at
  `optimalDualMultiplier` is proved to be the unique global minimizer of `evictionAvgCost`
  (`Papers.arxiv_2402_17111.evictionAvgCost_optimal_le`,
  `Papers.arxiv_2402_17111.evictionAvgCost_eq_optimal_iff`).

---

### 3. Minor Notational Conventions (Aging Cost Alias, Appendix Bellman Displays, and Q-Learning Sign Convention)

- **Source location (`arXiv:2402.17111v1`)**:
  - Section III, Proposition 1, Eq. (4) (`c_0` for `c_a`); Section V, Q-learning displays;
  - Appendix, Proposition 2 proof (`c_f` for `b_n c_f`) and Lemma 1 proof (stray `\beta p_n` factor).
- **Note**:
  1. Proposition 1 Eq. (4) and SwiftCache Eq. (5) write `c_0` for the aging cost `c_a` used
     throughout the rest of the paper; the formalization aliases `c_0` consistently as `ca`.
  2. In the Appendix, the proof of Proposition 2 abbreviates `b_n c_f` as `c_f` twice, and the
     proof of Lemma 1 writes an extra factor `\beta p_n` in the transition display; the
     formalization states `BellmanThreshold` for an arbitrary nonnegative probability measure `μ`.
  3. In Section V, the tabular Q-learning update display uses `\max_u Q(S_{t+1}, u)` (reward
     maximization), whereas the greedy action display writes `\mathrm{argmin}_{u \in \{0, 1\}}
     Q(S_t, u)` (cost minimization), and the text references an undefined label for the
     model-free percentage cost increase. Both displays are formalized directly
     (`Papers.arxiv_2402_17111.qLearningUpdate` and `Papers.arxiv_2402_17111.qGreedyAction`),
     together with the exact negation duality `Papers.arxiv_2402_17111.qLearningUpdate_neg_eq_min`.

## Source & Attribution

- **Title**: *SwiftCache: Model-Based Learning for Dynamic Content Caching in CDNs*
- **Authors**: Bahman Abolhassani, Atilla Eryilmaz, Tom Hou
- **Source**: https://arxiv.org/abs/2402.17111 (`arXiv:2402.17111v1`, submitted 2024-02-26)
- **Copyright**: Copyright © 2024 Bahman Abolhassani, Atilla Eryilmaz, Tom Hou (retained under the
  source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is" and without warranties of any
  kind, as set forth in Section 5 of CC BY 4.0.
- **Modifications**: These Lean 4 modules (`Papers/arxiv-2402.17111.lean` and
  `Papers/arxiv-2402.17111/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint `arXiv:2402.17111v1`.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the
  original authors.

## Mathematical Scope

Every mathematical definition, lemma, proposition, theorem, algorithmic update rule, and probability
distribution property in the compiled manuscript (`paper.tex`, Sections II–V and Appendix) is
formalized in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s, zero external megatheorem axioms, and zero unproven conjecture hypotheses:

- **Continuous-time stochastic renewal & Age-of-Version model (Section II & Section III)**:
  Database refreshes and user requests are modeled on genuine probability spaces `(Ω, P)` via
  `TauCeti`'s exponential renewal processes and `Mathlib`'s `ProbabilityTheory.expMeasure` and
  `ProbabilityTheory.gammaMeasure`, together with the general almost-sure and expected
  Renewal-Reward Theorem (`PaperLib.Probability.Renewal.Reward`) deriving the steady-state cost
  functional $C(\boldsymbol{\tau})$ and size-weighted cache occupancy $B(\boldsymbol{\tau})$ from
  continuous-time Poisson arrival and eviction cycles.
- **Optimal eviction policy & KKT duality over the non-convex occupancy constraint (Section III & Appendix)**:
  Global optimality and uniqueness of the closed-form eviction timers $\tau_n^*$ over the non-convex
  feasible set $\{\boldsymbol{\tau} \ge 0 : B(\boldsymbol{\tau}) \le \tilde{B}\}$, together with the
  closed-form unlimited-capacity benchmark $C^*(\beta, \mathbf{p}, \boldsymbol{\lambda})$.
- **Threshold optimality, vanishing-discount Bellman analysis & ACOE verification (Appendix)**:
  Pathwise dominance of delaying off-request cache updates until request arrivals, finite- and
  infinite-horizon discounted Bellman monotonicity and threshold uniqueness over general Borel
  interarrival laws on $[0, \infty)$, closed-form solution of the Poisson Average-Cost Optimality
  Equation (ACOE), vanishing-discount limit $(1 - q) v_q \to g^*$, and optimality over arbitrary
  causal arrival-time policies.
- **SwiftCache algorithm, Q-learning & Gamma interarrival analysis (Sections IV & V)**:
  Full register state and request-driven execution of SwiftCache, exact fixed-point consistency with
  the optimal eviction timers, exponential moving average convergence, percentage cost-increase
  metrics, tabular Q-learning updates and greedy action selection, and exact mean, variance,
  exponential-specialization, and renewal arrival-rate theorems for the $\mathrm{Gamma}(\omega,
  \frac{1}{\omega \beta p_n})$ interarrival family. Empirical simulation curves in Figures 2–4 are
  numerical experiments in the source paper rather than formal theorems.

## Section-to-Module Mapping

| Paper Section / Appendix (`arXiv:2402.17111v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| General prerequisite (Renewal-Reward Theory) | `PaperLib.Probability.Renewal.Reward` | Completed/inclusive renewal-reward sums, almost-sure renewal-reward strong law, Wald's completed-cycle identity, expected renewal-reward theorem |
| Section II (System Model, Eq. (1)) & Section III stochastic cycles | `Papers.arxiv_2402_17111.RenewalCost` | Poisson Age-of-Version `ageOfVersion`, Campbell holding-phase identity `integral_holdingArrivalAgeSum_of_expMeasure`, continuous-time renewal-reward limits `tendsto_integral_multiItemEvictionCost_div` & `tendsto_integral_multiItemEvictionOccupancy_div`, `stochastic_eviction_optimal_policy`, `stochastic_unlimited_optimal_cost`, canonical `poissonCachingMeasure` realization |
| Section III (Theorem 1, Proposition 1) & Appendix KKT analysis | `Papers.arxiv_2402_17111.OptimalPolicy` | `evictionAvgCost`, `evictionAvgOccupancy`, `not_convex_evictionFeasibleSet`, `optimalEvictionTimer`, `optimalDualMultiplier`, `evictionAvgCost_optimal_le`, `evictionAvgCost_eq_optimal_iff`, `unlimitedOptimalCost`, `unlimitedOptimalCost_le_evictionAvgCost`, formalization notes counterexamples |
| Appendix (Proposition 2, Lemma 1, Proposition 3, infinite-horizon Bellman) | `Papers.arxiv_2402_17111.BellmanThreshold` | `delayUpdatesToRequests`, `pullHorizonCost_delayUpdatesToRequests_le`, `discountedCacheValue`, `monotoneOn_discountedCacheValue`, `exists_unique_discountedCacheThreshold`, `infiniteDiscountedCacheValue`, `exists_unique_infiniteDiscountedThreshold` |
| Appendix (Vanishing-discount limit & ACOE causal optimality) | `Papers.arxiv_2402_17111.AverageCostBellman` | `singleItemOptimalTimer`, `singleItemOptimalGain`, `cacheRelativeValue_acoe`, `tendsto_one_sub_mul_infiniteDiscountedCacheValue`, `causalArrivalPolicy_avgCost_ge`, `multiItem_causalArrivalPolicy_avgCost_ge`, `tendsto_multiItem_thresholdArrivalPolicy_unlimitedOptimalCost` |
| Sections IV & V (Model-Based Learning, Comparison to Model-Free Learning) | `Papers.arxiv_2402_17111.SwiftCache` | `SwiftCacheState`, `swiftCacheTimer`, `swiftCacheTimer_vec_eq_optimalEvictionTimer`, `swiftCacheStep`, `swiftCacheRun`, `tendsto_iterate_emaUpdate_const`, `percentageCostIncreaseMB`, `qLearningUpdate`, `qGreedyAction`, `percentageCostIncreaseMF`, `gammaInterarrivalLaw`, `integral_id_gammaInterarrivalLaw`, `variance_id_gammaInterarrivalLaw`, `ae_tendsto_renewalCountNat_gammaInterarrivalLaw` |
| Top-level paper export | `Papers.arxiv_2402_17111` | Re-exports all five paper modules |
