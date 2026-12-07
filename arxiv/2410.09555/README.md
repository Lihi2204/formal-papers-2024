# Parallel Execution Fee Mechanisms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Abdoulaye Ndiaye, *Parallel Execution Fee Mechanisms*,
`arXiv:2410.09555v2` (2024).

## Formalization Notes

The following discrepancies between intermediate expressions and stated formulas were identified
while formalizing `FCW_25.tex` (`arXiv:2410.09555v2`):

1. **Sojourn-Time Exponential Rate in Appendix A (eqs. (15), (20), (25))**:
   - *Source proof*: Appendix A (`FCW_25.tex`, lines 396, 406, 416) writes the stationary sojourn
     density of a unit-rate $M/M/1$ queue with arrival rate $\lambda_i$ as
     $f_{T_i}(t) = \lambda_i e^{-\lambda_i t}$ and integrates to obtain $c / \lambda_i$ and
     $\lambda_i / (d + \lambda_i)$ before equating them to $c / (1 - \lambda_i)$ and
     $(1 - \lambda_i) / (1 + d - \lambda_i)$.
   - *Counterexample & repair*: For a unit-rate ($\mu = 1$) $M/M/1$ queue with arrival rate
     $\lambda_i \in (0, 1)$, the stationary sojourn time $T_i = W_i + S_i$ is exponentially
     distributed with effective service rate $1 - \lambda_i$, so
     $f_{T_i}(t) = (1 - \lambda_i) e^{-(1 - \lambda_i) t}$. Whenever $\lambda_i \ne 1 / 2$ (e.g.,
     $\lambda_i = 1 / 3$, $c = 1$, $d = 1$), $c / \lambda_i = 3 \ne 3 / 2 = c / (1 - \lambda_i)$
     and $\lambda_i / (d + \lambda_i) = 1 / 4 \ne 2 / 5 = (1 - \lambda_i) / (1 + d - \lambda_i)$.
     Formalized in `Papers.arxiv_2410_09555.appendix_intermediate_rate_counterexample` and
     `appendix_intermediate_rate_concrete_witness`; the final closed-form expressions in
     eq. (26) are exact and proved directly from `ProbabilityTheory.mm1SojournMeasure`.

2. **Derivative of the Isoelastic Gross Value Function (Corollary 1, line 329)**:
   - *Source proof*: Section 4.3 (`FCW_25.tex`, line 305) defines
     $V_i(\lambda_i) = \frac{(\lambda_i / \Lambda_i)^{1 - 1/\varepsilon_i}}{1 - 1/\varepsilon_i}$
     as the primitive of $V_i'(\lambda_i) = (\lambda_i / \Lambda_i)^{-1/\varepsilon_i}$, whereas
     line 329 prints $V_i'(\lambda_i) = \Lambda_i \lambda_i^{-1/\varepsilon_i}$.
   - *Counterexample & repair*: Differentiating
     $V_i(\lambda_i) = \frac{(\lambda_i / \Lambda_i)^{1 - 1/\varepsilon_i}}{1 - 1/\varepsilon_i}$
     with respect to $\lambda_i$ yields $(1 / \Lambda_i)(\lambda_i / \Lambda_i)^{-1/\varepsilon_i}$,
     which differs from both $(\lambda_i / \Lambda_i)^{-1/\varepsilon_i}$ and
     $\Lambda_i \lambda_i^{-1/\varepsilon_i}$ whenever $\Lambda_i \ne 1$ (e.g.,
     $(\Lambda_i, \varepsilon_i, \lambda_i) = (2, 2, 1)$). Formalized in
     `Papers.arxiv_2410_09555.isoelastic_primitive_derivative_counterexample` and
     `isoelastic_primitive_derivative_concrete_witness`. Notice that Corollary 1 only uses
     $V_i(\lambda_i)$ directly and is unaffected.

3. **Linear Delay Cost Term in Corollary 2 (`FCW_25.tex`, lines 348–355)**:
   - *Source statement*: Corollary 2 states that under the assumptions of Corollary 1, when
     $\mu$ is negligible compared to $p_i, p_j$ and $\varepsilon_i, \varepsilon_j \to \infty$,
     the price ratio simplifies to $\frac{p_i}{p_j} \approx \frac{\lambda_i}{\lambda_j} \cdot
     \frac{\Lambda_j}{\Lambda_i}$.
   - *Counterexample & repair*: Taking $\mu \to 0^+$ and $\varepsilon_i, \varepsilon_j \to \infty$
     in the Corollary 1 approximation yields
     $\frac{(\lambda_i / \Lambda_i) d / (1 + d)^2 + c \lambda_i}{(\lambda_j / \Lambda_j) d / (1 + d)^2 + c \lambda_j}$,
     whose additive delay terms $c \lambda_i$ and $c \lambda_j$ are independent of market size
     $\Lambda_i, \Lambda_j$. Whenever $c > 0$, $d > 0$, and $\Lambda_i \ne \Lambda_j$ (e.g.,
     $(\lambda_i, \lambda_j, \Lambda_i, \Lambda_j, c, d) = (1 / 4, 1 / 2, 2, 1, 1, 1)$, giving
     $9 / 20 \ne 1 / 4$), this ratio differs from $(\lambda_i / \lambda_j)(\Lambda_j / \Lambda_i)$.
     Formalized in `Papers.arxiv_2410_09555.corollary_two_positive_linear_delay_counterexample`
     and `corollary_two_positive_linear_delay_concrete_witness`. The exact formula holds when
     $c = 0$ (purely multiplicative delay discount) or in the limit $c \to 0^+$
     (`corollary_two_multiplicative_delay_limit`), and analogously for the exact $M/M/1$
     isoelastic optimal price ratio in the small-load limit
     (`corollary_two_exact_elastic_zero_mu_limit`,
     `corollary_two_exact_multiplicative_delay_limit`).

4. **Relative-Pricing Condition in Proposition 1 (`FCW_25.tex`, Section 4.1, lines 263–268)**:
   - *Source proof*: The proof constructs $\underline{\kappa} > 0$ such that
     $p_1(\underline{\kappa}) > p_i(0)$ for all $i \ne 1$ and $\lambda_1 p_1(\lambda_1)$ is
     increasing on $[0, \underline{\kappa}]$. Under uniform pricing ($p_1 = \dots = p_N = p$), this
     immediately forces queues $2, \dots, N$ to be inactive; under relative pricing
     $(p_1, \dots, p_N)$, however, the mechanism can set a lower price $p_i < p_i(0)$ in queue
     $i \ne 1$ to attract positive demand $\lambda_i > 0$.
   - *Counterexample & repair*: For $N = 2$ with $p_0(\lambda) = 10 - 8\lambda$,
     $p_1(\lambda) = 8 - \lambda$, and $\kappa = 1 / 5$, we have $0 < p_1(0) = 8 < 8.4 = p_0(1 / 5)$
     and $\lambda_0 p_0(\lambda_0)$ strictly increasing on $[0, 1 / 5]$, yet splitting capacity as
     $\boldsymbol{\lambda} = (1 / 10, 1 / 10)$ at prices $(46 / 5, 79 / 10)$ is a feasible
     relative-price equilibrium with strictly higher total revenue ($171 / 100 > 168 / 100$) than
     allocating all capacity to queue $0$. Formalized in
     `Papers.arxiv_2410_09555.proposition_one_relative_pricing_marginal_revenue_counterexample`.
     Under the marginal-revenue dominance condition $R_i(\lambda_i) < R_1(a + \lambda_i) - R_1(a)$
     (which always holds on a sufficiently small interval $[0, \underline{\kappa}]$ whenever
     $V_1', \overline{D}_1, \overline{C}_1$ have right-derivatives on $[0, \delta_0)$ continuous
     from the right at $0$, since $R_1'(0) = p_1(0) > p_i(0)$), allocating all capacity to queue
     $1$ is uniquely optimal (`relative_price_revenue_max_allocates_to_queue_one` and
     `exists_proposition_one_threshold_of_hasDerivAt`).

## Source & Attribution

- **Title**: *Parallel Execution Fee Mechanisms*
- **Author(s)**: Abdoulaye Ndiaye
- **Copyright**: Copyright © 2024 Abdoulaye Ndiaye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09555 (`arXiv:2410.09555v2`); arXiv econ.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical models, examples, propositions, corollaries, and proofs in Sections 2–4 and
Appendix A of `arXiv:2410.09555v2` (`FCW_25.tex`) are formalized
inside `namespace Papers.arxiv_2410_09555` and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders:

- **Two-Queue Execution Example (Section 2, Figures 1–4)**: Exact rational formalization of
  Queue A (`[15, 10, 5]`, $\mathbb{E}[v_a] = 10$) and Queue B (`[8, 6, 4]`,
  $\mathbb{E}[v_b] = 6$) with two arrivals per queue and global capacity $5$, verifying the
  execution order and remaining backlogs under raw-value global ordering (`4` from A, `1` from B)
  versus market value-weighted ordering (`3` from A', `2` from B').
- **Multi-Queue Blockchain Execution Model (Sections 3 and 4)**: $N$-queue parallel execution
  market (`ParallelQueueMarket N`), realized and expected user utilities, inverse demand /
  equilibrium price $p_i(\lambda_i) = V_i'(\lambda_i)\overline{D}_i(\lambda_i) -
  \overline{C}_i(\lambda_i)$, local Nash equilibrium demand, global inclusion capacity
  constraint $\sum_{i=1}^N \lambda_i \le \kappa$, and uniform-price and relative-price revenue
  and social welfare maximization objectives.
- **Revenue Maximization (Section 4.1, Proposition 1)**: Existence of a threshold capacity
  $\underline{\kappa} > 0$ (`exists_proposition_one_threshold_of_hasDerivAt`,
  `proposition_one_revenue_max_exclusion`) such that for all $\kappa \in (0, \underline{\kappa}]$,
  both revenue-maximizing uniform pricing and (under marginal-revenue dominance) revenue-maximizing
  relative pricing yield capacity-feasible equilibria allocating all capacity to queue $1$
  ($\mathcal{S} = \{1\}$).
- **Welfare Maximization (Section 4.2, Proposition 2)**: KKT and global optimality theorems
  (`kkt_capacity_solution_serves_all_queues`, `proposition_two_welfare_max_serves_all_queues`,
  `proposition_two_relative_price_optimum_serves_all_queues`) showing that when each queue net
  welfare $W_i$ is strictly concave and $W_i'(0) > \nu > 0$ with
  $\sum_{i=1}^N (W_i')^{-1}(\nu) = \kappa$, every social optimum allocates strictly positive
  capacity to all queues ($\mathcal{S} = \{1, \dots, N\}$).
- **Welfare-Maximizing Relative Pricing & $M/M/1$ Approximations (Section 4.3 & Appendix A)**:
  - **Proposition 3** (`proposition_three_socially_optimal_relative_price_iff`): Pigouvian
    socially optimal relative price
    $p_i = -V_i(\lambda_i)\overline{D}_i'(\lambda_i) + \lambda_i\overline{C}_i'(\lambda_i) + \mu$.
  - **$M/M/1$ Exponential Delay Expectations (Appendix A)** (`mm1LinearDelayCost_eq`,
    `mm1ExpDelayDiscount_eq`): evaluation of $\overline{C}_i(\lambda_i) = c / (1 - \lambda_i)$ and
    $\overline{D}_i(\lambda_i) = (1 - \lambda_i) / (1 + d - \lambda_i)$ from the stationary
    sojourn-time law of a unit-rate $M/M/1$ queue (`ProbabilityTheory.mm1SojournMeasure`).
  - **Corollary 1** (`corollary_one_price_ratio_bounds`, `corollary_one_tendsto_ratio_one`):
    explicit non-asymptotic two-sided bounds and asymptotic exactness as
    $(\lambda_i, \lambda_j) \to (0^+, 0^+)$ for all $\mu \ge 0$ for the small-load isoelastic
    price ratio approximation.
  - **Corollary 2** (`corollary_two_elastic_zero_mu_limit`,
    `corollary_two_multiplicative_delay_limit`, `corollary_two_exact_elastic_zero_mu_limit`,
    `corollary_two_exact_multiplicative_delay_limit`): limit as $\mu \to 0^+$ and
    $\varepsilon_i, \varepsilon_j \to \infty$, followed by the vanishing linear delay cost limit
    ($c = 0$ and $c \to 0^+$) yielding $(\lambda_i / \lambda_j)(\Lambda_j / \Lambda_i)$.

## Module Structure

- [`Papers/arxiv_2410_09555/Model.lean`](Papers/arxiv_2410_09555/Model.lean): multi-queue market structures, utilities,
  equilibrium prices, feasibility, and revenue/welfare objectives.
- [`Papers/arxiv_2410_09555/Example.lean`](Papers/arxiv_2410_09555/Example.lean): Section 2 two-queue example and market
  value-weighted ordering.
- [`Papers/arxiv_2410_09555/RevenueMaximization.lean`](Papers/arxiv_2410_09555/RevenueMaximization.lean): Section 4.1
  Proposition 1 on low-capacity single-queue exclusion under revenue maximization.
- [`Papers/arxiv_2410_09555/WelfareMaximization.lean`](Papers/arxiv_2410_09555/WelfareMaximization.lean): Section 4.2
  Proposition 2 on interior full-queue service under social welfare maximization.
- [`Papers/arxiv_2410_09555/OptimalPricing.lean`](Papers/arxiv_2410_09555/OptimalPricing.lean): Section 4.3 Proposition 3,
  Corollaries 1–2, and Appendix A $M/M/1$ delay cost and discount formulas.
- [`Papers/arxiv_2410_09555/Errata.lean`](Papers/arxiv_2410_09555/Errata.lean): compiling counterexamples for source
  discrepancies and joint-satisfiability witnesses for the multi-queue model.

General reusable stationary $M/M/1$ sojourn-time distribution and Laplace/moment results reside in
`PaperLib.Probability.Queueing.MM1Sojourn`.
