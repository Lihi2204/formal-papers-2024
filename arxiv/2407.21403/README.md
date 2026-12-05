# Peer-to-Peer (P2P) Electricity Markets for Low Voltage Networks (`arXiv:2407.21403`)

## Formalization Notes

- **All-pairs vs. adjacent-pairs phase-angle constraints (`formulation.tex`, Eq. (15))**: The displayed optimization problem in `formulation.tex` specifies `\forall i, j \in N: |\theta_i - \theta_j| \le \pi/6` (`eq:angles_2`), whereas the informal prose explanation on line 99 refers to `"any two connected buses"`. `IsP2PFeasible` formalizes the literal all-pairs inequality (`IsAllPairAngleBounded`), while `P2PGrid.IsAdjAngleBounded` formalizes the adjacent-pairs variant; `IsAllPairAngleBounded.isAdjAngleBounded` bridges the two, and `threeBusPathGrid_adjAngle_not_allPairAngle` confirms that all-pairs boundedness is strictly stronger on path topologies.
- **Strong LP duality without Slater regularity**: Because trade execution fractions lie in `[0, 1]^T`, the negated objective `-tradeVolume` is automatically bounded below by `-(∑ t, max (mkt.trades t).quantity 0)`, so primal and dual optimal attainment hold whenever the LP-relaxed feasible set is nonempty, without requiring any interior-point or Slater regularity assumption.
- **Empirical simulation setup (`implementation.tex`, `results.tex`)**: Section 4 (`implementation.tex`) and Section 5 (`results.tex`, Tables 1–3) report numerical simulations in Pandapower/Gurobi on external 44-bus CIGRE and 80-bus Synthetic Voltage Control LV network datasets and K-means clusters of NREL/Global Solar Atlas time series. All mathematical definitions, optimization formulations, structural conservation and LP duality theorems, extreme-scaling curtailment laws (`tab:extreme_44`), and the `% Load Fulfilled w/ P2P` metric (`p2pLoadShare`) are formalized in full, alongside concrete 3-bus and 4-bus benchmarks and a 3-bus realization of the Hour-11 Seller-0 extreme-scaling row in [`Benchmarks.lean`](Papers/arxiv_2407_21403/Benchmarks.lean).
- **Statement discrepancies**: Two localized inconsistencies between prose descriptions and formulas/pseudocode in `arXiv:2407.21403` are documented with Lean-verified counterexamples in `## Formalization Notes`.

The notes below record localized discrepancies identified during formalization of Diana Vieira Fernandes, Nicolas Christin, and Soummya Kar, *Peer-to-Peer (P2P) Electricity Markets for Low Voltage Networks* (`arXiv:2407.21403`, dated `2024-07-31`). Both items come strictly from the active compiled LaTeX source reachable from `conference_101719.tex`.

---

### 1. Double-Auction Sorting Direction (`methods.tex`, Algorithm 1, lines 31–32 vs. line 53)

- **Source location (`arXiv:2407.21403`)**: `methods.tex`, Algorithm 1, lines 31–32, versus surrounding prose on line 53.
- **Note**: Lines 31–32 of Algorithm 1 state:
  ```latex
  Sort D by increasing p^d
  Sort S by decreasing p^s
  ```
  However, the accompanying prose on line 53 describes the sorting as:
  > *"This ordering scheme simulates an optimal matching: the highest willing buyer is paired with the lowest willing seller."*
  Sorting `D` by increasing `p^d` places the **lowest** willing buyer first, and sorting `S` by decreasing `p^s` places the **highest** asking seller first—reversing the stated high-bid / low-ask priority.
- **Counterexample (satisfying all standing assumptions of Section 2)**:
  In [`DoubleAuction.lean`](Papers/arxiv_2407_21403/DoubleAuction.lean), `counterexampleBuys` consists of two positive-quantity, positive-price buy orders (bus `0` bidding `3` for `1` unit; bus `1` bidding `5` for `1` unit), and `counterexampleSells` consists of two positive-quantity, positive-price sell orders (bus `2` asking `4` for `1` unit; bus `3` asking `2` for `1` unit).
  - Under the literal pseudocode (`runDoubleAuction`), Algorithm 1 pairs bus `0` (bid `3`) with bus `3` (ask `2`) and bus `1` (bid `5`) with bus `2` (ask `4`), clearing `2` units while never pairing the highest buyer (bus `1`) with the lowest seller (bus `3`) (`runDoubleAuction_counterexample_trades`, `runDoubleAuction_counterexample_not_highest_lowest`).
  - Under the prose ordering (`runDoubleAuctionOptimalOrder`, descending `p^d` and ascending `p^s`), bus `1` (bid `5`) is paired with bus `3` (ask `2`), leaving bus `0` (bid `3`) and bus `2` (ask `4`) unmatched (`runDoubleAuctionOptimalOrder_counterexample_trades`), yielding a strictly smaller total matched quantity (`1 < 2`, `runDoubleAuctionOptimalOrder_counterexample_lt`).
  - Extending both outcomes to Stage-2 DC market clearing on a 4-bus star grid (`orderSepGrid`) preserves the strict separation in LP-optimal cleared volume (`orderSep_lp_optimal_separation` in [`Benchmarks.lean`](Papers/arxiv_2407_21403/Benchmarks.lean)).
- **Formalization resolution**: Both `runDoubleAuction` (literal Algorithm 1 sorting) and `runDoubleAuctionOptimalOrder` (prose high-bid / low-ask sorting) are formalized and proved to satisfy all conservation, positivity, and price-compatibility invariants in `DoubleAuction.lean`.

---

### 2. Slack-Bus Power Mismatch Sign Convention (`formulation.tex`, lines 39–41, 53–54, and 75)

- **Source location (`arXiv:2407.21403`)**: `formulation.tex`, Eq. (4) (line 40) / Eq. (17) (, line 75), versus the prose sign summary on lines 53–54.
- **Note**: Equations (4) and (17) define the slack-bus power mismatch as:
  $$P_{i_\text{ref}} = \sum_{i \in N \setminus \{i_\text{ref}\}} (g_i - \rho_i),$$
  while Eq. (3) / Eq. (13) sets $g_i - \rho_i = \sum_{j \in \text{Adj}(i)} B_{ij}(\theta_i - \theta_j)$ for all $i \in N \setminus \{i_\text{ref}\}$ with symmetric susceptances $B_{ij} = B_{ji}$. By Kirchhoff conservation ($\sum_{i \in N} \sum_j B_{ij}(\theta_i - \theta_j) = 0$), the outgoing DC flow from the slack bus into the grid is necessarily $-P_{i_\text{ref}}$:
  $$\sum_{j \in \text{Adj}(i_\text{ref})} B_{i_\text{ref} j}(\theta_{i_\text{ref}} - \theta_j) = -\sum_{i \in N \setminus \{i_\text{ref}\}} (g_i - \rho_i) = -P_{i_\text{ref}}.$$
  Consequently:
  - When non-slack generation exceeds non-slack load, $P_{i_\text{ref}} > 0$ (positive, not negative) while the slack bus **absorbs** excess power (outgoing flow $< 0$).
  - When non-slack load exceeds non-slack generation, $P_{i_\text{ref}} < 0$ (negative, not positive) while the slack bus **supplies** deficit power (outgoing flow $> 0$).
  This reverses the parenthetical sign assignment in the prose on line 53 (*"acting as a load (negative value) or as a generator (positive value)"*), whereas the numerical results in Tables 1–3 report negative `Slack Power` values when non-slack load exceeds local generation—such as `-12.898` (Hour 6) and `-7.222` (Hour 11) in Table 1 (`tab-44-24.tex`), `-42.994` (Hour 6) and `-22.860` (Hour 11) in Table 2 (`tab-80-24.tex`), and `-07.223` in Table 3 (`tab-extreme-24.tex`)—consistent with Eqs. (4) and (17).
- **Counterexamples & Exact Characterizations (satisfying all standing assumptions of Section 3)**:
  - `P2PMarket.computedSlackPower_pos_iff`, `P2PMarket.computedSlackPower_neg_iff`, and `P2PMarket.slack_injection_balance` in [`MarketFormulation.lean`](Papers/arxiv_2407_21403/MarketFormulation.lean) prove the exact sign equivalences from Eqs. (3), (4), (13), and (17).
  - `twoBusMarket_optimal_witness` exhibits a feasible and optimal 2-bus market where the slack bus absorbs excess power (`nodalDCFlow θ 0 = -2 < 0`) with `slackPower = 2 > 0`.
  - `twoBusDeficitMarket_witness` exhibits a feasible 2-bus deficit market (`baseLoad 1 = 2`, `baseGen 1 = 0`) where the slack bus supplies power into the grid (`nodalDCFlow θ 0 = 2 > 0`) with `slackPower = -2 < 0`; `extremeScaledMarket_lp_optimal_witness` in [`Benchmarks.lean`](Papers/arxiv_2407_21403/Benchmarks.lean) exhibits the same sign behavior (`P_{i_\mathrm{ref}} = -7.223 < 0` under net load deficit) in the Hour-11 extreme-scaling benchmark.
- **Formalization resolution**: `MarketFormulation.lean` formalizes Eqs. (4) and (17) verbatim via `P2PMarket.computedSlackPower` and establishes the exact signed flow characterizations `computedSlackPower_pos_iff`, `computedSlackPower_neg_iff`, and `slack_injection_balance`.

## Source & Attribution

- **Title**: *Peer-to-Peer (P2P) Electricity Markets for Low Voltage Networks*
- **Author(s)**: Diana Vieira Fernandes, Nicolas Christin, Soummya Kar
- **Copyright**: Copyright © 2024 Diana Vieira Fernandes, Nicolas Christin, Soummya Kar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21403 (`arXiv:2407.21403`, dated `2024-07-31`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization verifies in Lean 4 (using only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) the mathematical theory and algorithms of the two-stage peer-to-peer (P2P) electricity market clearing framework developed in Fernandes, Christin, and Kar (`arXiv:2407.21403`).

### Covered Mathematical Content
- **Stage-1 Double Auction (`methods.tex`, Section 2 & Algorithm 1)**:
  - Buy orders `D` and sell orders `S`, both the literal ascending-bid / descending-ask ordering (`runDoubleAuction`) and the descending-bid / ascending-ask ordering described in the prose (`runDoubleAuctionOptimalOrder`).
  - Trade positivity, residual quantity nonnegativity, exact global, per-bus, and per-order quantity conservation, price compatibility, and order-capacity upper bounds.
- **Stage-2 DC Power Flow & Market Clearing (`formulation.tex`, Section 3, Eqs. (1)–(18))**:
  - Low-voltage grid representation (`P2PGrid`, `P2PBranch`, `P2PContract`, `P2PMarket`, `P2PSchedule`) bridged to resistor networks, bus susceptance Laplacians, and slack-reduced Power Transfer Distribution Factors (`slackReducedPTDF`).
  - Trade-adjusted generation and load equations, generation/load box limits, nodal DC balance, line capacity constraints, $\pi/6$ phase-angle limits, slack reference angle, slack power mismatch, and short-circuit limits.
  - Trade-volume cancellation, slack-bus power sign characterizations, convexity of the LP relaxation, and finite existence of binary optima.
- **Two-Stage Coupling, LP Strong Duality, & Extreme-Volume Scaling (`implementation.tex` & `results.tex`, Sections 4–5)**:
  - Exact two-stage market constructor `marketOfDoubleAuction` transferring Stage-1 bounds and per-bus bid/ask caps to Stage-2 LP and binary feasible schedules.
  - Exact unrestricted-variable inequality LP reformulation over `T ⊕ V ⊕ Unit → ℝ`, automatic objective boundedness below on `[0, 1]^T`, strong LP duality without Slater regularity (`exists_isP2POptimal_and_dualOptimal_of_feasible`, zero-gap optimality certificates, and `sSup` duality), and convexity of the LP optimal set.
  - Extreme-volume scaling laws (`P2PMarket.scaleTrades`) proving forced partial execution (`x_t < 1`) and binary rejection (`x_t = 0`) when proposed volumes exceed nodal margins, alongside feasibility and optimal-volume monotonicity for scaling factors `1 ≤ α`.
- **Concrete Benchmarks & Metrics (`Benchmarks`)**:
  - End-to-end 4-bus radial distribution benchmark (`fourBusMarket`), Hour-11 Seller-0 (Bus 16) $10^2$ extreme-scaling LP-vs-binary separation (`x_0 = 0.534 < 1`, volume `64.946`, `P_{i_\mathrm{ref}} = -7.223`), line-capacity congestion integrality-gap example with explicit dual shadow-price certificates, two-stage sorting separation on a common grid, and the P2P load-fulfillment share metric (`p2pLoadShare`).

## Section-to-Module Mapping

| Source Section | Content | Lean Module |
|:--- |:--- |:--- |
| `methods.tex` (§2, Alg. 1) | Double-auction orders, matching algorithms, conservation, sorting separation | [`DoubleAuction.lean`](Papers/arxiv_2407_21403/DoubleAuction.lean) |
| `formulation.tex` (§3, Eqs. (1)–(18)) | DC grid/PTDF model, market constraints, slack sign, relaxation & binary optima | [`MarketFormulation.lean`](Papers/arxiv_2407_21403/MarketFormulation.lean) |
| `methods.tex`, `formulation.tex`, `implementation.tex`, `results.tex` | Two-stage coupling, unrestricted inequality LP strong duality, extreme scaling | [`DualityAndRelaxation.lean`](Papers/arxiv_2407_21403/DualityAndRelaxation.lean) |
| `implementation.tex`, `results.tex` (§§4–5, `tab:extreme_44`) | 3-/4-bus benchmarks, complementary slackness, $10^2$ scaling witness, `p2pLoadShare` | [`Benchmarks.lean`](Papers/arxiv_2407_21403/Benchmarks.lean) |
| Umbrella export | Re-exports all modules under `Papers.arxiv_2407_21403` | [`../arxiv-2407.21403.lean`](Papers/arxiv_2407_21403/) |
