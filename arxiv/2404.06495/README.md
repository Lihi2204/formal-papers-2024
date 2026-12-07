# *$Proo\varphi$: A ZKP Market Mechanism* (`arXiv:2404.06495`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the ZKP market model, desiderata, core double-auction mechanism $Proo\varphi$, game-theoretic properties (Propositions 1–8), and worked examples (Examples 1–4) from Wenhao Wang, Lulu Zhou, Aviv Yaish, Fan Zhang, Ben Fisch, and Benjamin Livshits, *"$Proo\varphi$: A ZKP Market Mechanism"* (`arXiv:2404.06495`), verified entirely under standard Lean axioms.

## Source & Attribution

- **Title**: *$Prooφ$: A ZKP Market Mechanism*
- **Author(s)**: Wenhao Wang, Lulu Zhou, Aviv Yaish, Fan Zhang, Ben Fisch, Benjamin Livshits
- **Copyright**: Copyright © 2024 Wenhao Wang, Lulu Zhou, Aviv Yaish, Fan Zhang, Ben Fisch, Benjamin Livshits (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06495 (`arXiv:2404.06495v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2404_06495` and are re-exported by [`Papers/arxiv_2404_06495.lean`](Papers/arxiv_2404_06495/).

- [`Model.lean`](Papers/arxiv_2404_06495/Model.lean): ZKP market model (`ProverBid`, `MarketOutcome`, `ZKPMarketMechanism`), participant utilities (`userUtility`, `proverUtility`), classical `socialWelfare`, Sybil profile constructors, and Definitions 1–8 (`IsBudgetBalanced`, `IsDSIC`, `IsUserDSIC`, `IsProverDSIC`, `IsProverSybilProof`, `IsUserSybilProof`, `IsUserCollusionResistant`, `IsProverCollusionResistant`).
- [`CoreMechanism.lean`](Papers/arxiv_2404_06495/CoreMechanism.lean): the $Proo\varphi$ double-auction mechanism (`prooPhiOutcome`, `prooPhiMechanism`) built on `Cslib.GameTheory.SingleParameter.MultiUnit.rank`, single-update order-statistic invariance lemmas, Propositions 1–3, individual rationality, Section 5.1 collateral refund coverage, and embeddings into `Cslib.GameTheory.SingleParameter.Mechanism` and `Cslib.GameTheory.Mechanism.RelatedScheduling.CostMechanism`.
- [`SybilAndCapacity.lean`](Papers/arxiv_2404_06495/SybilAndCapacity.lean): Proposition 4 (`capacity_misreport_can_lose`), Proposition 5 (`prover_sybil_user_unprofitable_of_le_cost`, `prover_sybil_user_counterexample`, `prover_sybil_user_can_lose`), and Proposition 6 (`prover_sybil_welfare_counterexample`, `prooPhi_not_isProverSybilProof`, `prover_sybil_unallocated_welfare_increases`).
- [`ProverUserCollusion.lean`](Papers/arxiv_2404_06495/ProverUserCollusion.lean): Proposition 7 (`collusion_prover_user_can_lose`).
- [`TwoProverCollusion.lean`](Papers/arxiv_2404_06495/TwoProverCollusion.lean): Proposition 8 (`collusion_two_prover_can_lose`).
- [`Examples.lean`](Papers/arxiv_2404_06495/Examples.lean): Examples 1–4 (`example1_brief_intro`, `example2_capacity_misreport`, `example3_user_sybil`, `example4_prover_sybil`), refutations of Definitions 6–8 on the unmitigated core mechanism (`prooPhi_not_isUserSybilProof`, `prooPhi_not_isUserCollusionResistant`, `prooPhi_not_isProverCollusionResistant`), and the joint non-vacuity witness `nonvacuity_headline_hypotheses`.

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2404_06495`) | Status |
| :--- | :--- | :--- |
| Core Mechanism (§1.2, L158–166) | `prooPhiOutcome`, `prooPhiMechanism` | Faithful |
| Definition 1 (`def:budget-balance`, L348–351) | `IsBudgetBalanced` | Faithful |
| Definition 2 (`def:dsic`, L357–360) | `IsDSIC` | Faithful |
| Definition 3 (`def:uic`, L362–365) | `IsUserDSIC` | Faithful |
| Definition 4 (`def:pic`, L367–370) | `IsProverDSIC` | Faithful |
| Definition 5 (`def:prover-sybil-proof`, L377–380) | `IsProverSybilProof` | Faithful |
| Definition 6 (`def:user-sybil-proof`, L382–385) | `IsUserSybilProof` | Faithful |
| Definition 7 (`def:user-collusion-resistance`, L389–392) | `IsUserCollusionResistant` | Faithful |
| Definition 8 (`def:prover-collusion-resistance`, L394–397) | `IsProverCollusionResistant` | Faithful |
| Proposition 1 (`prop:new-wbb`, L408–411) | `prooPhi_isBudgetBalanced` | Faithful |
| Proposition 2 (`prop:new-duic`, L422–425) | `prooPhi_isUserDSIC`, `prooPhiUserMechanism_isDSIC` | Faithful |
| Proposition 3 (`prop:new-dpic`, L503–506) | `prooPhi_isProverDSIC`, `prooPhiProverCostMechanism_isDSIC` | Faithful |
| Collateral refund (§5.1, `subsec:missing-zkp`, L577–581) | `prooPhi_collateral_refund_covers_fee` | Faithful |
| Proposition 4 (`prop:capacity-misreport-fail`, L604–608) | `capacity_misreport_can_lose` | Faithful |
| Proposition 5 (`prop:prover-sybil-user`, L634–637) | `prover_sybil_user_can_lose` (+ `prover_sybil_user_counterexample`, `prover_sybil_user_unprofitable_of_le_cost`) | Repaired (see Formalization Notes) |
| Proposition 6 (`prop:sybil-good`, L668–672) | `prover_sybil_unallocated_welfare_increases` (+ `prover_sybil_welfare_counterexample`) | Repaired (see Formalization Notes) |
| Proposition 7 (`prop:collusion-prover-user`, L683–686) | `collusion_prover_user_can_lose` | Faithful |
| Proposition 8 (`prop:collusion-two-prover`, L697–700) | `collusion_two_prover_can_lose` | Faithful |
| Examples 1–4 (L169, L588, L620, L652) | `example1_brief_intro`, `example2_capacity_misreport`, `example3_user_sybil`, `example4_prover_sybil` | Faithful |

## Modeling Conventions

Ties among equal user fee bids and among equal prover unit costs are broken deterministically by participant index via `Cslib.GameTheory.SingleParameter.MultiUnit.rank`. Feasibility at 0-indexed count $j$ requires both $j < N$ and $\bar{S}_j < n$ so that the price-setting prover $p_{j+1}$ and task $f_{\bar{S}_j+1}$ exist; when no positive index is feasible, $\ell = 0$ and no tasks or provers are allocated. In `collusion_prover_user_can_lose` (Proposition 7) and `collusion_two_prover_can_lose` (Proposition 8), the existential witness over other prover and user bids uses $N \ge 3$ total provers (at least two honest provers in Proposition 7 and at least one honest prover in Proposition 8).

## Formalization Notes

1. **Proposition 5 (`prop:prover-sybil-user`, `main.tex:634-637`, `arXiv:2404.06495`) — Sybil user bid threshold.**
   The unrestricted statement asserts that whenever a prover $j < N$ submits any Sybil user bids, some honest prover and user bids cause prover $j$ to receive strictly lower utility than acting honestly. This does not hold if every Sybil user bid is at most prover $j$'s own unit cost $p_j$. Specifically, `prover_sybil_user_counterexample` proves under standard Lean axioms that for $N = 2$ and prover $0$ ($1$-indexed $j = 1 < 2$) with capacity $1$ and unit cost $p_0 = 10$, submitting a positive Sybil user bid $g = 5 < 10$ never lowers prover $0$'s utility for any honest other-prover and user bids (adding tasks never decreases $\ell$, and the clearing threshold at $\ell' = 1$ satisfies $f'_{\bar{S}_1 + 1} \ge p_{(1)} \ge 10 > 5$, so the Sybil task is never allocated). At the same time, `prover_sybil_user_unprofitable_of_le_cost` shows that submitting Sybil user bids with all $g_t \le p_j$ can never be strictly profitable on any nonnegative market. Adding the sharp condition $\exists t,\; p_j < g_t$ (necessary for any profitable user-Sybil deviation), `prover_sybil_user_can_lose` proves that for every $N \ge 2$ and $j < N$ with $s_j \ge 1$ and $p_j \ge 0$, there exist nonnegative honest prover and user bids causing prover $j$ to incur strictly lower utility.

2. **Proposition 6 (`prop:sybil-good`, `main.tex:668-672`, `arXiv:2404.06495`) — Initially unallocated prover hypothesis.**
   The unrestricted statement asserts that whenever any prover $j$ splits its capacity $s_j = \sum_k s_{j,k}$ into Sybil provers and strictly profits, social welfare increases. While the paper's discussion (`main.tex:650`) motivates this by an unallocated marginal prover splitting to enter the allocation, an already-allocated prover $j$ (rank $< \ell$) can simulate capacity underreporting (as in Example 2, `eg:new-not-pic`) by splitting into $(s'_j, p_j)$ and $(s_j - s'_j, M)$ with a high cost bid $M$. Specifically, `prover_sybil_welfare_counterexample` proves under standard Lean axioms that on $8$ tasks $(100,100,100,100,9,9,1,1)$ and $3$ provers $(4,0), (2,1), (2,100)$, splitting the already-allocated Prover $1$ into $(1,0)$ and $(3,101)$ strictly increases Prover $1$'s utility ($4 \to 100$) while strictly decreasing classical social welfare ($400 \to 298$), total user utility ($364 \to 0$), and honest User $0$'s utility ($91 \to 0$), which also refutes `IsProverSybilProof prooPhiMechanism` (`prooPhi_not_isProverSybilProof`). Under the sharp hypothesis that prover $j$ is initially unallocated ($\ell \le \mathrm{rank}(j)$), `prover_sybil_unallocated_welfare_increases` proves that any profitable Sybil split strictly increases classical social welfare (by at least prover $j$'s profit) and weakly increases the utility of every user and every other prover.
