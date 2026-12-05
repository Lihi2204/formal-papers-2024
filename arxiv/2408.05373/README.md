# Evolutionary mechanisms that promote cooperation may not promote social welfare

## Formalization Notes

The notes below record a normalization discrepancy identified in the compiled LaTeX source of:

> The Anh Han, Manh Hong Duong, and Matjaz Perc,
> *"Evolutionary mechanisms that promote cooperation may not promote social welfare"*,
> `arXiv:2408.05373v1` (`revised1_-_clean.tex`, *J. R. Soc. Interface* 21, 20240547, 2024, DOI `10.1098/rsif.2024.0547`).

### 1. Per-Capita vs. Total-Population Normalization in Net Social Welfare

- **Source location**: `revised1_-_clean.tex` (`arXiv:2408.05373v1`), Section 2.3 (*Social welfare with external intervention*), Equations (6)–(7) and display equation on line 267.
- **Note**: Equation (6) (line 252) defines the stationary social welfare $SW$ on a per-capita basis by dividing the total state payoff $SW(\mathbf{n})$ by the population size $N$:
  $$SW = \sum_{\mathbf{n}} \frac{SW(\mathbf{n})\bar{p}_{\mathbf{n}}}{N}.$$
  Equation (7) (line 265), however, defines the expected institutional budget $E(\Theta)$ per evolutionary step as a population total without dividing by $N$:
  $$E(\Theta) = \sum_{\mathbf{n}} \theta_{\mathbf{n}} \bar{p}_{\mathbf{n}}, \qquad \theta_{\mathbf{n}} = \sum_{i=1}^m n_i \theta_i.$$
  Line 267 then subtracts $E(\Theta)$ directly from $SW(\Theta)$:
  $$SW(\Theta) - E(\Theta).$$
  When $SW(\Theta)$ is the normalized per-capita welfare of Equation (6)—as used throughout Section 3.2 and Figure 2, where institutional reward under cost-inefficient parameters ($N = 50$, $\mu = 0.001$, $\beta = 0.1$, $a = 0.7$, $\delta = 1.2$, Donation game $R = 1, S = -1, T = 2, P = 0$) achieves positive net social welfare—subtracting the unnormalized total budget $E(\Theta)$ instead of the per-capita budget $E(\Theta)/N$ mixes per-capita payoff units with total-population expenditure units and reverses the sign of net social welfare.
- **Compiling Lean counterexample**: Theorem `Papers.arxiv_2408_05373.benchmark_unnormalized_vs_net_welfare_counterexample` in [`InstitutionalIncentives.lean`](Papers/arxiv_2408_05373/InstitutionalIncentives.lean) evaluates both quantities on the exact benchmark configuration of Figure 2 ($N = 50$, $\mu = 1/1000$, $\beta = 1/10$, $a = 7/10$, $\delta = 6/5$, $(R, S, T, P) = (1, -1, 2, 0)$) and proves:
  $$\text{instRewardUnnormalizedNetWelfare} = SW(\Theta) - E(\Theta) < -2 < 0,$$
  whereas the per-capita normalized net welfare satisfies
  $$\text{instRewardNetWelfare} = SW(\Theta) - \frac{E(\Theta)}{N} > 0,$$
  in agreement with Figure 2(c).
- **Formalized statement**: Dividing the expected institutional expenditure by $N$ restores dimensional consistency:
  $$SW_{\mathrm{net}}(\Theta) = SW(\Theta) - \frac{E(\Theta)}{N} = \sum_{\mathbf{n}} \frac{SW(\mathbf{n}) - \theta_{\mathbf{n}}}{N}\bar{p}_{\mathbf{n}}.$$
  This repaired per-capita net welfare is formalized as `netSocialWelfare` and proved equivalent to the statewise net per-capita payoff average in `netSocialWelfare_eq_sum` and `unnormalizedNetWelfare_sub_netSocialWelfare` ([`StationaryDistribution.lean`](Papers/arxiv_2408_05373/StationaryDistribution.lean)) as well as `instRewardNetWelfare_eq` ([`InstitutionalIncentives.lean`](Papers/arxiv_2408_05373/InstitutionalIncentives.lean)).

## Source & Attribution

- **Title**: *Evolutionary mechanisms that promote cooperation may not promote social welfare*
- **Author(s)**: The Anh Han, Manh Hong Duong, Matjaz Perc
- **Copyright**: Copyright © 2024 The Anh Han, Manh Hong Duong, Matjaz Perc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05373 (`arXiv:2408.05373v1`); DOI: https://doi.org/10.1098/rsif.2024.0547; J. R. Soc. Interface 21, 20240547 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization models and proves the mathematical framework and analytical results of Han, Duong, and Perc (`arXiv:2408.05373v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration contained in `namespace Papers.arxiv_2408_05373`.

The paper compares peer incentives (peer punishment $SP$ and peer reward $SR$) and institutional incentives (institutional reward and institutional punishment) in a well-mixed finite population of size $N$ playing the one-shot Prisoner's Dilemma under Fermi imitation with selection intensity $\beta$ and mutation rate $\mu \in (0, 1]$. While evolutionary game theory traditionally evaluates mechanisms by the equilibrium frequency of cooperation $f_C$, incorporating incentive costs into per-capita social welfare $SW$ reveals systematic misalignment between maximizing cooperation and maximizing social welfare.

**Scope note**: Every analytical model, Markov chain construction, ergodicity theorem, payoff decomposition, asymptotic scaling law, and optimality result from Sections 2.1–2.3 and 3.1–3.2 is proved in full generality across arbitrary population sizes $N \ge 2$, mutation rates $\mu \in (0, 1]$, selection intensities $\beta \in \mathbb{R}$, and Prisoner's Dilemma parameters $(R, S, T, P)$. Parameter-sweep plots at $N = 50$ in Figures 1–2 and Supporting Information Figures S1–S5 are captured through these general-$N$ theorems together with exact rational stationary-distribution witnesses on the benchmark Donation game $(R, S, T, P) = (1, -1, 2, 0)$.

## Section-to-Module Mapping

| Source Section (`arXiv:2408.05373v1`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2.1 (*Prisoner's Dilemma*, Eqs. on lines 189–201) | [`PrisonersDilemma.lean`](Papers/arxiv_2408_05373/PrisonersDilemma.lean) | Two-player PD payoff matrix `pdPayoffMatrix`, ordering `IsPDOrdering` ($S < P < R < T$), strict dominance of defection, unique pure Nash equilibrium, dilemma-strength scaling `scaledPDPayoffMatrix` ($T - R = P - S = 1$), and benchmark Donation game `benchmarkPDMatrix` (`(1, -1, 2, 0)`). |
| Section 2.2 (*Evolutionary processes*, Eqs. 1–4) | [`EvolutionaryProcess.lean`](Papers/arxiv_2408_05373/EvolutionaryProcess.lean) | Population simplex `PopulationState m N`, stars-and-bars cardinality $\binom{N+m-1}{m-1}$, Fermi imitation probability `fermiProb` with $\beta = 0$ and $\beta \to +\infty$ limits, pairwise expected fitness, and one-step transition matrix `evolTransitionMatrix`. |
| Sections 2.2–2.3 (*Strategy frequency*, *Social welfare*, *Social welfare with external intervention*, Eqs. 5–7) | [`StationaryDistribution.lean`](Papers/arxiv_2408_05373/StationaryDistribution.lean) | Irreducibility, aperiodicity, primitivity, and uniqueness of the positive stationary distribution `stationaryDist`, ergodic convergence, equilibrium strategy frequencies `strategyFreq`, neutral drift $f_i = 1/m$, mutation floor, per-capita social welfare `socialWelfare`, expected cost `expectedInstCost`, and per-capita net welfare `netSocialWelfare`. |
| Section 3.1 (*Peer incentives*, Fig. 1, lines 282–327) | [`PeerIncentives.lean`](Papers/arxiv_2408_05373/PeerIncentives.lean) | Three-strategy payoff matrices `peerPunishmentMatrix` and `peerRewardMatrix`, $2/3$ neutral-drift cooperation frequency, exact statewise payoff/welfare decompositions, universal divergence $SW_{PP}(\delta) \to -\infty$ and $SW_{PR}(\delta) \to +\infty$ as $\delta \to +\infty$, and exact rational misalignment witnesses on the benchmark Donation game. |
| Section 3.2 (*Institutional incentives*, Fig. 2, Figs. S1–S5, lines 332–365, 510–538) | [`InstitutionalIncentives.lean`](Papers/arxiv_2408_05373/InstitutionalIncentives.lean) | Two-strategy institutional reward and punishment models, exact cooperation equivalence at equal efficiency $a = b$, net-welfare superiority of reward over punishment, three-regime efficiency trichotomy for reward ($a > 1$, $a = 1$, $0 < a < 1$), universal over-punishment divergence ($b > 0$), interior global welfare optima at sub-maximal cooperation, cost-minimization vs. welfare-maximization misalignment, weaker-dilemma monotonicity, and Section 2.3 unit-mismatch counterexample. |
| Root re-export | [`../arxiv_2408_05373.lean`](Papers/arxiv_2408_05373/) | Public re-export of all five modules under `Papers.arxiv_2408_05373`. |
| Section 2.3 formalization note | `## Formalization Notes` | Normalization mismatch between per-capita $SW$ (Eq. 6) and total-population $E(\Theta)$ (Eq. 7) on line 267. |

## Key Formalized Theorems

- **Ergodicity and Equilibrium Characterization** (`StationaryDistribution.lean`):
  - `isIrreducible_evolTransitionMatrix`, `isAperiodic_evolTransitionMatrix`, `isPrimitive_evolTransitionMatrix`: for $m \ge 2$, $N \ge 1$, and $\mu \in (0, 1)$ (or $\mu = 1$ with $m \ge 3$ or $N \ge 2$), the evolutionary Markov chain is irreducible, aperiodic, and primitive, with unique strictly positive stationary distribution `stationaryDist` (`stationaryDist_pos`) and geometric convergence (`tendsto_evolTransitionMatrix_pow`).
  - `strategyFreq_stationaryDist_zero_beta` and `strategyFreq_stationaryDist_ge_floor`: at neutral drift ($\beta = 0$), every strategy has equilibrium frequency $1 / m$; for any $\beta \in \mathbb{R}$, every strategy frequency is bounded below by $\mu / (N(\mu + m - 1))$.
- **Peer Incentives vs. Social Welfare** (`PeerIncentives.lean`):
  - `peerPunishWelfare_eq` and `peerRewardWelfare_eq`: exact decomposition of stationary per-capita social welfare into baseline cooperative PD payoff minus $\frac{\delta + \varepsilon}{N(N-1)}\mathbb{E}[n_D n_{SP}]$ for peer punishment and plus $\frac{\delta - \varepsilon}{N(N-1)}\mathbb{E}[n_{SR}(n_C + n_{SR} - 1)]$ for peer reward.
  - `tendsto_peerPunishWelfare_atTop` and `tendsto_peerRewardWelfare_atTop`: across all $N \ge 2$, $\mu \in (0, 1]$, and $\beta \in \mathbb{R}$, increasing incentive impact $\delta \to +\infty$ drives peer-punishment welfare to $-\infty$ and peer-reward welfare to $+\infty$.
  - `peerPunish_vs_peerReward_misalignment_benchmark` and `peerPunish_delta_increase_misalignment_benchmark`: exact rational stationary-distribution proofs on the benchmark Donation game ($N = 2$, $\varepsilon = 1$, $\beta = \log 2$) showing higher cooperation under peer punishment ($844/2817 > 4/17$) alongside strictly higher social welfare under peer reward ($3733/12495 > 86/313$), and showing that raising peer punishment from $\delta = 1$ to $\delta = 2$ increases cooperation ($8/13 \to 110/177$) while reducing social welfare ($38/91 \to 115/354$).
- **Institutional Incentives, Efficiency Trichotomy, and Welfare Optimality** (`InstitutionalIncentives.lean`):
  - `instRewardCoopFreq_eq_instPunishCoopFreq_of_eq_eff`: at equal impact-to-cost ratios $a = b$, institutional reward and institutional punishment induce identical transition matrices, stationary distributions, and equilibrium cooperation frequencies for all $N \ge 2$, $\mu \in (0, 1]$, $\beta \in \mathbb{R}$, and $\delta \in \mathbb{R}$.
  - `instRewardNetWelfare_gt_instPunishNetWelfare_of_ge_one` and `instRewardNetWelfare_gt_instPunishNetWelfare_of_le_half`: for $a = b \ge 1$ and $\delta > 0$ (and more generally whenever equilibrium cooperation exceeds $1/2$), institutional reward achieves strictly higher net social welfare than institutional punishment.
  - `tendsto_instRewardNetWelfare_atTop_of_gt_one`, `instRewardNetWelfare_one`, `tendsto_instRewardNetWelfare_atBot_of_lt_one`, and `tendsto_instPunishNetWelfare_atBot`: as $\delta \to +\infty$, institutional reward net welfare diverges to $+\infty$ when $a > 1$, equals the pure PD welfare when $a = 1$, and diverges to $-\infty$ when $0 < a < 1$, whereas institutional punishment net welfare diverges to $-\infty$ for every $b > 0$.
  - `exists_interior_global_max_instPunish`, `exists_interior_global_max_instPunish_benchmark_witness`, and `costMin_vs_welfareMax_misalignment`: `exists_interior_global_max_instPunish` proves the existence of an interior global welfare maximizer $\delta^* > 0$ at sub-maximal cooperation ($f_C(\delta^*) < 1$) for institutional punishment conditionally on $W(0) < W(\delta_0)$ for some $\delta_0 > 0$, `exists_interior_global_max_instPunish_benchmark_witness` supplies a concrete unconditional witness at $(N = 2, \mu = 1/1000, \beta = 2 \log 2, R = 3, S = 1, T = 4, P = 2, b = 10)$ rather than the Figure 2 parameter values $(N = 50, \mu = 0.001, \beta = 0.1, b = 3)$, and `costMin_vs_welfareMax_misalignment` proves that minimizing institutional cost for a target cooperation threshold selects the minimal feasible $\delta$, whereas maximizing net welfare for $a > 1$ drives $\delta \to +\infty$ (Figure S5).
