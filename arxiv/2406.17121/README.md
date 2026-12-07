# Competitive Policies for Online Collateral Maintenance

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Competitive Policies for Online Collateral Maintenance*
- **Author(s)**: Ghada Almashaqbeh, Sixia Chen, Alexander Russell
- **Copyright**: Copyright © 2024 Ghada Almashaqbeh, Sixia Chen, Alexander Russell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17121 (`arXiv:2406.17121v2`, v1)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, theorems, corollaries, lemmas, remarks, optimization
derivations, and counterexamples in the source preprint (`arXiv:2406.17121`, `main.tex`)
in Lean 4 under `namespace Papers.arxiv_2406_17121`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three statements in the source preprint omit domain or parity hypotheses that are implicit in their
proofs (Theorem 5 requires even $k$, Theorem 6 requires $\tau/(pC) < \eta < 1 - T/C$, and Theorem 7
requires $\tau/(pC) < 1 - T/C$); each is proved in full under the sharp repaired hypotheses and
accompanied by compiling counterexamples under all standing assumptions (see
[Formalization Notes](#formalization-notes) below).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2406_17121.Defs` | Discrete $k$-wallet ($\mathrm{Disc}^{C,k}_T$) and general ($\mathrm{Gen}^C_T$, $\mathrm{Gen}^{C;\tau}_{T;p}$) models, conservation laws, offline optima, and competitiveness (Definitions 1–3) |
| `Papers.arxiv_2406_17121.Embedding` | Embedding of discrete schedules into the general model (`discOpt_le_genOpt`) and discrete flush/profit bounds |
| `Papers.arxiv_2406_17121.FlushAll` | `FlushAll` ($\mathrm{FA}$), Theorem 1, Theorem 4, Remark 2 Part 1, and $\mathrm{FA}$ profit-margin bound |
| `Papers.arxiv_2406_17121.GroupRoundRobin` | Unified $d$-wallet-per-group round-robin engine (`groupRRAlg`), discard witness, activation-interval invariants, and flush counting |
| `Papers.arxiv_2406_17121.FlushWhenFull` | `FlushWhenFull` ($\mathrm{FWF}$), Theorem 2, Corollary 1, optimal wallet number $k^*$, $\mathrm{FWF}$ profit-margin bound, and `FlushTwoWhenFull` ($\mathrm{FTWF}$) for Theorem 5 |
| `Papers.arxiv_2406_17121.LowerBounds` | Theorem 3 (no deterministic 1-wallet competitive policy at $r = 1$) and Remark 2 Part 2 (randomized 1-wallet 4-competitive policy) |
| `Papers.arxiv_2406_17121.Counterexamples` | $\mathrm{FWF}$ unboundedness at $r = 1$ (`main.tex:804`) and odd-$k$ counterexamples for Theorem 5 |
| `Papers.arxiv_2406_17121.GeneralThreshold` | Threshold policy $\mathcal{A}_\eta$, Lemma 1, Theorem 6, optimal $\eta^*$ and Theorem 7, plus boundary counterexamples for Theorems 6–7 |

## Main Results

All declarations below reside in `namespace Papers.arxiv_2406_17121`.

| Paper Reference (`main.tex`) | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 1 (`427-437`) | Discrete $k$-wallet model $\mathrm{Disc}^{C,k}_T$ and $\alpha$-competitiveness | `DiscAction`, `DiscSchedule`, `DiscState`, `ValidDiscSchedule`, `discValue`, `discOpt`, `OnlineDiscAlg`, `IsDiscCompetitive` |
| Definition 2 (`476-486`) | General collateral model $\mathrm{Gen}^C_T$ and $\alpha$-competitiveness | `GenSchedule`, `ValidGenSchedule`, `genValue`, `genOpt`, `OnlineGenAlg`, `IsGenCompetitive` |
| Definition 3 (`504-520`) | Flush-cost model $\mathrm{Gen}^{C;\tau}_{T;p}$ and coincidence at $p=1, \tau=0$ | `genFlushes`, `genProfit`, `genProfitOpt`, `IsGenProfitCompetitive`, `genProfitOpt_one_zero_eq_genOpt` |
| Theorem 1 (`571-575`) | $\mathrm{FA}$ is $(2 - r)/(1 - r)$-competitive in $\mathrm{Disc}^{C,k}_T$ (and $\mathrm{Gen}^C_T$) | `flushAllAlg`, `flushAll_competitive`, `flushAll_competitive_general` |
| Theorem 2 (`638-642`) | $\mathrm{FWF}$ is $(k + 1)/(k(1 - r))$-competitive in $\mathrm{Disc}^{C,k}_T$ ($k > 1$, $r < 1$) | `flushWhenFullAlg`, `flushWhenFull_competitive` |
| Section 3.3 (`705-720`) | Optimal wallet number $k^* = \sqrt{1 + C/T} - 1$ and $\sqrt{C/T}$ ratio | `fwfRatio`, `hasDerivAt_fwfRatio_optimal`, `fwfRatio_optimal_min`, `fwfRatio_sqrt_eq` |
| Section 3.4 (`722-730`) | Profit-margin / flush-cost bounds for $\mathrm{FWF}$ and $\mathrm{FA}$ | `flushWhenFull_profit_competitive`, `flushAll_profit_competitive` |
| Theorem 3 (`740-760`) | No deterministic 1-wallet algorithm is competitive when $r = 1$ | `no_competitive_det_one_wallet` |
| Remark 2 (`762-784`) | 2-wallet $\mathrm{FA}$ is 2-competitive and randomized 1-wallet simulation is 4-competitive vs. 1-wallet $\mathrm{OPT}$ at $r = 1$ | `flushAll_two_wallet_two_competitive`, `randOneWalletSchedule`, `randOneWalletSchedule_valid`, `randOneWalletExpectedValue_eq_half`, `randOneWallet_four_competitive` |
| Theorem 4 (`786-801`) | $\mathrm{FA}$ is 3-competitive for $k > 1$ when $r = 1$ (and $r \le 1$) | `flushAll_extreme_competitive`, `flushAll_extreme_competitive_general` |
| Section 3.5 prose (`804`) | $\mathrm{FWF}$ is not $\alpha$-competitive for any $\alpha$ when $r = 1$ | `flushWhenFull_extreme_not_competitive` |
| Theorem 5 (`807-816`) | $\mathrm{FTWF}$ is $2(k+1)/k$-competitive at $r = 1$ for even $k > 1$ (plus odd-$k$ counterexamples) | `flushTwoWhenFullAlg`, `flushTwoWhenFull_extreme_competitive`, `flushTwoWhenFull_extreme_competitive_general`, `ftwf_odd_drop_not_competitive`, `ftwf_odd_triple_not_competitive` |
| Corollary 1 (`840-846`) | $\mathrm{FWF}$ is $(k+1)/(k(1-r))$-competitive against general $\mathrm{OPT}[\mathrm{Gen}^C_T]$ | `flushWhenFull_competitive_general` |
| Lemma 1 (`893-896`) | $\mathrm{OPT}[\mathrm{Gen}^C_T] \le \frac{C}{C - \eta C - T} \mathcal{A}_\eta[\mathrm{Gen}^C_T]$ | `thresholdAlg`, `thresholdSchedule_flushAmt_eq_of_le`, `thresholdAlg_value_bound`, `thresholdAlg_competitive` |
| Theorem 6 (`958-965`) | $\mathcal{A}_\eta$ is $\frac{1}{1-\eta-T/C}\cdot\frac{p/\tau - 1/C}{p/\tau - 1/(\eta C)}$-competitive in $\mathrm{Gen}^{C;\tau}_{T;p}$ for $\beta < \eta < 1 - T/C$ (plus boundary counterexamples) | `etaRatio`, `etaRatio_eq_beta_form`, `thresholdAlg_profit_competitive`, `thresholdAlg_not_profit_competitive_at_beta`, `thresholdAlg_not_profit_competitive_of_gt_one_sub` |
| Theorem 7 (`999-1017`) | Optimal $\eta^* = \sqrt{\beta(1 - T/C)}$ achieves $\frac{1-\beta}{(\sqrt{1-T/C} - \sqrt{\beta})^2}$ for $\beta < 1 - T/C$ (plus boundary counterexample) | `optimalEta`, `optimalEta_mem_Ioo`, `hasDerivAt_etaRatio_optimal`, `etaRatio_optimal_min`, `etaRatio_optimal_eq`, `thresholdAlg_optimal_eta_competitive`, `thresholdAlg_optimal_eta_not_competitive` |

## Formalization Notes

1. **Theorem 5 (`theorem: FTWF in extreme case`, `main.tex:807-816`, `arXiv:2406.17121`) — parity condition `Even k`:**
   Theorem 5 states that for $k > 1$ and $r = 1$, $\mathrm{FTWF}$ is $2(k+1)/k$-competitive, with its proof partitioning the $k$ wallets into $k/2$ consecutive pairs. When $k$ is even (`1 < k`, `Even k`), we prove the exact $2(k+1)/k$ bound against both $\mathrm{Disc}^{C,k}_T$ (`Papers.arxiv_2406_17121.flushTwoWhenFull_extreme_competitive`) and $\mathrm{Gen}^C_T$ (`Papers.arxiv_2406_17121.flushTwoWhenFull_extreme_competitive_general`). For odd $k = 3$ ($C = 3$, $T = 1$, $F = 2$, $r = 1$), neither natural odd-$k$ reading meets the $2(3+1)/3 = 8/3$ bound:
   - Pairing wallets $0, 1$ and leaving wallet $2$ unused (`Papers.arxiv_2406_17121.ftwfOddDropAlg`) achieves asymptotic ratio $16/5 > 8/3$ on repeats of $[1/4, 1, 1, 1, 1, 0, 0]$ (`Papers.arxiv_2406_17121.ftwf_odd_drop_not_competitive`).
   - Grouping all $3$ wallets into one triple (`Papers.arxiv_2406_17121.flushAllAlg 3 3 _ 1 2`) achieves asymptotic ratio $31/11 > 8/3$ on repeats of $[11/20, 11/20, 11/20, 1, 1, 1, 0, 0]$ (`Papers.arxiv_2406_17121.ftwf_odd_triple_not_competitive`).

2. **Theorem 6 (`main.tex:958-965`, `arXiv:2406.17121`) — threshold domain $\beta < \eta < 1 - T/C$:**
   Theorem 6 states the competitive ratio $\frac{1}{1 - \eta - T/C} \cdot \frac{p/\tau - 1/C}{p/\tau - 1/(\eta C)}$ for any $\eta \in (0, 1]$. For both denominators to be positive and for $\mathcal{A}_\eta$ to make positive net profit per flush and positive progress per flush window, the threshold must satisfy $\tau / (p C) < \eta < 1 - T / C$ (where $\beta = \tau / (p C)$). Under these sharp inequalities, `Papers.arxiv_2406_17121.thresholdAlg_profit_competitive` proves the exact competitive bound (for any $p > 0$, generalizing $p \in (0, 1)$). Both endpoints outside this interval fail under all standing paper assumptions ($p \in (0, 1)$, $\tau > 0$, $T/C \le \eta \le 1$):
   - At $\eta = \beta$ ($C = 1$, $T = 1/10$, $F = 0$, $p = 1/2$, $\tau = 2/5$, $\eta = 4/5 < 9/10 = 1 - T/C$), $\mathcal{A}_\eta$ earns profit in $[0, 2/5]$ on every valid sequence while $\mathrm{OPT}$ earns unbounded profit, refuting $\alpha$-profit-competitiveness for every $\alpha \in \mathbb{R}$ (`Papers.arxiv_2406_17121.thresholdAlg_not_profit_competitive_at_beta`).
   - When $\eta > 1 - T/C$ ($C = 1$, $T = 2/5$, $F = 0$, $p = 1/2$, $\tau = 1/10$, $\eta = 7/10 > 3/5 = 1 - T/C$, with $\beta = 1/5 < \eta$), $\mathcal{A}_\eta$ deadlocks after $[7/20, 3/10]$ with constant profit $13/40$ while $\mathrm{OPT}$ earns unbounded profit, refuting $\alpha$-profit-competitiveness for every $\alpha \in \mathbb{R}$ (`Papers.arxiv_2406_17121.thresholdAlg_not_profit_competitive_of_gt_one_sub`).

3. **Theorem 7 (`theorem: eta alg competitive ratio`, `main.tex:1011-1017`, `arXiv:2406.17121`) — regime $\beta < 1 - T/C$:**
   Theorem 7 instantiates Theorem 6 at $\eta^* = \sqrt{\beta (1 - T/C)}$; for $\eta^*$ to lie in $(\beta, 1 - T/C)$, the parameters must satisfy $\beta = \tau / (p C) < 1 - T/C$. Under this condition, we prove first-order and global optimality of $\eta^*$ and the stated competitive ratio (`Papers.arxiv_2406_17121.thresholdAlg_optimal_eta_competitive`). When $1 - T/C < \beta < 1$ ($C = 1$, $T = 3/5$, $F = 0$, $p = 1/2$, $\tau = 9/20$, where $p C > \tau$ and $\eta^* = 3/5 = T/C \in [T/C, 1]$), $\mathcal{A}_{\eta^*}$ earns profit at most $9/20$ on every valid sequence while $\mathrm{OPT}$ earns unbounded profit, refuting the stated positive ratio (`Papers.arxiv_2406_17121.thresholdAlg_optimal_eta_not_competitive`).

4. **Threshold policy $\mathcal{A}_\eta$ when $\eta < T/C$ (`main.tex:876-886`, `1009`):**
   On the paper's threshold domain $T/C \le \eta \le 1$, `thresholdSchedule` flushes literally $\eta C$ whenever post-settlement committed collateral $R'$ reaches $\eta C$ (`Papers.arxiv_2406_17121.thresholdSchedule_flushAmt_eq_of_le`). To also cover the small-$\beta$ regime $\beta \to 0$ considered in Theorem 7 (where $\eta^* = \sqrt{\beta(1 - T/C)}$ can fall below $T/C$), `thresholdSchedule` flushes $\lfloor R' / (\eta C) \rfloor \cdot \eta C$ in a single flush operation, preserving $R < \eta C$ and at least $\eta C$ flushed per flush while coinciding identically with single $\eta C$ flushes whenever $T \le \eta C$.
