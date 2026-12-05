# Formalization of *Erlang Model for Multi-type Data Flow* (`arXiv:2411.00792v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`black.tex`, `arXiv:2411.00792v1`) during formalization in Lean 4, together with the corrected formulations formalized in `Papers/arxiv-2411.00792/` and compiling counterexample theorems in `Papers/arxiv-2411.00792/Preallocation.lean`.

### 1. Duplicate Binomial Factor in the Delay Age-Decomposition Formula (Eq. (8))

- **Source location**: Section 2.3 (`black.tex`, lines 254–260, Eq. (8)).
- **Note**: In decomposing the $k$ active users at time $t$ into $l$ newly arrived users of age $0$ and $k - l$ continuing users of positive ages in $[T] \setminus \{0\}$, the source writes
  $$\sum_{l=0}^k \mathbb{P}(I(t)=l)\mathbb{P}\!\left(\sum_{i=t-T}^{t-1} I(i)=k-l\right) C_k^l \sum_{\vec{t}\in([T]\setminus\{0\})^{k-l}} \frac{1}{T^{k-l}} \mathbb{P}\!\left(S(t,(0^l, t_1,\dots,t_{k-l})) > \frac{C}{\alpha}\right)$$
  and simplifies the prefactor to $C_k^l e^{-\lambda N(T+1)} \frac{(\lambda N)^k}{l!(k-l)!}$. Because $\mathbb{P}(I(t)=l)\mathbb{P}\!\left(\sum_{i=t-T}^{t-1} I(i)=k-l\right) = e^{-\lambda N(T+1)}\frac{(\lambda N)^k T^{k-l}}{l!(k-l)!}$ already incorporates $\binom{k}{l} = \frac{k!}{l!(k-l)!}$, multiplying by an additional $C_k^l$ overcounts the $k$-user configurations by $\binom{k}{l}$.
- **Counterexample (`Papers.arxiv_2411_00792.erratum_delay1_extra_binomial_counterexample`)**: Taking $T = 1$, $\lambda = 1$, and $N = 1$, the $k = 2$ summand with the extra factor $C_2^l$ sums over $l \in \{0, 1, 2\}$ to $e^{-2}\bigl(\frac{1^2}{2!} + \frac{2^2}{1!1!} + \frac{1^2}{2!}\bigr) = 3 e^{-2}$, whereas $\mathbb{P}(|A(t)| = 2) = \frac{(2\lambda N)^2}{2!}e^{-2\lambda N} = 2 e^{-2}$ (and summing over all $k \ge 1$ when $C = 0$ exceeds $1$).
- **Formalization**: `Papers.arxiv_2411_00792.delayAgeSplitSeries` and `Papers.arxiv_2411_00792.delayBlockingSeries_eq_ageSplitSeries` omit the duplicate $C_k^l$ factor, using the exact weight $e^{-\lambda N(T+1)}\frac{(\lambda N)^k}{l!(k-l)!}$.

### 2. Extraneous Step-Size Multiplier in the Stationary Class Load (Eq. (18), Theorem 3.1)

- **Source location**: Section 3.2 (`black.tex`, lines 454, 469, and 474–477, Eq. (18)).
- **Note**: For a discrete-time $\mathrm{MDF}(\lambda, p, t_s)$ system with Poisson arrivals of mean $\lambda N t_s$ per step and geometric survival probability $p \in (0, 1)$, summing thinned cohorts across all ages $r \ge 0$ yields independent class-$k$ active counts $P_k \sim \mathrm{Poi}\!\left(\frac{\lambda N t_s a_k}{1 - p}\right)$. The source instead writes $P^2_k \sim \mathrm{Poi}\!\left(\lambda t_s a_k N (1 - p t_s / \ln p)\right)$ in Eq. (18) (arising from an extra $t_s$ factor in $\hat{S}_c$ on line 454). Under the scaling $\lim_{t_s \to 0} (-\ln p / t_s) = \mu > 0$, the expression $\lambda t_s a_k N (1 - p t_s / \ln p)$ converges to $0$ rather than the continuous-time Erlang Multirate Loss Model load $\lambda N a_k / \mu$.
- **Counterexample (`Papers.arxiv_2411_00792.erratum_tt1_extraneous_ts_factor_counterexample`)**: Setting $p(t_s) = e^{-\mu t_s}$ with $\lambda, N, a_k, \mu > 0$, one has $\lambda N t_s a_k (1 - p(t_s) t_s / \ln p(t_s)) = \lambda N a_k (t_s + \mu^{-1} t_s e^{-\mu t_s}) \to 0 \ne \lambda N a_k / \mu$ as $t_s \to 0^+$.
- **Formalization**: `Papers.arxiv_2411_00792.MDFSystem.stationaryClassLoad` uses the exact geometric-cohort load $\frac{\lambda N t_s a_k}{1 - p}$, which satisfies `hasSum_geometricCohortRate` and converges to $\frac{\lambda N a_k}{\mu}$ by `tendsto_stationaryClassLoad_of_tendsto_neg_log_div`.

### 3. Upper Truncation Boundary in the Infinite-Population EMLM Limit (Eqs. (13) and (20), Theorem 3.2)

- **Source location**: Section 3.1 (`black.tex`, lines 328–335, Eqs. (13) and (14)) and Section 3.3 (`black.tex`, lines 508–514, Eq. (20)).
- **Note**: Under Poisson arrivals with aggregate rate $\lambda N$, the continuous-time EMLM stationary demand $S_{\mathrm{EMLM}} = \sum_{k=1}^K b_k M_k$ ($M_k \sim \mathrm{Poi}(\lambda N a_k / \mu)$) is supported on the entire additive submonoid $\mathbb{N}^K \cdot \{b_1, \dots, b_K\}$ with positive tail mass above $N \max_k \{b_k\}$. Normalizing $q(j)$ on $\{j \le N \max_k \{b_k\}\}$ as in Eq. (13) introduces a finite-capacity truncation residual relative to $\lim_{t_s \to 0^+} \mathbb{P}(S_{\lambda, p, t_s} > C/\alpha) = \mathbb{P}(S_{\mathrm{EMLM}} > C/\alpha)$.
- **Counterexample (`Papers.arxiv_2411_00792.erratum_t1_truncation_tail_counterexample`)**: For $K = 1$, $N = 1$, $b_1 = 1$, $a_1 = 1$, $\lambda = 1$, $\mu = 1$, $C = 1$, and $\alpha = 1$, the truncated sum over $1 < j \le 1$ equals $0$, whereas $\lim_{t_s \to 0^+} \mathbb{P}(S_{\lambda, p, t_s} > 1) = 1 - 2e^{-1} > 0$.
- **Formalization**: `Papers.arxiv_2411_00792.tendsto_blockingProb_emlmBlockingProb` proves convergence to the untruncated Kaufman–Roberts blocking probability `MDFSystem.emlmBlockingProb`, while `Papers.arxiv_2411_00792.blockingProb_sub_emlmTruncBlockingProb_le` explicitly bounds the discrepancy against the finite-capacity truncated formula `MDFSystem.emlmTruncBlockingProb` used in Algorithm 1.

### 4. Minor Typographical Note in Section 4.2 (`black.tex`, line 662)

- In the numerical example distribution $X_1$, the printed probability vector $(0.45, 0.35, 0.15, 0.5)$ sums to $1.45$ rather than $1$ (`Papers.arxiv_2411_00792.toyExampleSystem1_weights_sum_ne_one`), whereas the companion example $X_2$ with weights $(0.15, 0.1, 0.3, 0.25, 0.15, 0.05)$ sums to $1$ and is formalized in `Papers.arxiv_2411_00792.toyExampleSystem2`.

### 5. Modeling and Convergence Formulations in Theorem 3.1

- **Direct stationary law definition**: `MDFSystem.stationaryTotalLaw` is defined directly as a geometric-cohort weighted Poisson sum (`weightedPoissonSumLaw` with class loads $\lambda N t_s a_k / (1 - p)$, justified by `hasSum_geometricCohortRate`) rather than via discrete-time Markov chain ergodicity.
- **Setwise distributional convergence**: Theorem 3.1 (`tendsto_stationaryTotalLaw_real_singleton` and `tendsto_stationaryTotalLaw_event`) establishes pointwise PMF convergence and setwise distributional convergence for arbitrary events $E \subseteq \mathbb{N}$ as $-\ln p(t_s) / t_s \to \mu$, rather than almost-sure convergence of uncoupled random variables in Eq. (19) (while `discretization_error_mean_tendsto_zero` and `discretization_error_eq_zero_of_no_jumps` capture the coupling error bound from Eq. (16)).
- **Community arrival rate**: `MDFSystem.stepArrivalRate` uses $\lambda N t_s$, matching Sections 2 and 3.2 (where Definition 3.1 in `black.tex`, line 293, writes $\lambda t_s$ omitting $N$).

## Source & Attribution

- **Title**: *Erlang Model for Multi-type Data Flow*
- **Author(s)**: Liuquan Yao, Pei Yang, Zhichao Liu, Wenyan Li, Jianghua Liu, Zhi-Ming Ma
- **Copyright**: Copyright © 2024 Liuquan Yao, Pei Yang, Zhichao Liu, Wenyan Li, Jianghua Liu, Zhi-Ming Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00792 (`arXiv:2411.00792v1`); arXiv cs.NI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, blocking probability formulas, discrete-skeleton convergence theorems, and resource pre-allocation algorithm of Yao, Yang, Liu, Li, Liu, and Ma (*Erlang Model for Multi-type Data Flow*, `arXiv:2411.00792v1`, compiled source `black.tex` through `\end{document}`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations are scoped inside `namespace Papers.arxiv_2411_00792` and built on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability distributions, including the general Kaufman–Roberts multirate Erlang loss recursion added in `PaperLib.Probability.Queueing.KaufmanRoberts`. Empirical Monte-Carlo simulation curves in Section 4.2 (Figure 1) are numerical plot outputs rather than theorem statements; the Section 4.2 parameter configuration and Algorithm 1 are formalized directly.

## Module Structure

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2411.00792.lean` | Barrel export | Re-exports all modules of `Papers.arxiv_2411_00792`. |
| `Papers/arxiv-2411.00792/Defs.lean` | Sections 2 & 3 | Poisson arrival PMFs, age-indexed demand laws `AgeDemandLaw`, non-tolerance and tolerance overload predicates, Lindley-type delay recursion `delayBacklogIter`, proportional user carryover `delayUserUpdate`, and `MDFSystem`. |
| `Papers/arxiv-2411.00792/TimeDependent.lean` | Section 2 | Active user Poisson superposition, non-tolerance and tolerance blocking series (Eqs. (3)–(5)), proportional carryover aggregation (Eq. (6)), corrected age-0/positive-age decomposition (Eq. (8)), and Chapman–Kolmogorov delay transition recursion (Eq. (9)). |
| `Papers/arxiv-2411.00792/ErlangMDF.lean` | Section 3 | EMLM Kaufman–Roberts characterization (Eqs. (12)–(14)), stationary geometric-cohort distribution and discrete-skeleton convergence (Theorem 3.1), invariance under time-varying identically distributed demands (Corollary 3.1), and blocking probability convergence (Theorem 3.2). |
| `Papers/arxiv-2411.00792/Preallocation.lean` | Section 4 & Formalization notes | Resource pre-allocation algorithm (Algorithm 1) with termination, feasibility, and global minimality theorems, Section 4.2 parameter instance `toyExampleSystem2`, and compiling counterexamples for `## Formalization Notes`. |
