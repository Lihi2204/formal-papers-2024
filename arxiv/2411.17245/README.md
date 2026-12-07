# Smoothed Analysis of the $k$-Swap Neighborhood for Makespan Scheduling (`arXiv:2411.17245`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, observations, lemmas, corollaries, and the
main smoothed-analysis theorem of Lars Rohwedder, Ashkan Safari, and Tjark Vredeveld, *"Smoothed
Analysis of the k-Swap Neighborhood for Makespan Scheduling"* (`arXiv:2411.17245v1`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Smoothed Analysis of the k-Swap Neighborhood for Makespan Scheduling*
- **Author(s)**: Lars Rohwedder, Ashkan Safari, Tjark Vredeveld
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.17245v1 (`arXiv:2411.17245v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The scheduling model (`P || C_max`, $n$ jobs on $m$ identical parallel machines) is built directly
on the upstream carriers `Cslib.Algorithms.Lean.Scheduling.load` and
`Cslib.Algorithms.Lean.Scheduling.makespan` from
`CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines`. All declarations for this paper
live under `namespace Papers.arxiv_2411_17245` and are exported via
`Papers/arxiv_2411_17245.lean`:

- **`Papers/arxiv_2411_17245/Defs.lean`**: schedules, job sets $M_i$, subset loads $p(S)$,
  critical/non-critical machines, sorted machine loads $L_{\ell\min}$, $k$-swap and improving
  $k$-swap transitions, lexicographic decrease of `(makespan, numCritical)` and finite-length bound
  $T < m^n$, minimum load gap $\delta_{\min}$, the $(2n)^k$ pair-count bound, machine partition
  $(\gamma_l, \gamma_s)$, type-1/type-2 improving swaps, potential $\Phi$, and worst-case iteration
  count `maxKSwapSteps`.
- **`Papers/arxiv_2411_17245/TypeOne.lean`**: Lemma 3.1 (`sortedLoad_mono_of_type1`), sharpness
  witness (`exists_type1_sortedLoad_lt_of_mem_gammaS_prev`), Lemma 3.2 (`no_repeat_type1_swap`),
  and Corollary 3.3 (`type1_run_length_le`).
- **`Papers/arxiv_2411_17245/Potential.lean`**: Observation 3.4 (`potential_le_two_mul_m_mul_n`),
  Lemma 3.5 (`abs_sub_add_abs_add_le`), Observation 3.6 (`type2_gap_ge_deltaMin`), Lemma 3.7
  (`potential_decrease_of_type2`), Corollary 3.8 (`type2_count_le`), and Corollary 3.9
  (`improving_seq_length_le`, `maxKSwapSteps_le_div_deltaMin`).
- **`Papers/arxiv_2411_17245/Smoothed.lean`**: Borel measurability of $\delta_{\min}$ and
  `maxKSwapSteps`, deferred-decision anti-concentration and Lemma 3.10 (`prob_deltaMin_le_ennreal`,
  `prob_deltaMin_le`), tail-sum identity and Theorem 3.11 (`expected_maxKSwapSteps_le`,
  `expected_iterations_le`), and joint non-vacuity witness (`smoothed_hypotheses_nonvacuous`).

## Formalized Results

Every compiled mathematical claim in `main.tex` (`arXiv:2411.17245v1`) is formalized 1:1:

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2411_17245`) | Statement summary |
| :--- | :--- | :--- |
| Lemma 3.1 (`lem:llminMonotone`, L1140–1143) | `sortedLoad_mono_of_type1` | Under a type-1 swap, $L_{\ell\min}(t) \le L_{\ell\min}(t+1)$ for all $\ell < \lvert\gamma_s(t+1)\rvert$ |
| Lemma 3.2 (`lem:fixTwojobs2`, L1153–1156) | `no_repeat_type1_swap` | A pair $(A, B)$ cannot be swapped again between a critical and an $\ell$-min machine within a consecutive type-1 run |
| Corollary 3.3 (`cor:type1and2`, L1177–1180) | `type1_run_length_le` | At most $m \cdot (2n)^k$ consecutive type-1 improving $k$-swaps occur |
| Observation 3.4 (`obs:phiUpperBound`, L1186–1189) | `potential_le_two_mul_m_mul_n` | $\Phi(\sigma) \le 2 m n$ whenever $p_j \in [0, 1]$ |
| Lemma 3.5 (`lem:graterThanZeroInequality`, L1193–1196) | `abs_sub_add_abs_add_le` | For $0 < c < a - b$, $\lvert a - c \rvert + \lvert b + c \rvert \le \lvert a \rvert + \lvert b \rvert$ |
| Observation 3.6 (`obs:deltaMinDecrease`, L1209–1212) | `type2_gap_ge_deltaMin` | $(L_i - L_{i'}) - (p(A) - p(B)) \ge \delta_{\min}$ for a type-2 improving $k$-swap |
| Lemma 3.7 (`lem:PhiLowerBound`, L1228–1232) | `potential_decrease_of_type2` | $\Phi(t) - \Phi(t+1) \ge 4\delta_{\min}$ for every type-2 improving $k$-swap |
| Corollary 3.8 (`cor:type3`, L1260–1263) | `type2_count_le` | Number of type-2 improving $k$-swaps is at most $m n / (2\delta_{\min})$ |
| Corollary 3.9 (`cor:totalkSwap`, L1267–1270) | `improving_seq_length_le`, `maxKSwapSteps_le_div_deltaMin` | Total improving $k$-swap iterations is at most $2^{k+1} m^2 n^{k+1} / \delta_{\min}$ |
| Lemma 3.10 (`lem:deltaMinProb2`, L1274–1277) | `prob_deltaMin_le_ennreal`, `prob_deltaMin_le` | $\mathbb{P}(\delta_{\min} \le \alpha) \le 2^{k+1} n^k \alpha \phi$ for all $\alpha \ge 0$ |
| Theorem 3.11 (`thm:expected2Swap`, L1307–1313) | `expected_maxKSwapSteps_le`, `expected_iterations_le` | $\mathbb{E}[T] \le 3 \cdot 4^{k+1} m^2 n^{2k+2} \log m \cdot \phi$ |

## Formalization Notes

1. **Scope of $\gamma_s$ in Lemma 3.1 (`lem:llminMonotone`, `main.tex:1140–1143`, `arXiv:2411.17245v1`)**:
   The statement of Lemma 3.1 refers to "all the $\ell$min-load machines in the set $\gamma_s$"
   without explicitly indexing $\gamma_s$ by $t$ versus $t+1$. Because $\lvert\gamma_s\rvert$ can
   strictly decrease in a type-1 step, the inequality $L_{\ell\min}(t+1) \ge L_{\ell\min}(t)$ holds
   unconditionally for all ranks remaining in $\gamma_s(t+1)$ (`ℓ.val < (gammaS k p σ').card`,
   proved in `Papers.arxiv_2411_17245.sortedLoad_mono_of_type1`), which is the exact range needed
   in Lemma 3.2 and all downstream results. For a rank $\ell$ that belongs to $\gamma_s(t)$ before
   the swap but moves into $\gamma_l(t+1)$ after the swap, $L_{\ell\min}$ can strictly decrease:
   `Papers.arxiv_2411_17245.exists_type1_sortedLoad_lt_of_mem_gammaS_prev` gives a concrete
   4-machine, 5-job, 1-swap witness with processing times
   $p = (0.1, 0.5, 0.75, 0.6, 0.4) \in (0, 1]^5$ and $\delta_{\min} = 0.1 > 0$ where
   $L_{3\min}(t) = 0.75$ (in $\gamma_s(t)$) drops to $L_{3\min}(t+1) = 0.70$ (in $\gamma_l(t+1)$).

2. **Range of $\alpha$ in Lemma 3.10 (`lem:deltaMinProb2`, `main.tex:1274–1281`)**:
   Lemma 3.10 is proved in `prob_deltaMin_le` for all $\alpha \ge 0$ (and in
   `prob_deltaMin_le_ennreal` for all $\alpha \in \mathbb{R}$), strictly generalizing the stated
   range $\alpha \in (0, k]$. This broader range is directly invoked in the proof of Theorem 3.11
   when $\alpha = 2^{k+1} m^2 n^{k+1} / t$ exceeds $k$. Note also that in the proof prose on
   `main.tex:1279`, the deferred-decision bound for a single pair $(A, B)$ is an upper bound
   $\mathbb{P}(\lvert p(A) - p(B) \rvert \le \alpha) \le 2\alpha\phi$ (rather than an equality),
   matching the inequality stated in Lemma 3.10.

3. **Explicit non-asymptotic constants and random-variable convention**:
   Corollaries 3.3, 3.8, and 3.9 and Theorem 3.11 are formalized with explicit constants depending
   only on $k$ ($m (2n)^k$, $m n / (2\delta_{\min})$, $2^{k+1} m^2 n^{k+1} / \delta_{\min}$, and
   $3 \cdot 4^{k+1} m^2 n^{2k+2} \log m \cdot \phi$), matching the paper's $O(\cdot)$ bounds for
   constant $k$. Theorem 3.11 is proved both for the worst-case iteration count `maxKSwapSteps`
   over all initial schedules and improving pivot rules (`expected_maxKSwapSteps_le`) and for any
   measurable random variable `T : Ω → ℕ` witnessed a.s. by an improving $k$-swap sequence
   (`expected_iterations_le`). Joint satisfiability of all hypotheses on a non-degenerate instance
   with a strictly positive improving $k$-swap trajectory is verified in
   `smoothed_hypotheses_nonvacuous`.
