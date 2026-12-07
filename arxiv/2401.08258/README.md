# Formalization of *Time, Simultaneity, and Causality in Wireless Networks with Sensing and Communications*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Time, Simultaneity, and Causality in Wireless Networks with Sensing and Communications*
- **Author(s)**: Petar Popovski
- **Copyright**: Copyright © 2024 Petar Popovski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.08258 (`arXiv:2401.08258v2`); arXiv cs.NI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Non-Vacuity

This repository entry formalizes all formalizable mathematical definitions, characterizations,
probability identities, ordering bounds, discrete two-rate combinatorics, latency requirements,
exponential-tail lower bounds, and source-discrepancy repairs of Petar Popovski, *"Time,
Simultaneity, and Causality in Wireless Networks with Sensing and Communications"*
(`arXiv:2401.08258v2`), from compiled Sections 2–6.1 and Appendices A–D of
`TimeSensingDigital_v4arxiv.tex` (plus `acronyms.tex`, stopping at
`\end{document}`).

- **Mathematical scope**: Sections 1 (motivation and relativistic light-cone examples), 6.2 (5G NR
  ISAC time-multiplexed slot/beam architectural discussion), 7 (multisensory perception discussion and
  future avenues), and 8 (conclusions) consist of conceptual system-architecture prose rather than
  mathematical theorems.
- **Non-vacuity**: `intendedDomain_twi_and_exponential_witness` and
  `intendedDomain_pairwise_exp_and_latency_witness` instantiate the hypotheses of the zero-window
  chain bound, the TWI Hölder bound (including all-pairs and supremum forms), the $N$-input
  simultaneity violation integral formula, the i.i.d. $N$-chain pairwise bound, the unsynchronized
  TWI crossing expectation upper bound, and the pairwise exponential-tail lower/upper bounds
  jointly on the continuous product space `(Fin 3 → ℝ) × ℝ` with independent rate-2 exponential
  transmission times and a `Uniform(0, 1]` TWI offset.

All declarations reside inside `namespace Papers.arxiv_2401_08258` and are built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (including `TauCeti.Probability.uniformMeasure`,
`AddCircle` Haar equivalence, `expMeasure`, and `Monotone.covariance_nonpos_of_antitone`).

## Formalization Notes

All five items below concern compiled text (before `\end{document}`) in `arXiv:2401.08258v2`,
file `TimeSensingDigital_v4arxiv.tex`, and are paired with explicit
compiling counterexamples and repaired statements in
[`ErrataCounterexamples.lean`](Papers/arxiv_2401_08258/ErrataCounterexamples.lean) and the main modules:

1. **Section IV-B, eq. (31) (`TimeSensingDigital_v4arxiv.tex:577–579`) — Cumulative vs. per-hop recurrence**:
   With cumulative reception times $t_i = T_i + \sum_{j=1}^{i-1} \tau_j$ (eq. (27)), eq. (31)
   writes $I_{k,k+1} = 1 \iff t_k \le \tau_k + t_{k+1}$, whereas $t_k \le t_{k+1}$ simplifies to
   $T_k \le \tau_k + T_{k+1}$ (adding $\tau_k$ to $t_{k+1}$ yields $T_k \le 2\tau_k + T_{k+1}$).
   `Papers.arxiv_2401_08258.erratum_eq31_counterexample` constructs positive transmission and
   action times where `chainArrivalTime T τ 0 ≤ τ 0 + chainArrivalTime T τ 1` holds while
   `chainArrivalTime T τ 0 ≤ chainArrivalTime T τ 1` fails, and
   `Papers.arxiv_2401_08258.chainArrivalTime_le_succ_iff` (recalled as
   `Papers.arxiv_2401_08258.erratum_eq31_repaired`) establishes the repaired equivalence
   `chainArrivalTime T τ k ≤ chainArrivalTime T τ (k + 1) ↔ T k ≤ τ k + T (k + 1)` used in
   `Papers.arxiv_2401_08258.theorem1_zeroWindow_chain_bound`.

2. **Appendix B, eq. (42) (`TimeSensingDigital_v4arxiv.tex:1024–1029`) & Section IV-C (`TimeSensingDigital_v4arxiv.tex:613`) — Markov conditional independence**:
   In the proof of Theorem 1, eq. (42) asserts $\Pr[I_{k,k+1}=1 \mid \prod_{l=1}^{k-1} I_{l,l+1}=1] =
   \Pr[I_{k,k+1}=1 \mid I_{k-1,k}=1]$. Because adjacent pairs share variables $t_l$, conditioning
   on earlier pairs shifts $t_k$ stochastically upward for $k \ge 3$ (Theorem 1 itself remains
   true). `Papers.arxiv_2401_08258.erratum_appendixB_markov_counterexample` exhibits four i.i.d.
   `Uniform(0, 1]` random variables on `Fin 4 → ℝ` with conditional probabilities `1 / 4 ≠ 1 / 3`
   (while confirming `1 / 4 ≤ 1 / 2`). `Papers.arxiv_2401_08258.theorem1_zeroWindow_prod_bound`
   proves Theorem 1 unconditionally by induction via Fubini's theorem and Chebyshev's
   monotone/antitone covariance inequality (`Monotone.covariance_nonpos_of_antitone`).

3. **Section VI-A, eq. (34) (`TimeSensingDigital_v4arxiv.tex:684–688`) — Unclamped window-crossing probability**:
   For an unsynchronized uniform TWI offset $\omega \sim \mathrm{Unif}[0, W)$ independent of $T \ge 0$,
   eq. (34) writes $\Pr[T > W] = \int_0^\infty \frac{t}{W} p(t)\,\mathrm{d}t = \frac{\mathbb{E}[T]}{W}$.
   The crossing event is $\omega + T > W$, and for $t > W$ the conditional crossing probability
   saturates at $1$, so the conditional probability is $\min\{1, t / W\}$ and $\mathbb{E}[T] / W$
   can exceed $1$. `Papers.arxiv_2401_08258.erratum_eq34_unclamped_counterexample` (`T ~ Uniform(1, 2]`,
   `W = 1`, giving `Pr[1 < ω + T] = 1 ≠ 3 / 2 = E[T] / 1`) and
   `Papers.arxiv_2401_08258.erratum_eq34_exponential_counterexample` (`T ~ Exp(1)`, `W = 1`, giving
   `Pr[1 < T] = exp (-1) ≠ 1 = E[T] / 1` and `Pr[1 < ω + T] < 1 = E[T] / 1`) witness the
   discrepancy, while `Papers.arxiv_2401_08258.unsyncTwiCrossing_prob_eq_integral`,
   `Papers.arxiv_2401_08258.unsyncTwiCrossing_prob_le_div`, and
   `Papers.arxiv_2401_08258.unsyncTwiCrossing_prob_eq_div` prove the repaired clamped formula,
   general upper bound, and equality under $T \le W$ a.s.

4. **Section VI-A (`TimeSensingDigital_v4arxiv.tex:679`) — Numerical latency budget**:
   Assuming $\tau_s - \tau_a = 20\text{ ms}$ and $T_s = 10\text{ ms}$, the text concludes from
   eq. (20) ($T_{AB} < T_s + \tau_a + \tau_s$) that the maximal allowable $T_{AB}$ is $30\text{ ms}$
   and that $T_A < 15\text{ ms}$ with $\tau_d = 0$ leaves a $15\text{ ms}$ radio-link budget.
   Under $\tau_s - \tau_a = 20\text{ ms}$, $T_s + \tau_a + \tau_s = 30\text{ ms} + 2\tau_a$, so
   the $30\text{ ms}$ threshold corresponds to $\tau_s + \tau_a = 20\text{ ms}$ (or $\tau_a = 0$),
   together with $T_B \le 15\text{ ms}$. `Papers.arxiv_2401_08258.erratum_sec61_budget_counterexample`
   witnesses the discrepancy for `τ_a = 5 ms, τ_s = 25 ms, T_s = 10 ms, T_AB = 35 ms`, and
   `Papers.arxiv_2401_08258.erratum_sec61_budget_repaired` and
   `Papers.arxiv_2401_08258.section61_latency_budget` formalize the repaired budget.

5. **Section III-B Case 2, eq. (22) (`TimeSensingDigital_v4arxiv.tex:503–506`) — Boundary strictness for mitigation**:
   Setting $T_{AB} = T_{\max}$ and $\phi_s = 0$ in eq. (21), eq. (22) writes
   $W_{\min} \ge T_{\max} - T_s - \tau_{a,\min} - \tau_{s,\min}$. Because $\phi_s = 0$ and
   $T_{AB} = T_{\max}$ are attainable, at equality $W = T_{\max} - T_s - \tau_{a,\min} - \tau_{s,\min}$
   one has $t_D - t_S = W$ and violation probability $1$.
   `Papers.arxiv_2401_08258.erratum_eq22_boundary_counterexample` verifies violation probability `1`
   at equality (`W = 2`), while `Papers.arxiv_2401_08258.case2_prob_lt_one_of_mitigation_window`
   and `Papers.arxiv_2401_08258.case2_rv_prob_lt_one_of_mitigation_window` prove probability `< 1`
   under the strict inequality $T_{\max} - T_s - \tau_{a,\min} - \tau_{s,\min} < W$.

## Module Structure & Source Mapping

| Module | Source sections | Key formalized content |
| :--- | :--- | :--- |
| [`Papers.arxiv_2401_08258`](Papers/arxiv_2401_08258/) | All | Top-level export re-exporting all five paper modules |
| [`SystemModel.lean`](Papers/arxiv_2401_08258/SystemModel.lean) | Sec. 2 (2.1–2.3), Sec. 4 | Synchronous/asynchronous sensor detection times (`syncSensorDetectionTime`, `asyncSensorDetectionTime`), digital transmission time (`digitalTransmissionTime`), Age of Information (`ageOfInformation`), TWI timestamping (`twiTimestamp`, `shiftedTwiTimestamp`), Definition 2.1 (`IsCausalityViolation`, `IsSimultaneityViolation`, shifted $N$-input simultaneity), and `eventThroughputLoss` |
| [`UniformWindowProbability.lean`](Papers/arxiv_2401_08258/UniformWindowProbability.lean) | Sec. 2.1, Sec. 3.1, Sec. 3.2, Sec. 4.1 | Haar modulo-$W$ crossing probabilities (`measureReal_shiftedTwiTimestamp_lt`, `_gt_eq`, `_ne`), shift invariance, uniform detection law (`hasLaw_syncSensorDetectionTime_uniformMeasure`), two-sensor window & throughput loss bounds, sensing-plus-digital Cases 1–2 & Examples 1–3, and $N$-input simultaneity probability + expectation integral |
| [`CausalOrderingBounds.lean`](Papers/arxiv_2401_08258/CausalOrderingBounds.lean) | Sec. 4.2–4.3, Apps. A–C | Cumulative chain arrival times (`chainArrivalTime`), transitivity reduction (`noCausalityViolationZeroWindow_iff_succ`), repaired eq. (31) (`chainArrivalTime_le_succ_iff`), Lemma 1 (`lemma1_indep_le_mul`, `lemma1_cond_le`), Theorem 1 (`theorem1_zeroWindow_prod_bound`, `_chain_bound`, `_indicator_prod_bound`), and Theorem 2 + eq. (33) (`theorem2_twi_holder_bound`, `_all_pairs_bound`, `_indicator_prod_bound`, `_max_bound`, `_sup_bound`) |
| [`ExamplesAndLatency.lean`](Papers/arxiv_2401_08258/ExamplesAndLatency.lean) | Sec. 5, Sec. 6.1, App. D | Equiprobable two-rate model (`twoRateMeasure`), pairwise probability `3 / 4`, exact non-violation formula `(N + 1) / 2 ^ N` (`twoRate_exact_prob`), Theorem 1 comparison, strictly increasing looseness ratio (`twoRateLoosenessRatio_strictMono`), i.i.d. TWI shift invariance (`iidChainPairwiseTwi_prob_eq`) & $N$-chain pairwise bound, repaired eq. (34) crossing probability and Section 6.1 latency budget, and Appendix D exponential-tail lower/upper bounds |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2401_08258/ErrataCounterexamples.lean) | Sec. 3.2, Sec. 4.2, Sec. 6.1, App. B | Compiling counterexamples on continuous and discrete probability spaces for all five source discrepancies together with repaired theorems and joint intended-domain witnesses |

## Building

From the repository root:

```bash
lake build
```
