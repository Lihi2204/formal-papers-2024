# Formalization of `arXiv:2408.03718`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Hsin-Lun Li, *"A straightforward proof of the critical value in
the Hegselmann-Krause model: up to one-half"* (`arXiv:2408.03718v1`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor proof-step discrepancies observed while formalizing Hsin-Lun Li,
*"A straightforward proof of the critical value in the Hegselmann-Krause model: up to one-half"*
(`arXiv:2408.03718v1`, `main.tex`). Neither note affects the truth of
the main theorem (Theorem 1), which holds for all `ε ≥ 1/2` and is proved
in full in `Papers/arxiv_2408_03718/CriticalValue.lean`.

### 1. Intermediate Tail Bound in the Proof of Lemma 9 (`main.tex:181–183`)

- **Statement in source (`main.tex:178–180`)**: For any fixed confidence threshold `ε > 0`, the
  initial opinion graph `𝒢(0)` is asymptotically almost surely connected as `n → ∞`.
- **Proof-step discrepancy (`main.tex:181–183`)**: The proof writes
  `P(𝒢(0) disconnected) ≤ (1 - ε)^(n - 2)`. While `P(𝒢(0) disconnected) → 0` is true for every
  `ε > 0`, the specific upper bound `(1 - ε)^(n - 2)` omits the combinatorial multiplicity of
  possible gap locations in `[0, 1]`.
- **Formal counterexample**: In `Papers/arxiv_2408_03718/ErrataCounterexamples.lean`,
  `initial_disconnected_prob_gt_pow_sub_two` proves that for `ε = 1/2` and `n = 30`,
  `((1 : ℝ) - 1 / 2) ^ (30 - 2) < (uniformOpinionMeasure 30).real {x | ¬ (opinionGraph (1 / 2) x).Connected}`
  by summing shifted gap events via inclusion-exclusion.
- **Formalized proof**: `tendsto_prob_initial_connected` in
  `Papers/arxiv_2408_03718/InitialConnectedness.lean` partitions `[0, 1]` into `M = max 2 ⌈2 / ε⌉₊`
  equal subintervals of length `1 / M ≤ ε / 2` and applies a union bound over empty-bin events,
  giving `P(𝒢(0) disconnected) ≤ M (1 - 1 / M)^n → 0` for every `ε > 0`.

### 2. Boundary Behavior (`1/2 ≤ ε ≤ 2/3`) of `ℋ_t` in Lemma 10 (`main.tex:185–198`)

- **Statement in source (`main.tex:185–192`)**: Given `ε ≥ 1/2`, let `ℋ_t` denote the condition that
  the minimum agent `(1)`, the median agent `(⌈n/2⌉)`, and the maximum agent `(n)` satisfy the
  edge-overlap inequality of Lemma 8 in pairs. The lemma asserts that
  as `n → ∞`, `ℋ_t` holds for all `t ≥ 0`.
- **Proof-step discrepancy (`main.tex:194–198`)**:
  1. The proof applies the law of large numbers to `|N_1(0) ∩ N_2(0)|` conditioned on `(1, 2) ∈ E(0)`
     as if the remaining `n - 2` agents were independent of the order-statistic identities of
     `(1)` and `(⌈n/2⌉)`.
  2. Throughout `1/2 ≤ ε ≤ 2/3`, the single-midpoint condition `ℋ_0` itself fails with probability
     bounded away from `0` as `n → ∞`: since `x_{(1)} → 0` and `x_{(⌈n/2⌉)} → 1/2` almost surely,
     we have `|N_{(1)}(0) ∩ N_{(⌈n/2⌉)}(0)| / n → ε` while
     `|N_{(⌈n/2⌉)}(0) \ N_{(1)}(0)| / n → 1 - ε`, so the required overlap inequality
     `2 |N_{(⌈n/2⌉)}(0) \ N_{(1)}(0)| ≤ |N_{(1)}(0) ∩ N_{(⌈n/2⌉)}(0)|` has limiting left-hand side
     `2(1 - ε) ≥ ε` (strictly exceeding `ε` for `1/2 ≤ ε < 2/3`, so `P(ℋ_0) → 0` there, and
     failing with nonvanishing probability at `ε = 2/3`; moreover at `ε = 1/2`, even the edge
     condition `x_{(⌈n/2⌉)} - x_{(1)} ≤ 1/2` fails with probability tending to `1/2` by the
     central limit theorem for the sample median). Throughout the sharp range `ε > 2/3`, `ℋ_t`
     does hold for all `t ≥ 0` with probability tending to `1` as `n → ∞`.
- **Formal counterexamples**: In `Papers/arxiv_2408_03718/ErrataCounterexamples.lean`:
  - `not_singleMidpointConnWitness_at_half_prob_pos` proves that for `n = 3` and `ε = 1/2`,
    `(1 / 64 : ℝ) ≤ (uniformOpinionMeasure 3).real {x | ¬ SingleMidpointConnWitness 3 (1 / 2) x}`.
  - `tendsto_prob_not_singleMidpointConnWitness_of_lt_two_thirds` and
    `tendsto_prob_not_forall_singleMidpointConnWitness_of_lt_two_thirds` prove that for every
    `ε < 2/3` (in particular throughout `1/2 ≤ ε < 2/3`), `P(ℋ_0) → 0` and
    `P(∀ t ≥ 0, ℋ_t) → 0` as `n → ∞`.
- **Formalized proof**:
  - `tendsto_prob_singleMidpointConnWitness_of_gt_two_thirds` in
    `Papers/arxiv_2408_03718/MidpointPreservation.lean` proves `P(∀ t ≥ 0, ℋ_t) → 1` as `n → ∞`
    throughout the sharp regime `ε > 2/3` (with
    `tendsto_prob_singleMidpointConnWitness_of_gt_three_quarters` retained as a corollary).
  - `tendsto_prob_quantileConnWitness_of_ge_half` in
    `Papers/arxiv_2408_03718/QuantilePreservation.lean` replaces the single midpoint `(⌈n/2⌉)` by
    six quantile checkpoints `(0, ⌊n/6⌋, ⌊2n/6⌋, ⌊3n/6⌋, ⌊4n/6⌋, ⌊5n/6⌋, n - 1)` at `t = 0` on
    `1/2 ≤ ε ≤ 2/3` (using `QuantileSetup.lean`, which covers `1/2 ≤ ε ≤ 3/4`),
    proving connectedness at `t = 0, 1` via Lemma 8 and showing that
    after one synchronous update all opinions contract into `[1/5, 4/5]` with `> (2/3) n` agents
    in `[1/5, 7/10]` and `[3/10, 4/5]`, establishing `ℋ_1` and hence connectedness for all
    `t ≥ 0` and every `ε ≥ 1/2` (including `ε = 1/2`).

## Source & Attribution

- **Title**: A straightforward proof of the critical value in the Hegselmann-Krause model: up to one-half
- **Creator / Author**: Hsin-Lun Li (National Sun Yat-sen University)
- **Copyright**: Copyright (c) 2024 Hsin-Lun Li
- **arXiv**: [https://arxiv.org/abs/2408.03718](https://arxiv.org/abs/2408.03718) (`arXiv:2408.03718v1`, submitted 2024-08-07)
- **Source License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Adaptation & Warranty Notice**: This Lean 4 formalization is an adapted work translated from the LaTeX source in `main.tex` under CC BY 4.0, provided without warranties as set forth in the CC BY 4.0 legal code. No endorsement by the original author is implied.

## Scope

- Every formalizable theorem and lemma in `main.tex` is formalized
  and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with zero `sorry`s and zero extra axioms.
- Two proof-step discrepancies in intermediate steps (neither affecting the truth of the main
  theorem) are documented with formal Lean counterexamples in `## Formalization Notes`
  and `Papers/arxiv_2408_03718/ErrataCounterexamples.lean`.

## Module Structure (`namespace Papers.arxiv_2408_03718`)

- `Papers/arxiv_2408_03718/Model.lean`:
  - `opinionGraph`, `IsConsensus`, `neighborSet`, `hkStep`, `hkOrbit`, `AchievesConsensus`,
    `uniformUnitMeasure`, `uniformOpinionMeasure`.
  - `exists_nonneg_matching_sum`, `exists_nonneg_matching_sum_euclidean` (Lemma 2).
  - `hkStep_le_of_le`, `hkOrbit_le_of_le` (Lemma 3).
- `Papers/arxiv_2408_03718/GraphConnectivity.lean`:
  - `sortedOpinion`, `opinionGraph_connected_iff_sorted_adj` (Lemma 7).
  - `not_connected_hkStep_of_not_connected`, `not_connected_hkOrbit_of_not_connected` (Lemma 4).
  - `not_achievesConsensus_of_not_connected_zero` (Lemma 5, unlabelled in `main.tex:143`).
  - `achievesConsensus_iff_forall_connected` (Lemma 6).
  - `adj_hkStep_of_overlap_bound` (Lemma 8).
- `Papers/arxiv_2408_03718/InitialConnectedness.lean`:
  - `intervalCount`, Chernoff tail bounds (`intervalCount_eq_zero_prob_le`,
    `intervalCount_le_prob_le`, `intervalCount_ge_prob_le`), order-statistic bridges, and
    `tendsto_prob_initial_connected` (Lemma 9).
- `Papers/arxiv_2408_03718/MidpointPreservation.lean`:
  - `EdgeOverlapGood`, `SingleMidpointConnWitness`, `connected_of_singleMidpointConnWitness`,
    `singleMidpointConnWitness_hkStep`, `tendsto_prob_singleMidpointConnWitness_of_gt_two_thirds`,
    and `tendsto_prob_singleMidpointConnWitness_of_gt_three_quarters`
    (Lemma 10 three-checkpoint route for the sharp regime `ε > 2/3`).
- `Papers/arxiv_2408_03718/QuantileSetup.lean`:
  - `BalancedSixthConfig`, `connected_zero_and_one_of_balanced`, and
    `hkStep_one_bounds_of_balanced` (one-step contraction into `[1/5, 4/5]` for
    `1/2 ≤ ε ≤ 3/4`).
- `Papers/arxiv_2408_03718/QuantilePreservation.lean`:
  - `QuantileConnWitness` and `tendsto_prob_quantileConnWitness_of_ge_half`
    (Lemma 10 for all `ε ≥ 1/2`, including `ε = 1/2`).
- `Papers/arxiv_2408_03718/CriticalValue.lean`:
  - `tendsto_prob_achievesConsensus_of_gt_two_thirds`,
    `tendsto_prob_achievesConsensus_of_gt_three_quarters`,
    `tendsto_prob_achievesConsensus_of_ge_half`, and
    `critical_value_up_to_half` (Theorem 1), together with the concrete
    boundary witness `achievesConsensus_boundary_example` (`n = 3, ε = 1/2`).
- `Papers/arxiv_2408_03718/ErrataCounterexamples.lean`:
  - `initial_disconnected_prob_gt_pow_sub_two`,
    `not_singleMidpointConnWitness_at_half_prob_pos`,
    `tendsto_prob_not_singleMidpointConnWitness_of_lt_two_thirds`, and
    `tendsto_prob_not_forall_singleMidpointConnWitness_of_lt_two_thirds`.
