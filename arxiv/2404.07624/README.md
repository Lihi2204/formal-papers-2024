# Formalization of `arXiv:2404.07624`: DBH-X Graph Partitioning and the RF–MSIDS Lower Bound

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, vertex-cut metrics,
partitioning algorithms (`EdgePartition2D`, `DBH`, and `DBH-X`), and all theoretical results
(Sections 2–5) from:

> Anna Mastikhina, Oleg Senkevich, Dmitry Sirotkin, Danila Demin, and Stanislav Moiseev,
> *An improvement of degree-based hashing (DBH) graph partition method, using a novel metric*,
> `arXiv:2404.07624`.

All formal definitions, intermediate identities, theorems, corollaries, and non-degenerate
concrete witnesses are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Section 6 of the preprint reports empirical Spark/GraphX
benchmarks (`uk-2002`, `graph500-22` through `graph500-26`) and runtime measurements, which are
outside the scope of formal proof.

## Source & Attribution

- **Title**: *An improvement of degree-based hashing (DBH) graph partition method, using a novel metric*
- **Author(s)**: Anna Mastikhina, Oleg Senkevich, Dmitry Sirotkin, Danila Demin, Stanislav Moiseev
- **Copyright**: Copyright © 2024 Anna Mastikhina, Oleg Senkevich, Dmitry Sirotkin, Danila Demin, Stanislav Moiseev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07624 (`arXiv:2404.07624v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2404_07624`, re-exported by
[`Papers/arxiv_2404_07624.lean`](Papers/arxiv_2404_07624/):

- [`Metrics.lean`](Papers/arxiv_2404_07624/Metrics.lean): vertex-cut metrics (`balance`, `replicationFactor`,
  `repeatedVertices`, `frontierVertices`, `communicationCost`, `msids`), `edgePartition2D` and
  its `2k - 1` replication bound, **Theorem 5.3** (`rf_mul_msids_ge`), its directed-graph
  counterpart (`digraph_rf_mul_msids_ge`), and a `K_4` tightness witness.
- [`Algorithms.lean`](Papers/arxiv_2404_07624/Algorithms.lean): general `EndpointSelector` orientations,
  `vertexHashedPartition`, `decentralCount` (`h_v`), `centralIndicator` (`g_v`),
  `hashedEndpoints` (`S(v)`), DBH (`dbhSelector`, `dbhPartition`), threshold-`τ` and spread
  DBH-X (`dbhXSelector`, `whichSet`, `dbhXPartition`), and the high/low-degree structural
  identities of Section 5.2.
- [`ExpectedRF.lean`](Papers/arxiv_2404_07624/ExpectedRF.lean): **Theorem 5.1** (`random_expected_replicationFactor` and
  `random_pmf_expected_replicationFactor`), **Theorem 5.2** (`dbh_expected_replicationFactor`
  and `dbh_pmf_expected_replicationFactor`), general vertex-hashed expected RF bounds, the
  Section 5.2 DBH vs. DBH-X decomposition (`dbh_sub_dbhX_expected_rf_eq_low`), the binomial
  identity `binomial_expected_h_add_g`, and a `K_3` witness of strict improvement over random
  vertex-cut.
- [`PowerLaw.lean`](Papers/arxiv_2404_07624/PowerLaw.lean): discrete power-law sum `powerLawSum` (`B(α, d_min, d_max)`),
  decentralized-hashing probability `dbhDecentralProb` (`b_i`), integral comparison bounds, the
  `0 < α < 1` vanishing limit (`dbhDecentralProb_tendsto_zero`), **Corollary 5.2.1**
  (`dbhDecentralProb_gt_lower_bound`), **Corollary 5.2.2** (`dbhDecentralProb_gt_half`), and a
  concrete parameter witness (`powerLaw_corollaries_witness`).

## Correspondence to `main.tex`

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2404_07624.*`) | Notes |
| :--- | :--- | :--- |
| Section 2 (`eq:balance`–`eq:msids`, L63–108, L141) | `balance`, `replicationFactor`, `repeatedVertices`, `frontierVertices`, `communicationCost`, `msids`, `sum_innerDegree_eq_two_mul_partEdges`, `one_le_balance` | Includes equivalence with Section 5.3 formulations (`replicationFactor_eq_avg_vertexReplication`, `partSumInnerDegSq_eq_sum_partVertices`). |
| Section 3.1 `EdgePartition2D` bound (L162–171) | `edgePartition2D`, `vertexReplication_edgePartition2D_le`, `replicationFactor_edgePartition2D_le` | Proves `ρ(v) ≤ 2k - 1` and `RF ≤ 2k - 1` on `k^2` grid partitions. |
| Section 3.2 & Section 4 (`DBH`, `DBH-X`, L184–309) | `EndpointSelector`, `dbhSelector`, `dbhPartition`, `dbhXSelector`, `whichSet`, `dbhXPartition`, `dbhXPartition_spread_one` | `spread = 1` reduces `dbhXPartition` to threshold-`τ` DBH-X. |
| **Theorem 5.1** (L321–327) | `random_expected_replicationFactor`, `random_pmf_expected_replicationFactor` | Exact expected RF under uniform random edge partitioning (`Finset.expect` and `Cslib.Probability.PMF.uniformOfFintype`). |
| **Theorem 5.2** (`\label{th_dbh}`, L333–351, `comparison_05` L360–366) | `vertexHashed_expected_replicationFactor`, `vertexHashed_expected_replicationFactor_le_random`, `dbh_expected_replicationFactor`, `dbh_pmf_expected_replicationFactor`, `two_mul_sum_decentralCount_eq_sum_degrees` | Proved both for arbitrary endpoint selectors and specialized to DBH; accompanied by `K_3` strict-improvement witness (`triangle_dbh_strict_improvement_witness`). |
| Binomial identity (L376) | `binomial_expected_h_add_g` | Exact `E[h_i + g_i] = b_i d_i + 1 - b_i^{d_i} ≤ b_i d_i + 1`. |
| Power-law bounds & asymptotics (`bi`, L382–415, `general_eq_bi` L457) | `powerLawSum`, `dbhDecentralProb`, `dbhDecentralProb_bounds`, `integral_lt_powerLawSum`, `powerLawSum_le_integral_add`, `powerLawSum_lt_integral_add`, `dbhDecentralProb_lt_upper_bound`, `dbhDecentralProb_tendsto_zero`, `dbhDecentralProb_gt_general_lower_bound` | Strict right-hand integral bound proved for `a < b`; non-strict `≤` holds for all `1 ≤ a ≤ b`. |
| Section 5.2 DBH vs. DBH-X (`eq:DBH`, `eq:DBH-X`, L426–453) | `decentralCount_dbhX_eq_dbh_of_high`, `decentralCount_dbhX_low_eq`, `decentralCount_dbh_le_threshold_of_low`, `decentralCount_dbhX_le_threshold_of_low`, `dbh_expected_rf_split_high_low`, `dbhX_expected_rf_split_high_low`, `dbh_sub_dbhX_expected_rf_eq_low` | Exact cancellation on `V_high` and low-degree neighbor count. |
| **Corollary 5.2.1** (L474–497) | `dbhDecentralProb_gt_lower_bound` | Proves `b_i > (1 - (d_i / d_min)^{1 - α}) / α` for `α > 1` and `1 ≤ d_min ≤ d_i ≤ d_max`. |
| **Corollary 5.2.2** (L501–504) | `dbhDecentralProb_gt_half`, `powerLaw_corollaries_witness` | Proves `b_i > 0.5` for `1 < α < 2` and `d_i > d_min (1 - α / 2)^{-1 / (α - 1)}`, with concrete witness at `α = 3/2, d_min = 1, d_i = 17, d_max = 20`. |
| **Theorem 5.3** (`\label{inequality}`, L530–586) | `rf_mul_msids_ge`, `digraph_rf_mul_msids_ge`, `sum_sq_degree_div_replication_le`, `rf_mul_msids_tightness_witness` | Proves `RF * MSIDS ≥ 4 |E|^2 / (m |V|)` for both `SimpleGraph` and `Digraph`, with exact equality witnessed on `K_4` (`m = 3`). |

## Formalization Notes

- **Undirected and directed graph carriers**: Section 1 (`main.tex:43`) introduces directed graphs
  while noting applicability to undirected graphs, whereas the theoretical derivations in
  Sections 2 and 5 (`main.tex:141, 317, 351, 406, 574`) use unordered edges `{v_i, u}` with the
  undirected handshake identity `∑_{v ∈ V} d(v) = 2|E|`. We therefore formalize Sections 2–5 on
  Mathlib's `SimpleGraph V` and additionally prove the directed-graph counterpart of Theorem 5.3
  (`digraph_rf_mul_msids_ge`) on Mathlib's `Digraph V` with total incidence degree
  `d(i, v) = outdeg_i(v) + indeg_i(v)`.
- **Equal-degree tie-breaking in DBH and DBH-X**: For unordered edges `{u, v}` with equal
  endpoint degrees, `dbhSelector` and `dbhXSelector` break ties deterministically by smaller
  vertex ID under `[LinearOrder V]`, matching the vertex-ordering convention noted at
  `main.tex:249` and ensuring exact agreement `h_i = \overline{h_i}` for all `v_i ∈ V_high`
  (`main.tex:452`).
- **Proof structure for isolated vertices in Theorem 5.3**: In the proof of Theorem 5.3
  (`main.tex:558-575`), the division by `ρ(v)` is restricted to active vertices `ρ(v) > 0`
  (`sum_sq_degree_div_replication_le`), while the final bound `rf_mul_msids_ge` holds for all
  finite graphs including graphs with isolated vertices (`d(v) = ρ(v) = 0`).
