# Improved Deterministic Distributed Maximum Weight Independent Set Approximation in Sparse Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yuval Gil, *"Improved Deterministic Distributed Maximum Weight Independent Set Approximation in Sparse Graphs"* (`arXiv:2402.09011`). All definitions, distributed `CONGEST` protocols, upper-bound proofs, and lower-bound proofs are formalized inside `namespace Papers.arxiv_2402_09011` and proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Improved Deterministic Distributed Maximum Weight Independent Set Approximation in Sparse Graphs*
- **Author(s)**: Yuval Gil
- **Copyright**: Copyright © 2024 Yuval Gil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09011 (`arXiv:2402.09011v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All cited distributed-computing primitives used in the paper — Barenboim–Elkin H-partition (`[BarenboimE10]`), Linial's `O(Δ²)`-coloring (`[Linial92]`), Kuhn's defective coloring (`[Kuhn09]`), Barenboim–Elkin–Goldenberg arbdefective coloring (`[BarenboimEG22]`), Faour et al.'s local-ratio amplification (`[FaourGGKR22]`), and the Czygrinow–Hańćkowiak–Wawrzyniak / Lenzen–Wattenhofer `Ω(log* n)` oriented-cycle lower bound (`[CzygrinowHW08]`, `[LenzenW08]`) — are proved unconditionally from first principles under standard Lean axioms on top of `Mathlib` and `Cslib.Distributed.{LocalGraph,OrientedCycle}`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2402_09011.lean` | Export umbrella re-exporting all 13 submodules |
| `Papers/arxiv_2402_09011/Defs.lean` | MWIS, LP duals, weak duality, `β`-bounded colorings, arboricity, arbdefective colorings, directed graphs, `CONGEST` bandwidth certificates, subgraph simulation |
| `Papers/arxiv_2402_09011/SparseSet.lean` | Algorithm 1 (`Sparse_Set`), no-knowledge variant (`Remark 3.11`), exact Stage 1 / Stage 2 simulation invariants |
| `Papers/arxiv_2402_09011/SparseSetAnalysis.lean` | Virtual graph `G'`, Observations 3.2–3.9, Lemmas 3.1, 3.6–3.8, 3.10, Remark 3.11, Algorithm 2 and Lemma 3.12 |
| `Papers/arxiv_2402_09011/BEPartition.lean` | 1-bit `CONGEST` Barenboim–Elkin partition (`BE_Partition`), layer-coloring combination, Section 4.3 unknown-`α` parallel-guess partition |
| `Papers/arxiv_2402_09011/LinialColoring.lean` | Bertrand prime selector, 1-round polynomial color reduction over `ZMod q`, undirected and directed `O(Δ²)`/`O(d²)`-coloring in `2 log* N + 3` rounds |
| `Papers/arxiv_2402_09011/KuhnDefective.lean` | Kuhn's `⌊Δ/(2p)⌋`-defective `((128p)²)`-coloring in `2 log* N + 3` `CONGEST` rounds |
| `Papers/arxiv_2402_09011/ArbdefectiveColoring.lean` | Barenboim–Elkin–Goldenberg `(Δ/p)`-arbdefective `O(p)`-coloring, bounded-message greedy reduction, linear `O(Δ + log* N)` `(Δ + 1)`-coloring |
| `Papers/arxiv_2402_09011/ArboricityBasic.lean` | Algorithm 3 and Theorem 4.1 / 1.2, Theorem 4.2 / 1.3, Section 4.3 unknown-`α` lifting |
| `Papers/arxiv_2402_09011/ArboricityTemplate.lean` | Multi-phase `CONGEST` sequencer, Algorithm 4, Observations 4.4–4.5, Lemma 4.3 / 1.4, Lemma 4.6 |
| `Papers/arxiv_2402_09011/ArboricityConsequences.lean` | Theorems 4.7–4.10 / 1.5–1.8, `[FaourGGKR22]` local-ratio amplification, path-graph `α = 1` impossibility theorem |
| `Papers/arxiv_2402_09011/DirectedApprox.lean` | Algorithm 5, Observations 5.2–5.3, 5.5, Lemma 5.4, Corollary 5.6, Theorem 5.1 / 1.9 |
| `Papers/arxiv_2402_09011/CycleLowerBound.lean` | Erdős–Rado hypergraph Ramsey theorem and `[CzygrinowHW08]` / `[LenzenW08]` `Ω(log* n)` oriented-cycle lower bound |
| `Papers/arxiv_2402_09011/Witnesses.lean` | Concrete non-degenerate intended-domain witnesses (`K₄`, 4-vertex digraph, path graph, and oriented-cycle lower bound) |

## Claim Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2402_09011`.

| Paper item (`main.tex` line) | Lean declaration(s) |
| :--- | :--- |
| Lemma 1.1 / Lemma 3.1 (`L134`, `L263`) & Algorithm 1 (`L273`) | `sparseSetProtocol`, `sparseSet_spec` |
| Observations 3.2–3.5 & Corollary 3.5 (`L336–L367`) | `optMWIS_virtualGraph_eq`, `isFeasibleDual_virtualDual`, `sparseSetLam_eq_zero_of_mem_R1`, `virtualDual_eq_zero_of_mem_R1`, `card_selected_inter_larger_ge_of_mem_R2` |
| Lemma 3.6 & Lemma 3.7 (`L375`, `L393`) | `dualObj_virtual_le_mul_weightSum_selected`, `weightSum_univ_le_two_mul_f_mul_selected` |
| Observation 3.8 / 3.9 (`L408`) | `arboricity_sparseSet_lt` |
| Lemma 3.10 (`L417`) | `betaApprox_spec` |
| Remark 3.11 (`L420`) | `betaApproxNoKnowledgeProtocol`, `betaApproxNoKnowledge_spec` |
| Algorithm 2 & Lemma 3.12 (`L425`, `L431`) | `tradeOffBetaProtocol`, `tradeOffBeta_spec` |
| Algorithm 3 & Theorem 1.2 / 4.1 (`L186`, `L459`, `L467`) | `simpleArboricityProtocol`, `simpleArboricity_spec`, `theorem_simple_arboricity` |
| Theorem 1.3 / 4.2 (`L190`, `L491`) | `tradeOffAlphaProtocol`, `tradeOffAlpha_spec`, `tradeOffAlpha_linearColoring` |
| Algorithm 4, Observations 4.4–4.5, Lemma 1.4 / 4.3 & Lemma 4.6 (`L198`, `L502–L550`) | `templateProtocol`, `templatePhase_step`, `lemma_template` |
| Theorem 1.5 / 4.7 (`L202`, `L562`) | `theorem_linear_in_alpha` |
| `[FaourGGKR22]` Amplification & Theorem 1.6 / 4.8 (`L205`, `L569`) | `localRatioAmplifyProtocol`, `localRatioAmplify_spec`, `theorem_delta_epsilon` |
| Theorem 1.7 / 4.9 (`L208`, `L574`) | `theorem_one_plus_tau_exact`, `theorem_one_plus_tau_all`, `not_exists_exact_mwis_tree_local` |
| Theorem 1.8 / 4.10 (`L211`, `L582`) | `theorem_delta_conditional` |
| Section 4.3 Unknown-`α` Lifting (`L588`) | `bePartitionUnknownAlphaProtocol`, `bePartitionUnknownAlpha_spec`, `unknownAlpha_coloring_and_mwis` |
| Algorithm 5, Observations 5.2–5.3, 5.5, Lemma 5.4, Corollary 5.6, Theorem 1.9 / 5.1 (`L217`, `L606–L651`) | `directedMWISProtocol`, `observation_directed_bounded_coloring`, `lemma_directed_opt_inc`, `observation_directed_neg_c`, `theorem_directed_approximation` |
| `[CzygrinowHW08]` / `[LenzenW08]` Lower Bound (`L662`) | `ramsey_hypergraph`, `czygrinow_hw_finite_bound`, `czygrinow_hw_logStar_le`, `czygrinow_hw_lower_bound` |

## Formalization Notes

1. **Lower-bound threshold on `α` in Theorem 1.7 / Theorem 4.9 (`theorem:one-plus-tau`, `main.tex:208-210, 574-579`) and Theorem 1.8 / Theorem 4.10 (`theorem:delta-conditional`, `main.tex:211-214, 582-586`)**:
   - In `arXiv:2402.09011`, Theorem 4.9 instantiates the template (`Lemma 4.3`, `main.tex:502`) with `k = ⌊(τ / 3) · log₂ α⌋` to obtain an `8 ^ k · α ≤ α ^ (1 + τ)`-approximation. This requires `k ≥ 1`, i.e., `α ≥ 2 ^ (3 / τ)`.
   - When `α = 1` (trees/forests), `α ^ (1 + τ) = 1` would require computing an exact MWIS in `T` local rounds. The public theorem `Papers.arxiv_2402_09011.not_exists_exact_mwis_tree_local` proves unconditionally under standard Lean axioms that for every `T : ℕ`, no deterministic `T`-round `BroadcastProtocol` computes a `1`-approximation for MWIS on the `(2T + 5)`-vertex path graph `pathGraph (2 * T + 5)` (which satisfies `arboricity_pathGraph_le_one : arboricity (pathGraph m) ≤ 1`, witnessed concretely at `m = 9` in `Witnesses.lean`).
   - We therefore formalize both the exact `α ^ (1 + τ)` guarantee for `α ≥ 2 ^ (3 / τ)` (`theorem_one_plus_tau_exact`) and the `8 · α ^ (1 + τ)` guarantee for all `α ≥ 1` (`theorem_one_plus_tau_all`, matching the `k = max 1 ⌊(τ / 3) · log₂ α⌋` regime), and correspondingly provide both the unconditional `8 · Δ ^ (1 - c / 2)` bound and the exact `Δ ^ (1 - c / 2)` bound for `α ≥ 2 ^ (6 * (1 - c) / c)` in `theorem_delta_conditional`.

## Modeling & Notation

- **Distributed communication model**: Synchronous `CONGEST` protocols are modeled on `Cslib.Distributed.LocalGraph.BroadcastProtocol` paired with an explicit `ProtocolHasCongestBandwidth` certificate (`Defs.lean`) encoding each message injectively into a constant number of `O(log n)`-bit integer words and `O(1)` real-valued weight/dual words (matching `main.tex:231-236`, Footnote 2). Oriented-cycle lower bounds use `Cslib.Distributed.OrientedCycle.Algorithm` and `LocalRule`.
- **Virtual graph dual sum in Lemmas 3.6–3.7 (`main.tex:375-398`)**: In `SparseSetAnalysis.lean`, `dualObj` is evaluated on the extended graph `virtualGraph G c` (`G'`, including the virtual edges `(v, z)` for vertices with `L(v) = ∅`), matching the proof of Lemmas 3.6–3.7 and the `L(v) = ∅` convention noted at `main.tex:327`.
- **Upstream reuse**: Reuses `Cslib.Distributed.LocalGraph.{BroadcastProtocol, greedyStep}` and `Cslib.Distributed.OrientedCycle.{Algorithm, LocalRule, window}` together with `Mathlib` graph theory, combinatorics, finset/number theory, and real analysis.
