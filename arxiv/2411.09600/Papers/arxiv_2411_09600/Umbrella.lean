module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Ye Hu, Minchae Jung,
   "Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and
   Interference Control", arXiv:2411.09600 (v1), https://arxiv.org/abs/2411.09600v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09600.BeamAssociation
public import Papers.arxiv_2411_09600.ChannelAndInterference
public import Papers.arxiv_2411_09600.Errata
public import Papers.arxiv_2411_09600.GraphAllocation
public import Papers.arxiv_2411_09600.OptimizationAndBaselines
public import Papers.arxiv_2411_09600.QueueLatency

/-!
# Latency Optimization in LEO Satellite Communications

Lean 4 (`v4.36.0-rc2`) formalization of Qianqian Zhang, Ye Hu, and Minchae Jung,
*Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and Interference
Control* (`arXiv:2411.09600v1`, `LEO_satellite_multi-beam.tex`).

## Scope & Axioms

- **Axioms**: Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero custom axioms and zero `sorry`s.
- **Formalized scope**:
  - `Papers.arxiv_2411_09600.ChannelAndInterference`: 3D ECI off-axis angles, ITU-R S.1528 and
    S.465-6 transmitter/receiver radiation patterns, free-space path loss, channel gains, intra-
    and inter-satellite co-channel interference (CCI), SINR, Shannon downlink rate, and
    equivalent power flux density (EPFD) interference control.
  - `Papers.arxiv_2411_09600.QueueLatency`: FIFO downlink buffer transmission and queue
    recurrence, conservation laws, soft handover queue transfer, TTL compliance, waiting clocks,
    and completion-slot latency monotonicity.
  - `Papers.arxiv_2411_09600.BeamAssociation`: beam-UT association cardinality laws, latency-
    weighted $K$-means clustering in 3D Euclidean space with Pythagorean centroid optimality and
    one-step Lloyd descent, highest-latency cluster representative selection, and proportional beam
    power allocation.
  - `Papers.arxiv_2411_09600.OptimizationAndBaselines`: mixed-integer downlink latency
    minimization problem (`DownlinkSchedule`, `IsFeasibleSchedule`), global discrete minimizer
    existence, 240-satellite Walker Delta constellation parameters, full frequency reuse and
    single-channel baselines, analytical throughput/latency scaling laws, and a 3D ECI geometric
    feasibility witness.
  - `Papers.arxiv_2411_09600.GraphAllocation`: bipartite beam-channel allocation graph on
    `SimpleGraph (Fin B ⊕ Fin M)`, two-round graph message passing, strict concavity of single-link
    Shannon rate, constraint-coupled Lagrangian dual decomposition, sigmoid and degree-masked
    softmax policies, graph generation algorithms preserving channel aggregation bounds, and
    normalized output graph distributions.
  - `Papers.arxiv_2411_09600.Errata`: compiling counterexamples on genuine carriers and sharp
    repaired formulations for the compiled-source discrepancies documented in
    `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes` for four compiled-source discrepancies in
`arXiv:2411.09600v1` (`LEO_satellite_multi-beam.tex` lines 376--387, 541--543, 544--545, and
571--576) together with compiling counterexamples and repaired theorems.
-/

@[expose] public section

namespace Papers.arxiv_2411_09600

end Papers.arxiv_2411_09600
