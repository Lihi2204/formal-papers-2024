# Formalization of `arXiv:2411.09600v1` — *Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and Interference Control*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the multi-beam LEO satellite downlink
communication model, EPFD interference control, FIFO buffer queuing and latency dynamics,
mixed-integer resource allocation formulation, weighted $K$-means beam-UT association, bipartite
graph message-passing and dual decomposition framework, generative beam-channel allocation
algorithm, and baseline comparison schemes from Qianqian Zhang, Ye Hu, and Minchae Jung,
*Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and Interference
Control* (`arXiv:2411.09600v1`).

## Formalization Notes

The notes below record mathematical discrepancies observed between the literal compiled formulas or
pseudocode in Qianqian Zhang, Ye Hu, and Minchae Jung, *Latency Optimization in LEO Satellite
Communications with Hybrid Beam Pattern and Interference Control* (`arXiv:2411.09600v1`,
`LEO_satellite_multi-beam.tex`), and their intended mathematical
meaning under the paper's standing assumptions. Each item cites the exact compiled source location
in `arXiv:2411.09600v1` and provides both a compiling Lean 4 counterexample on genuine carriers
and a proved amended formulation in [`Errata.lean`](Papers/arxiv_2411_09600/Errata.lean) and
[`GraphAllocation.lean`](Papers/arxiv_2411_09600/GraphAllocation.lean).

---

### 1. Edge Assignment Probability Formula Can Exceed $1$

- **Source location**: `LEO_satellite_multi-beam.tex`, Section III-B.3 (*Output distribution and
  training*), lines 541–543 (`arXiv:2411.09600v1`).
- **Compiled statement**:
  $$Pr(e_{m,b}\in\mathcal{E}) = \sum_{j=1}^{J_m} \left[ f_{\mathrm{node}}(b\mid\mathcal{G}_j^m) \cdot \prod_{i=1}^{j} f_{\mathrm{addedge}}(m\mid\mathcal{G}_i^m) \right],$$
  where $J_m \in \{1,\dots,B\}$ is the number of beam nodes associated with channel $m$,
  $f_{\mathrm{node}}(\cdot\mid\mathcal{G}_j^m) = \mathrm{softmax}[f_n(\dots)]$ is a categorical
  distribution over $\mathcal{B}$, and $f_{\mathrm{addedge}}(m\mid\mathcal{G}_i^m) \in (0,1]$ is
  the sigmoid/binary edge-addition output.
- **Note**: Summing $f_{\mathrm{node}}(b\mid\mathcal{G}_j^m) \prod_{i=1}^j f_{\mathrm{addedge}}(m\mid\mathcal{G}_i^m)$
  across iterations $j = 1, \dots, J_m$ without masking already-selected beams (so that the events
  $\{b \text{ is selected at step } j\}$ are mutually exclusive) or taking the complement-product
  union $1 - \prod_{j=1}^{J_m}(1 - p_j)$ can produce values strictly greater than $1$ (up to $J_m$).
- **Counterexample and formalization**:
  - Counterexample (`Papers.arxiv_2411_09600.erratum_literalEdgeProb_gt_one` in
    [`Errata.lean`](Papers/arxiv_2411_09600/Errata.lean)): For $B = 2$ beams, $M = 1$ channel, $J_1 = 2$, valid softmax
    distributions assigning probability $3/4$ to beam $0$ and $1/4$ to beam $1$ at both steps, and
    sigmoid gate $f_{\mathrm{addedge}} = \sigma(\ln 4) = 4/5 \in (0, 1)$ (or binary gate $1$),
    `literalEdgeProb` evaluates to $27/25 > 1$ (respectively $3/2 > 1$).
  - Amended statements:
    - Under without-replacement masking (`disjointStepEdgeProb`, where a beam can be selected in
      at most one step so $\sum_{j=0}^{J-1} \mathrm{nodeProb}(j) \le 1$),
      `repaired_disjointStepEdgeProb_bounds` proves $0 \le \mathrm{disjointStepEdgeProb} \le 1$.
    - Under independent step probabilities $p_j \in [0, 1]$, `indepUnionEdgeProb`
      ($1 - \prod_{j=0}^{J-1} (1 - p_j)$) satisfies $0 \le \mathrm{indepUnionEdgeProb} \le 1$
      (`repaired_indepUnionEdgeProb_bounds`).

---

### 2. Graph Probability Product Omits Non-Edge Factors and Fails Normalization

- **Source location**: `LEO_satellite_multi-beam.tex`, Section III-B.3 (*Output distribution and
  training*), lines 544–545 (`arXiv:2411.09600v1`).
- **Compiled statement**:
  $$Pr(\mathcal{G}) = \prod_{m\in\mathcal{M},\, b\in\mathcal{B}} Pr(e_{m,b}\in\mathcal{E}), \qquad \mathbb{E}(\tau_s) = \sum_{\mathcal{G}} P(\mathcal{G},\boldsymbol{n}_{\mathcal{E}},\boldsymbol{g}_{\mathcal{E}})\,\tau_s(\mathcal{G},\boldsymbol{n}_{\mathcal{E}},\boldsymbol{g}_{\mathcal{E}}).$$
- **Note**:
  1. Taking the product over all pairs $(m, b) \in \mathcal{M} \times \mathcal{B}$ without
     complementing absent edges $e_{m,b} \notin \mathcal{E}$ makes $Pr(\mathcal{G})$ identical for
     every bipartite graph $\mathcal{G}$ (evaluating to the probability of the complete bipartite
     graph $K_{M,B}$) and causes the sum over all $2^{|\mathcal{M}||\mathcal{B}|}$ bipartite
     graphs $\mathcal{G}$ to equal $2^{|\mathcal{M}||\mathcal{B}|} \prod_{m,b} Pr(e_{m,b}\in\mathcal{E})$,
     which differs from $1$ whenever $\prod_{m,b} Pr(e_{m,b}\in\mathcal{E}) \neq 2^{-|\mathcal{M}||\mathcal{B}|}$.
     Consequently, $\sum_{\mathcal{G}} Pr(\mathcal{G}) \tau_s(\mathcal{G})$ does not preserve
     constants ($\mathbb{E}[1] \neq 1$).
  2. In the sequential generative model, edge occurrences across steps are also coupled through the
     evolving graph state $\mathcal{G}_j^m$ and the per-beam channel aggregation cap
     $\deg_{\mathcal{G}}(b) \le N$.
- **Counterexample and formalization**:
  - Counterexample (`Papers.arxiv_2411_09600.erratum_literalGraphProb_sum_ne_one` in
    [`Errata.lean`](Papers/arxiv_2411_09600/Errata.lean)): On $M = 1$ channel and $B = 2$ beams with marginal edge
    probabilities $1/3 \in (0, 1)$, `literalGraphProb` assigns $1/9$ to both $\mathcal{E} = \emptyset$
    and $\mathcal{E} = \mathcal{M} \times \mathcal{B}$, sums to $4/9 \neq 1$ over all $4$ bipartite
    subgraphs of $K_{1,2}$, and gives `expectedLatency` $4/9 \neq 1$ on unit latency $\tau_s = 1$.
  - Amended statement (`indepGraphProb`, `sum_indepGraphProb_eq_one`, and
    `repaired_indepGraphProb_normalized` in [`GraphAllocation.lean`](Papers/arxiv_2411_09600/GraphAllocation.lean) and
    [`Errata.lean`](Papers/arxiv_2411_09600/Errata.lean)): Including complement factors $1 - p_{m,b}$ for $e_{m,b} \notin \mathcal{E}$
    yields a nonnegative probability distribution over all bipartite subgraphs whose total mass is
    identically $1$ and whose expectation preserves constants.

---

### 3. Algorithm 1 Outer-Loop `break` vs. Per-Channel Edge-Generation Loop

- **Source location**: `LEO_satellite_multi-beam.tex`, Section III-B.2, `Algorithm 1`,
  lines 571–576, compared with the algorithm description in lines 534–535 (`arXiv:2411.09600v1`).
- **Compiled statement**: In `Algorithm 1`:
  ```text
  For m in [1, ..., M], loop
    Update n_E and g_E, and compute f_addedge(G, m)
    If f_addedge(G, m) = 1
      Compute b* = arg max_b f_node(G, m, b)
      Add e_{m, b*} to E
    Else break the loop
  ```
- **Note**: Whereas lines 534–535 specify an inner loop adding edges to channel $m$ until
  $f_{\mathrm{addedge}}(\mathcal{G}, m)$ returns $0$ and then advancing to $m+1$ across all
  $M$ channels, `Algorithm 1` omits the inner loop and places `Else break the loop` directly inside
  `For m in [1, ..., M]`. Consequently, `Algorithm 1` adds at most one edge per channel and exits
  the entire channel loop as soon as any channel $m$ satisfies $f_{\mathrm{addedge}}(\mathcal{G}, m) \neq 1$,
  leaving all subsequent channels $m' > m$ unvisited.
- **Counterexample and formalization**:
  - Counterexample (`Papers.arxiv_2411_09600.erratum_literalAlgorithm1_skips_channels` in
    [`Errata.lean`](Papers/arxiv_2411_09600/Errata.lean)): On $B = 2, M = 2, N = 2$ starting from `emptyGraph 2 2` with
    `addDecision _ m = decide (m.val = 1)`, `literalAlgorithm1` exits at $m = 0$ with `edgeCount = 0`
    and never adds edge $(0, 1)$.
  - Amended statement (`repairedGraphGeneration`, `repairedGraphGeneration_degree_le`,
    `repairedGraphGeneration_monotone`, and `repairedGraphGeneration_allocates_channel` in
    [`GraphAllocation.lean`](Papers/arxiv_2411_09600/GraphAllocation.lean) and [`Errata.lean`](Papers/arxiv_2411_09600/Errata.lean)): Iterating over
    all channels $m \in \{0, \dots, M-1\}$ with a bounded inner edge-addition loop over eligible
    beams ($\deg_{\mathcal{G}}(b) < N$) visits every channel, allocates edge $(0, 1)$, and preserves
    $\deg_{\mathcal{G}}(b) \le N$ for every beam $b$.

---

### 4. Waiting Clock Post-Transmission Check Shifts Completion Latency by One Slot

- **Source location**: `LEO_satellite_multi-beam.tex`, Section II-C (*Traffic and Latency Model*),
  lines 376–387 (`arXiv:2411.09600v1`).
- **Compiled statement**:
  $$\tau^t_{u,s} = \begin{cases} \tau^{t-1}_{u,s} + \Delta T, & Q^t_{u,s} \neq 0 \\ \tau^{t-1}_{u,s}, & Q^t_{u,s} = 0, \end{cases} \qquad \tau_{u,s} = t^* - t^o,$$
  initialized at $\tau^{t^0}_{u,s} = 0$, where $t^*$ is the completion time slot indicated by
  $Q^{t^*}_{u,s} = 0$.
- **Note**: Because $Q^t_{u,s}$ denotes the queue at the *beginning* of time slot $t$ (line 359)
  and the update for $\tau^t_{u,s}$ branches on $Q^t_{u,s} \neq 0$ rather than $Q^{t-1}_{u,s} \neq 0$,
  the final active slot $t^* - 1$ (during which $Q^{t^*-1}_{u,s} > 0$ is transmitted so that
  $Q^{t^*}_{u,s} = 0$) does not increment $\tau^{t^*}_{u,s}$. Thus, for $k = t^* - t^0 \ge 1$ active
  slots, $\tau^{t^*}_{u,s} = (k - 1)\Delta T$ rather than $k \Delta T$ (in particular, $\tau^{t^0+1}_{u,s} = 0$
  when transmission completes in a single slot).
- **Counterexample and formalization**:
  - Counterexample (`Papers.arxiv_2411_09600.erratum_waitingClock_off_by_one_slot` in
    [`Errata.lean`](Papers/arxiv_2411_09600/Errata.lean)): With initial queue $q_0 = 10$, service rate $R = 10$, and slot
    length $\Delta T = 1$, `queueTrajectory` reaches $0$ at $t^* = 1$ (`bufferLatency = 1`), whereas
    `waitingClock` at $t = 1$ evaluates to $0 \neq 1$.
  - Amended statement (`preSlotWaitingClock`, `preSlotWaitingClock_eq_mul`, and
    `repaired_preSlotWaitingClock_eq_completion_mul` in [`QueueLatency.lean`](Papers/arxiv_2411_09600/QueueLatency.lean) and
    [`Errata.lean`](Papers/arxiv_2411_09600/Errata.lean)): Branching on $Q^{t-1}_{u,s} \neq 0$ yields
    `preSlotWaitingClock q ΔT k = (k : ℝ) * ΔT` at the completion slot $k = t^* - t^0$.

## Source & Attribution

- **Title**: *Latency Optimization in LEO Satellite Communications with Hybrid Beam Pattern and Interference Control*
- **Author(s)**: Qianqian Zhang, Ye Hu, Minchae Jung
- **Copyright**: Copyright © 2024 Qianqian Zhang, Ye Hu, Minchae Jung (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2411.09600> (`arXiv:2411.09600v1`,
  `LEO_satellite_multi-beam.tex`); arXiv cs.IT / cs.LG / math.IT
  (2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/>
  (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2411_09600.lean` and
  `Papers/arxiv_2411_09600/*.lean`) and companion `README.md` is an
  AI-generated mathematical formalization adapted from the source preprint. Mathematical
  definitions, statements, and proofs have been translated and formalized in Lean 4, with
  compiled-source discrepancies and repaired formulations documented in `## Formalization Notes`.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verification & Axioms**: All modules compile with `0` errors, `0` warnings, and `0` `sorry`s,
  proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalized Scope**:
  - **Section II-A & II-B (`ChannelAndInterference.lean`)**: 3D Euclidean ECI off-axis geometry
    (`offAxisAngle`), ITU-R S.1528 transmitter radiation pattern (`txGainDb`) and ITU-R S.465-6
    receiver radiation pattern (`rxGainDb`) with dBi-to-linear conversion, transition continuity,
    and sidelobe antitonicity, free-space path loss (`freeSpacePathLoss`), downlink channel gain
    (`channelGain`) and beam-index invariance under perfect alignment, intra-satellite and
    inter-satellite co-channel interference (`intraSatelliteCci`, `interSatelliteCci`), downlink
    SINR (`downlinkSinr`), Shannon downlink rate (`downlinkRate`), and equivalent power flux
    density (`beamChannelEpfd`, `totalSatelliteEpfd`, `power_le_of_totalSatelliteEpfd_le`).
  - **Section II-C (`QueueLatency.lean`)**: Single-slot FIFO transmission (`transmittedLoad`),
    buffer queue recurrence (`remainingQueue`, `queueTrajectory`), cumulative data conservation,
    monotonicity in initial queue and antitonicity in service rate, soft handover conservation
    across satellites (`handoverTransfer`), time-to-live compliance (`WithinTTL`), waiting clock
    dynamics (`waitingClock`, `preSlotWaitingClock`), completion slots (`completionSlot`), and
    total buffer latency (`bufferLatency`, `totalBufferLatency`).
  - **Section III-A (`BeamAssociation.lean`)**: Beam-UT association cardinality bounds
    (`card_beamUtPairs_le`, `card_servedUts_le`, `card_servedUts_eq_of_injective`), latency-weighted
    $K$-means clustering in 3D Euclidean space (`weightedClusterWCSS`, `weightedCentroid`,
    `weightedPartitionWCSS`) with the weighted Pythagorean centroid identity, unique centroid
    optimality, weighted Voronoi reassignment optimality, and weighted Lloyd one-step WCSS
    descent, highest-latency cluster representative selection (`selectHighestLatencyUt`), and
    proportional beam power allocation (`proportionalBeamPower`).
  - **Section II-D & Section IV (`OptimizationAndBaselines.lean`)**: Mixed-integer downlink
    resource allocation problem (`DownlinkSchedule`, `PowerSumConstraint`,
    `PowerNonnegConstraint`, `EpfdConstraint`, `ChannelCapConstraint`, `BeamSingleUtConstraint`,
    `IsFeasibleSchedule`), feasibility monotonicity under resource budgets, global discrete
    minimizer existence (`exists_min_schedule_in_finset`, `exists_min_beamUt_schedule`), 240-
    satellite Walker Delta constellation configuration (`paperConstellationConfig`), full frequency
    reuse (`fullFrequencyReusePower`) and single-channel (`singleChannelPower`) baselines,
    analytical throughput/latency scaling laws with respect to neighboring satellites, EPFD caps,
    transmit power, and served user count, and an explicit 3D ECI feasibility witness
    (`exists_feasible_3d_schedule_witness`).
  - **Section III-B (`GraphAllocation.lean`)**: Bipartite beam-channel allocation graph on
    `SimpleGraph (Fin B ⊕ Fin M)` (`BeamChannelGraph`), two-round message passing
    (`aggregateChannelCciMsg`), strict concavity of single-link Shannon rate
    (`strictConcaveOn_linkRateOfPower`), concavity of fixed-interference sum rate, slack-augmented
    constraint-coupled Lagrangian dual decomposition (`mem_powerEpfdCoupledSet_iff`,
    `powerEpfd_weak_duality`, `concaveOn_powerEpfdDual`), sigmoid and degree-masked softmax
    policies (`sigmoid`, `maskedSoftmax`), graph generation algorithms (`literalAlgorithm1`,
    `repairedGraphGeneration`) preserving per-beam channel aggregation caps, and normalized
    output probability distributions (`indepGraphProb`, `disjointStepEdgeProb`, `expectedLatency`).
  - **Compiled-Source Discrepancies (`Errata.lean`)**: Compiling counterexamples on genuine
    carriers and sharp amended theorems for four compiled-source discrepancies in `arXiv:2411.09600v1`.
- **Out of Formal Scope**:
  - Empirical Monte Carlo / neural-network training curves and MATLAB simulation plots in
    Section IV (`Figs. 3–5`) and neural network parameter optimization over $\boldsymbol{\alpha},
    \boldsymbol{\eta}$ in Section III-B.3 are numerical experiments and heuristic training
    procedures rather than deductive mathematical theorems.
  - Commented-out draft blocks inside `\begin{comment}...\end{comment}` in
    `LEO_satellite_multi-beam.tex` (lines 183–251 and 489–500) are uncompiled draft text and are
    excluded from formalization.

## Section-to-Module Mapping

| Source Section / Item (`LEO_satellite_multi-beam.tex`, `arXiv:2411.09600v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. II-A & II-B (`\label{equ_rate}`, Fig. `\ref{beam}`) | [`ChannelAndInterference.lean`](Papers/arxiv_2411_09600/ChannelAndInterference.lean) | `offAxisAngle`, `txGainDb`, `rxGainDb`, `freeSpacePathLoss`, `channelGain`, `intraSatelliteCci`, `interSatelliteCci`, `downlinkSinr`, `downlinkRate`, `beamChannelEpfd`, `totalSatelliteEpfd`, `power_le_of_totalSatelliteEpfd_le` |
| Sec. II-C | [`QueueLatency.lean`](Papers/arxiv_2411_09600/QueueLatency.lean) | `transmittedLoad`, `remainingQueue`, `queueTrajectory`, `handoverTransfer`, `WithinTTL`, `waitingClock`, `preSlotWaitingClock`, `completionSlot`, `bufferLatency`, `totalBufferLatency` |
| Sec. III-A (Fig. `\ref{node}`) | [`BeamAssociation.lean`](Papers/arxiv_2411_09600/BeamAssociation.lean) | `IsSingleUtPerBeam`, `card_beamUtPairs_le`, `card_servedUts_le`, `weightedClusterWCSS`, `weightedCentroid`, `weightedClusterWCSS_eq_centroid_add`, `weightedPartitionWCSS_lloydStep_le`, `selectHighestLatencyUt`, `proportionalBeamPower` |
| Sec. II-D (`\label{equsOpt}`–`\label{con_beamchannel}`) & Sec. IV (Figs. `\ref{rate_neighSate}`–`\ref{latency}`) | [`OptimizationAndBaselines.lean`](Papers/arxiv_2411_09600/OptimizationAndBaselines.lean) | `DownlinkSchedule`, `IsFeasibleSchedule`, `scheduleSlotRate`, `scheduleQueue`, `scheduleTotalLatency`, `exists_min_beamUt_schedule`, `paperConstellationConfig`, `fullFrequencyReusePower`, `singleChannelPower`, `exists_feasible_3d_schedule_witness` |
| Sec. III-B (Fig. `\ref{node}`, `Algorithm 1` `\label{algo}`) | [`GraphAllocation.lean`](Papers/arxiv_2411_09600/GraphAllocation.lean) | `BeamChannelGraph`, `toSimpleGraph_isBipartite`, `aggregateChannelCciMsg`, `strictConcaveOn_linkRateOfPower`, `powerEpfd_weak_duality`, `concaveOn_powerEpfdDual`, `maskedSoftmax`, `repairedGraphGeneration_degree_le`, `sum_indepGraphProb_eq_one` |
| Formalization notes | [`Errata.lean`](Papers/arxiv_2411_09600/Errata.lean) | `erratum_literalEdgeProb_gt_one`, `erratum_literalGraphProb_sum_ne_one`, `erratum_literalAlgorithm1_skips_channels`, `erratum_waitingClock_off_by_one_slot` |
| Umbrella export | [`../arxiv-2411.09600.lean`](Papers/arxiv_2411_09600/Umbrella.lean) | Re-exports all six modules under `Papers.arxiv_2411_09600` |
