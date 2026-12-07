# The Singular Optimality of Distributed Computation in LOCAL (`arXiv:2411.07011`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Singular Optimality of Distributed Computation in LOCAL*
- **Author(s)**: Fabien Dufoulon, Gopal Pandurangan, Peter Robinson, Michele Scquizzato
- **Copyright**: \Copyright{Fabien Dufoulon, Gopal Pandurangan, Peter Robinson, and Michele Scquizzato}
- **Source**: https://arxiv.org/abs/2411.07011 (`arXiv:2411.07011v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all 11 compiled definitions, propositions, lemmas, theorems, and corollaries
in `main.tex` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or literature axioms.

Both the local randomized sparse-neighborhood-cover approach (Section 3) and the global
deterministic gossip-spanner approach (Section 4) are proved end-to-end, including self-contained
formalizations of the cited deterministic gossip 1-local broadcast / multiplicative `O(log n)`-spanner
construction of Haeupler (2015) and deterministic `KT0` leader election of
Kutten–Pandurangan–Peleg–Robinson–Trehan (2015) on sparse spanning subgraphs.

## Theorem Correspondence

Every formalizable compiled item in `main.tex` corresponds 1:1 to a
public declaration in `namespace Papers.arxiv_2411_07011`:

| Source item (`main.tex`) | Lean declaration | Module | Summary |
| :--- | :--- | :--- | :--- |
| Definition (`def:cover`, lines 358–366) | `SparseNeighborhoodCover` | `Model.lean` | Sparse `(κ, W)`-neighborhood cover with depth, vertex-overlap, and `W`-ball coverage bounds |
| Proposition 1 (`prop:broadcastConvergecast`, lines 269–271) | `prop_broadcastConvergecast` | `ClusterPrimitives.lean` | Cluster-tree broadcast and convergecast in `d` rounds and `≤ |C|` messages |
| Proposition 2 (`prop:outsideCommunication`, lines 281–283) | `prop_outsideCommunication` | `BFSExploration.lean` | Augmented outer-boundary cluster tree, broadcast, and convergecast in `O(d)` rounds and `O(|C| + |N(C)|)` messages |
| Proposition 3 (`prop:BFSExploration`, lines 327–329) | `prop_bfsExploration` | `BFSExploration.lean` | Bounded `h`-hop BFS tree exploration in `h^2` rounds and `≤ 2 |C| h` messages |
| Lemma (`lem:smallMaxDegreeOfCover`, lines 379–381) | `lem_smallMaxDegreeOfCover` | `NeighborhoodCoverProb.lean` | Randomized cover vertex overlap `O(κ n^{1/κ} log n)` with probability `≥ 1 - n^{-c}` |
| Lemma (`lem:neighborhoodCover`, lines 390–392) | `lem_neighborhoodCover` | `NeighborhoodCover.lean` | Randomized `(κ, W)`-sparse cover in `O(κ^3 W^2)` rounds and `O(κ^3 W^2 n^{1+1/κ} log n)` messages w.h.p. |
| Theorem (Section 3, lines 403–405) | `thm_randomizedBFS` | `RandomizedBFS.lean` | Randomized `KT1` LOCAL BFS tree in `O(D log n + log^3 n)` rounds and `O(n log^3 n)` messages w.h.p. |
| Corollary (Section 3, lines 416–418) | `cor_randomizedLeader` | `RandomizedLeader.lean` | Randomized `KT1` LOCAL leader election (`ElectsUniqueLeader`) in `O(D log n + log^3 n)` rounds and `O(n log^4 n)` messages w.h.p. |
| Lemma (`lem:haeupler`, lines 445–447) | `lem_haeupler`, `lem_haeupler_kt1` | `DeterministicSpanner.lean` | Deterministic gossip `O(log n)`-spanner (`SimpleGraph.IsMultSpanner`) with `O(n log n)` edges in `O(log^2 n)` rounds |
| Theorem (`thm:deterministicResult`, lines 463–466) | `thm_deterministicResult` | `DeterministicBFS.lean` | Deterministic `KT1` LOCAL BFS tree (`SimpleGraph.IsBFSTree`) in `O(D log n + log^2 n)` rounds and `O(n log^2 n)` messages |
| Corollary (`cor:deterministicLeader`, lines 471–473) | `cor_deterministicLeader` | `DeterministicLeader.lean` | Deterministic `KT1` LOCAL leader election (`ElectsUniqueLeader`) in `O(D log^2 n + log^2 n)` rounds and `O(n log^2 n)` messages |

## Module Architecture

- `Papers/arxiv_2411_07011/Model.lean`: `KT1Protocol`, `GossipProtocol`, `GossipProtocol.toKT1Protocol`, `parentGraph`, `edgeOutputGraph`, `ClusterTree`, and `SparseNeighborhoodCover`.
- `Papers/arxiv_2411_07011/ClusterPrimitives.lean`: `ClusterTreeLocal`, `restrictGraph`, cluster broadcast/convergecast protocols (`prop_broadcastConvergecast`), passivity, and parallel multiplexing.
- `Papers/arxiv_2411_07011/ProtocolCombinators.lean`: `KT1Protocol.{mapOutput, preMap, postMap, carry, multiplexWithTags}` combinators and correctness/message-complexity specifications.
- `Papers/arxiv_2411_07011/BFSExploration.lean`: `augmentedTreeProtocol` (`prop_outsideCommunication`) and `bfsExplorationProtocol` (`prop_bfsExploration`).
- `Papers/arxiv_2411_07011/NeighborhoodCoverProb.lean`: Probabilistic analysis of geometric-rate cluster sampling and high-probability overlap bound (`lem_smallMaxDegreeOfCover`).
- `Papers/arxiv_2411_07011/NeighborhoodCover.lean`: Distributed sparse neighborhood cover protocol `coverConstructionProtocol` and correctness/complexity theorem (`lem_neighborhoodCover`).
- `Papers/arxiv_2411_07011/BFSOnCover.lean`, `BFSOnCoverPhase.lean`, `RandomizedBFS.lean`: BFS exploration over a sparse neighborhood cover (`bfsOnCoverProtocol`, `randomizedBFSProtocol`, `thm_randomizedBFS`).
- `Papers/arxiv_2411_07011/RandomizedLeader.lean`: Randomized candidate sampling and multiplexed cover BFS for leader election (`randomizedLeaderProtocol`, `cor_randomizedLeader`).
- `Papers/arxiv_2411_07011/DeterministicSpanner.lean`: Deterministic gossip 1-local broadcast and multiplicative `O(log n)`-spanner (`haeuplerGossipProtocol`, `haeuplerKT1Protocol`, `lem_haeupler`, `lem_haeupler_kt1`).
- `Papers/arxiv_2411_07011/SpannerBFS.lean`, `DeterministicBFS.lean`: Flooding, topology convergecast, canonical BFS computation, and tree broadcast on the spanner (`bfsViaSpannerProtocol`, `deterministicBFSProtocol`, `thm_deterministicResult`).
- `Papers/arxiv_2411_07011/DetLeaderProto.lean`, `DetLeaderFlood.lean`, `DetLeaderLevel.lean`, `DeterministicLeader.lean`: Deterministic `KT0` fragment-halving leader election over `H` (`detKT0LeaderProtocol`, `detKT0LeaderProtocol_spec`) composed with `haeuplerKT1Protocol` (`deterministicLeaderProtocol`, `cor_deterministicLeader`).
- `Papers/arxiv_2411_07011/Witnesses.lean`: Unconditional non-degenerate intended-domain witnesses on `SimpleGraph.cycleGraph 4` (`witness_sparseNeighborhoodCover`, `witness_all_main_theorems`).

## Upstream Carriers Used

- `Mathlib.Combinatorics.SimpleGraph.*` (`SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.dist`, `SimpleGraph.Walk`, `SimpleGraph.cycleGraph`)
- `CslibFrontier.Combinatorics.SimpleGraph.BFSTree` (`SimpleGraph.IsBFSTree`)
- `CslibFrontier.Combinatorics.SimpleGraph.Spanner` (`SimpleGraph.IsMultSpanner`)
- `CslibFrontier.Combinatorics.SimpleGraph.Metric` (`SimpleGraph.metricBallFinset`)
- `CslibFrontier.Computability.Distributed.LocalGraph.Basic` (`Cslib.Distributed.LocalGraph.ElectsUniqueLeader`)
- `CslibFrontier.Probability.Chernoff` and `CslibFrontier.Probability.PMF.Event`
