# The Flying Sidekick Traveling Salesman Problem with Multiple Drops (`arXiv:2403.18091v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, split algorithm, complexity bounds, route
translations, local search neighborhoods, heuristic dynamics, and Euclidean benchmarks of
Schaumann et al. (`arXiv:2403.18091v4`).

## Formalization Notes

The notes below record minor statement discrepancies between prose conventions, displayed equations, and
pseudocode in the compiled LaTeX source of Sarah K. Schaumann, Abhishake Kundu, Juan C. Pina-Pardo,
Matthias Winkenbach, Ricardo A. Gatica, Stephan M. Wagner, and Timothy I. Matis, *"The Flying
Sidekick Traveling Salesman Problem with Multiple Drops: A Simple and Effective Heuristic
Approach"* (`arXiv:2403.18091v4`, 2024-03-26), together with the corresponding Lean 4 definitions
and counterexamples in `Papers.arxiv_2403_18091`.

### 1. Carried-Transit Case ($k = i$) in Equation (2) and Definition 2

- **Source location (`arXiv:2403.18091v4`)**:
  - `02_Mainmatter/2_Literature_Review.tex`, line 56 (Section 3, Problem Definition): states
    that the truck can carry the drone and all packages with no restriction on its travel time or
    distance, whereas the flight endurance limit $E$ applies to drone flights.
  - `02_Mainmatter/3_Heuristic.tex`, lines 66–68 (Definition 1) and lines 183–200
    (Algorithm 1): when $k = i$, the drone is carried by the truck throughout $(i, \dots, j)$,
    and Step 5 of Algorithm 1 relaxes $T_{i+1} \gets T_i + t_{i,i+1}$ unconditionally without
    imposing $t_{i,i+1} \le E$.
  - `02_Mainmatter/3_Heuristic.tex`, line 214 (Equation (2)) and
    `03_Backmatter/appendices.tex`, lines 22–24 (Definition 2): write
    $$c_{i,j} = \min \{ c_{i,j}^k : i \le k < j \land k \le i + D \land c_{i,j}^k \le E \}$$
    without separating the carried case $k = i$ from drone sorties $k > i$.
- **Note**: When a truck edge exceeds the drone flight endurance ($t_{i,i+1} > E$), the
  literal comprehension $c_{i,j}^k \le E$ excludes $k = i$ even though the drone is carried by the
  truck with zero airtime, leaving $\{k : i \le k < i+1 \land k \le i+D \land c_{i,i+1}^k \le E\}$
  empty while Algorithm 1 (`Step 5`) still relaxes $(i, i+1)$ unconditionally.
- **Formalization & counterexample**:
  - `Papers.arxiv_2403_18091.IsPartitionNode` (`ArcTimes.lean`) follows Section 3, Definition 1,
    and Algorithm 1 by exempting $k = i$ from $k \le i + D$ and $c_{i,j}^k \le E$, while
    `Papers.arxiv_2403_18091.IsLiteralEq2PartitionNode` records the literal comprehension of
    Equation (2) (with equivalence proved when $c_{i,j}^i \le E$ in
    `isLiteralEq2PartitionNode_iff_isPartitionNode`).
  - `Papers.arxiv_2403_18091.literalEq2_empty_on_singleCustomer_longEdge` (`Benchmark.lean`)
    constructs a single-customer planar Euclidean instance (`longEdgeLocations`: depot at $(0,0)$,
    customer at $(10,0)$, truck speed $1$, drone speed $2$, $D = 1$, $E = 2$) where no $k$
    satisfies `IsLiteralEq2PartitionNode` on $(0, 1)$, whereas `IsPartitionNode` and the MD-SPP
    formulation yield completion time $20$ via carried truck transit.

### 2. Depot-to-Depot Sorties Between Tour Indices `0` and `n + 1` (Section 3 vs. Algorithm 1)

- **Source location (`arXiv:2403.18091v4`)**:
  - `02_Mainmatter/2_Literature_Review.tex`, lines 61–63 (Section 3, Problem Definition):
    line 61 states that the truck and drone may depart from and return to the depot together or
    independently, while line 63 states that launch and rendezvous points are confined to the depot
    or customer locations and must be different (so the truck does not stop and wait for the drone
    at the same location).
  - `02_Mainmatter/3_Heuristic.tex`, lines 66–68 (Definition 1), lines 136–138
    (MD-SPP formulation), and lines 181–200 (Algorithm 1): re-index the closed TSP tour as
    $\sigma = (0, 1, \dots, n, n+1)$ where both $0$ and $n + 1$ denote the physical depot, and
    evaluate candidate sorties with launch index $i = 0$ and recovery index $j = n + 1$ (including
    $k = n$, where $\alpha_{\mathrm{T}} = t_{0,n+1} = 0$).
- **Note**: Because tour positions $0$ and $n + 1$ share the same physical depot location,
  any single sortie spanning $(0, \dots, n+1)$ has identical physical launch and recovery location
  `0`; in particular, when $k = n$ (`j = k + 1`), the drone serves all $n$ customers from the depot
  and returns to the depot while the truck remains at the depot ($t_{0,n+1} = 0$).
- **Formalization & counterexample**:
  - `Papers.arxiv_2403_18091.FstspLeg.IsFeasible` (`ProblemDef.lean`) permits depot-to-depot
    sorties (`u ≠ v ∨ u = 0`) while prohibiting same-customer launch and recovery, so that every
    MD-SPP tour partition translates to a feasible synchronized route
    (`isFeasibleFstspRoute_partitionToFstspRoute` in `RouteBridge.lean`). Alongside it,
    `Papers.arxiv_2403_18091.FstspLeg.HasDistinctEndpoints` (`ProblemDef.lean`) captures strict
    physical-location inequality `u ≠ v`, and `hasDistinctEndpoints_of_mem_partitionToFstspRoute` /
    `hasDistinctEndpoints_of_two_le_length` (`RouteBridge.lean`) prove that every leg satisfies
    `HasDistinctEndpoints` whenever no single sortie spans $0$ to $n + 1$ (in particular whenever
    $|P| \ge 2$).
  - `Papers.arxiv_2403_18091.depot_roundtrip_sortie_optimal_on_singleCustomer` (`Benchmark.lean`)
    exhibits a single-customer planar Euclidean instance (`unitEdgeLocations`: depot at $(0,0)$,
    customer at $(1,0)$, truck speed $1$, drone speed $2$, $D = 1$, $E = 10$) where the unique
    optimal MD-SPP partition `[⟨0, 1, 2⟩]` achieves completion time $1 < 2$ via the depot-to-depot
    sortie `FstspLeg.sortie 0 0 [0] []`, which satisfies `FstspLeg.IsFeasible` (`u = 0`) while not
    satisfying `FstspLeg.HasDistinctEndpoints`.

## Source & Attribution

- **Title**: *The Flying Sidekick Traveling Salesman Problem with Multiple Drops: A Simple and Effective Heuristic Approach*
- **Author(s)**: Sarah K. Schaumann, Abhishake Kundu, Juan C. Pina-Pardo, Matthias Winkenbach, Ricardo A. Gatica, Stephan M. Wagner, Timothy I. Matis
- **Copyright**: Copyright © 2024 Sarah K. Schaumann, Abhishake Kundu, Juan C. Pina-Pardo, Matthias Winkenbach, Ricardo A. Gatica, Stephan M. Wagner, Timothy I. Matis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18091 (`arXiv:2403.18091v4`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, lemmas, algorithms, and corollaries are proved **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
external megatheorems, inside `namespace Papers.arxiv_2403_18091`.

- **Formalized in full (Sections 3–4 and Appendix A)**:
  - Synchronized truck-and-drone FSTSP-MD problem model (Section 3) on
    planar Euclidean locations `EuclideanSpace ℝ (Fin 2)` and customer tours `Equiv.Perm (Fin n)`,
    accounting for maximum drone drops $D$, flight endurance $E$, and hover-wait synchronization.
  - Complete forward-moving multi-drop arc enumeration count
    $\sum_{i=0}^{n}\sum_{j=i+1}^{n+1} 2^{j-i-1} = 2^{n+2} - n - 3$ and $\Theta(2^n)$ /
    $\mathcal{O}(2^n)$ scaling (Proposition 2).
  - Coordinated arc times $c_{i,j}^k$ (Equation (1)), partition nodes
    (Definition 1), optimal partition nodes (Definition 2),
    minimum arc times $c_{i,j}$ (Equation (2)), and the Multi-Drop Shortest Path Problem
    (MD-SPP).
  - The $\mathcal{O}(n^3)$ nested-loop dynamic-programming split procedure (Algorithm 1),
    incremental arc-time accumulators $(a_i, \alpha_{\mathrm{D}}, \alpha_{\mathrm{T}})$, upper-bound
    and absorbing-stability invariants (Lemma 1), sequential shortest-path
    relaxations (Lemma 2), exact optimality $T_{n+1} = \delta(0, n+1)$, and
    exact candidate count $\sum_{i=0}^{n}\sum_{j=i+1}^{n+1}(j-i) = \frac{(n+1)(n+2)(n+3)}{6} =
    \Theta(n^3)$ (Proposition 1).
  - Tight segment-count bound $|P| \le n + 1$ and truck-only equality characterization when
    $|P| = n + 1$ (Corollary 1, `03_Backmatter/appendices.tex`, lines 65–67).
  - Exact route translation from MD-SPP tour partitions to feasible synchronized FSTSP-MD leg
    sequences, together with uniqueness of the generating TSP tour (`02_Mainmatter/3_Heuristic.tex`,
    line 97).
  - Local search operators (`1-p` relocate, `2-p` swap, `2-opt` reversal), $\mathcal{O}(n^2)$
    neighborhood bounds, small/big perturbation mechanisms, and iterative MD-SPP-H best-so-far
    monotonicity (MD-SPP-H heuristic, Section 4.3), plus eight-customer planar Euclidean
    benchmarks (illustrative 8-customer example and partition-node table/figure).
- **Empirical sections (Sections 5–6 and Appendices B–E)**:
  - Sections 5–6 and Appendices B–E report numerical experiments comparing Java 8 / Concorde / HPC
    runs on instances of up to 250 customers; their relative percentage-difference and
    completion-time-savings metric (`relativeSavingsPct`) is formalized in `TourSearch.lean` and
    instantiated on `fig1Locations` in `Benchmark.lean`, while empirical benchmark tables and solver
    timings are outside formal scope.

Minor statement discrepancies between prose conventions, Equation (2), and Algorithm 1 (together
with planar Euclidean counterexamples) are documented in `## Formalization Notes`.

## Module Layout

| File | Description |
|:--- |:--- |
| `Papers/arxiv-2403.18091.lean` | Umbrella module re-exporting all formalization leaves |
| `Papers/arxiv-2403.18091/ProblemDef.lean` | FSTSP-MD synchronized route model (Section 3) and $2^{n+2}-n-3$ arc-enumeration complexity (Proposition 2) |
| `Papers/arxiv-2403.18091/ArcTimes.lean` | Coordinated arc times $c_{i,j}^k$ (Equation (1)), partition nodes (Definition 1), optimal partition nodes (Definition 2), and $c_{i,j}$ (Equation (2)) |
| `Papers/arxiv-2403.18091/ShortestPath.lean` | MD-SPP formulation, shortest-path distances $\delta(0,r)$, Bellman substructure, and $|P| \le n + 1$ truck-only characterization (Corollary 1) |
| `Papers/arxiv-2403.18091/SplitAlgorithm.lean` | Nested-loop split algorithm (Algorithm 1), upper-bound and relaxation lemmas (Lemma 1, Lemma 2), exact optimality, and $\mathcal{O}(n^3)$ complexity (Proposition 1) |
| `Papers/arxiv-2403.18091/RouteBridge.lean` | Translation from MD-SPP partitions to feasible `FstspLeg` routes, generating-tour uniqueness, and physical-endpoint distinctness |
| `Papers/arxiv-2403.18091/TourOperators.lean` | `1-p`, `2-p`, and `2-opt` tour operators and $\mathcal{O}(n^2)$ neighborhood bounds (Section 4.3) |
| `Papers/arxiv-2403.18091/TourSearch.lean` | Composite neighborhood, small/big perturbations, MD-SPP-H search trajectory (Section 4.3), `relativeSavingsPct`, and neighbor witnesses |
| `Papers/arxiv-2403.18091/Benchmark.lean` | Eight-customer Euclidean benchmark, end-to-end integration, and Euclidean counterexamples |
