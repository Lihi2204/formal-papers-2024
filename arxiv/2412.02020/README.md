# Stability of Hypergraph Invariants and Transformations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tom Needham and Ethan Semrad, *Stability of Hypergraph Invariants and
Transformations* (`arXiv:2412.02020v1`, `CC0 1.0`).

## Formalization Notes

Verified mathematical discrepancies encountered while formalizing Tom Needham and Ethan Semrad,
*Stability of Hypergraph Invariants and Transformations* (`arXiv:2412.02020v1`), together with
compiling Lean counterexamples and amended statements in `Papers.arxiv_2412_02020`.

### 1. Normalization of `d_{\mathcal{B}}` in Definition 3.4 and Theorem 2

- **Source location**: `main_body.tex` (`arXiv:2412.02020v1`),
  Section 3.3, Definition 3.4 (lines 452–454) and Theorem 2 (line 460).
- **Note**: Definition 2.1 defines
  $d_{\mathcal{N}}(N, N') = \frac{1}{2} \inf_R \mathrm{dis}_{\mathcal{N}}(R)$ and Definition
  2.13 defines
  $d_{\mathcal{H}}(H, H') = \frac{1}{2} \inf_{S, T} \mathrm{dis}_{\mathcal{H}}(S, T)$, whereas
  Definition 3.4 defines
  $d_{\mathcal{B}}(N, N') = \min_{R \in \mathcal{R}_{\mathcal{B}}} \mathrm{dis}_{\mathcal{N}}(R)$
  without the $\frac{1}{2}$ factor. Under this unscaled normalization, the identity
  $d_{\mathcal{H}}(H, H') = d_{\mathcal{B}}(\mathsf{B}(H), \mathsf{B}(H'))$ in
  Theorem 2 differs by a factor of $2$.
- **Lean counterexample**: `not_hypernetworkDist_eq_labeledNetworkDistRaw` in
  [Graphification.lean](Papers/arxiv_2412_02020/Graphification.lean) exhibits the $1 \times 1$ hypernetworks
  `bipartiteCounterexampleLeft` (weight $0$) and `bipartiteCounterexampleRight` (weight $2$), for
  which $d_{\mathcal{H}} = 1 \ne 2 = d_{\mathcal{B}}^{\mathrm{raw}}$.
- **Formalized statement**: `two_mul_hypernetworkDist_eq_labeledNetworkDistRaw` establishes
  $2\, d_{\mathcal{H}}(H_1, H_2) = d_{\mathcal{B}}^{\mathrm{raw}}(\mathsf{B}(H_1), \mathsf{B}(H_2))$,
  and `hypernetworkDist_eq_labeledNetworkDist` (with the $\frac{1}{2}$ factor restored in
  `labeledNetworkEDist`) recovers the exact isometry.

### 2. Intermediate Proof Inequality in Corollary 3.8

- **Source location**: `main_body.tex` (`arXiv:2412.02020v1`),
  Section 3.4, Proof of Corollary 3.8 (line 560).
- **Note**: Corollary 3.8 correctly states that the clique expansion
  $\mathsf{Q}$ and line graph $\mathsf{L}$ maps are $1$-Lipschitz ($d_{\mathcal{N}}(\mathsf{Q}(H),
  \mathsf{Q}(H')) \le d_{\mathcal{H}}(H, H')$). However, the proof asserts the intermediate bound
  $d_{\mathcal{N}}(\mathsf{Q}(H), \mathsf{Q}(H')) \le d_{\mathcal{N}}(\mathsf{A_n}(H),
  \mathsf{A_n}(H'))$, which does not hold in general because taking the maximum over chains of
  arbitrary length can strictly collapse distinct clique-expansion distances.
- **Lean counterexample**: `not_cliqueGraph_dist_le_nodeAffinityGraph_dist` in
  [Graphification.lean](Papers/arxiv_2412_02020/Graphification.lean) uses the $3 \times 2$ hypernetworks
  `cliqueVsAffinityLeft` (incidence matrix $[[1, 0], [1, 1], [0, 1]]$) and
  `cliqueVsAffinityRight` (all-$1$ matrix), where both node-affinity networks are identically $1$
  so $d_{\mathcal{N}}(\mathsf{A_n}(H), \mathsf{A_n}(H')) = 0$, while
  $d_{\mathcal{N}}(\mathsf{Q}(H), \mathsf{Q}(H')) \ge \frac{1}{2}$.
- **Amended proof / statement**: Corollary 3.8 holds and is proved directly from
  the definition of $\mathsf{Q}$ and $\mathsf{L}$ in `networkEDist_cliqueGraph_le`,
  `networkDist_cliqueGraph_le`, `networkEDist_lineGraph_le`, and `networkDist_lineGraph_le`.

### 3. Equality in Theorem 4 and Omitted $0$ in Table 1

- **Source location**: `main_body.tex` (`arXiv:2412.02020v1`),
  Section 4.1, Theorem 4 (local-matching identity, line 670), and Table 1 (line 723).
- **Discrepancy (a — Local-matching identity in Theorem 4)**: The first display of Theorem 4 states equality
  $d_{\mathcal{H}}(H, H') = \frac{1}{2} \min_{S \in \mathcal{R}(X, X')} \max_{(x, x') \in S}
  F_n(x, x')$. Because $F_n(x, x')$ minimizes over $T \in \mathcal{R}(Y, Y')$ independently for each
  pair $(x, x') \in S$ whereas $d_{\mathcal{H}}$ uses a single correspondence $T$, the right-hand
  side is in general strictly smaller than $d_{\mathcal{H}}(H, H')$.
- **Lean counterexample**: `not_hypernetworkDist_eq_localNodeMatchLowerBound` in
  [Invariants.lean](Papers/arxiv_2412_02020/Invariants.lean) constructs the $2 \times 2$ hypernetworks
  `eqnLocalCounterexampleLeft` ($[[1, 0], [0, 1]]$) and `eqnLocalCounterexampleRight`
  ($[[1, 0], [1, 0]]$), for which `localNodeMatchLowerBound` vanishes while $d_{\mathcal{H}} = 1 / 2$.
- **Formalized statement**: `localNodeMatchLowerBound_le_hypernetworkDist` establishes the inequality
  $\frac{1}{2} \min_S \max_{(x, x') \in S} F_n(x, x') \le d_{\mathcal{H}}(H, H')$, and all subsequent
  invariant lower bounds in Theorem 4 hold intact.
- **Discrepancy (b — Table 1)**: In Example 4.3, the
  `Hypernetwork Spectrum Set` row of Table 1 lists $\{0.2, 0.4, 0.6, 0.8\}$ and
  $\{0.1, 0.3, 0.5, 0.7\}$, omitting $0$ despite zero entries in the incidence matrices of Figure
  7 (proved in `hypernetworkSpec_exampleLeft` and
  `hypernetworkSpec_exampleRight`). Including $0$ leaves
  $d_{\mathrm{Haus}}^{\mathbb{R}}(\mathbf{Spec}(H), \mathbf{Spec}(H')) = 0.1$ and the bound $0.05$
  (`half_hausdorffDist_spec_example`) unchanged.

### 4. Factor of $2$ in Dowker Persistence Stability (Theorem 5 and Example 4.8)

- **Source location**: `main_body.tex` (`arXiv:2412.02020v1`),
  Section 4.2, Theorem 5 (lines 842–848) and Example 4.8 (lines 859–861).
- **Note**: Theorem 5 states
  $d_I(PH_k(\mathfrak{D}_H^*), PH_k(\mathfrak{D}_{H'}^*)) \le d_{\mathcal{H}}(H, H')$. However,
  in the mapping characterization (Proposition 2.17, line 344), $d_{\mathcal{H}}(H, H')$ carries a
  factor of $\frac{1}{2}$ in front of the infimum of functional distortions and codistortions, so a
  pair of maps achieving $d_{\mathcal{H}}(H, H') = \eta$ only guarantees functional distortion and
  codistortion $2 \eta$. Consequently, the Dowker filtration shifts by $2\, d_{\mathcal{H}}(H, H')$
  rather than $d_{\mathcal{H}}(H, H')$. Likewise, in Example 4.8, the source quotes $0.10$ as a
  lower bound on $d_{\mathcal{H}}(H, H')$ from the exact interleaving distance $d_I = 0.1$, whereas
  the repaired inequality gives $0.05 \le d_{\mathcal{H}}(H, H')$ (`dowker_bound_example` in
  [DowkerExample.lean](Papers/arxiv_2412_02020/DowkerExample.lean)).
- **Lean counterexample**: `not_realInterleavingDist_dowker_le_hypernetworkEDist` and
  `hypernetworkDist_lt_toReal_realInterleavingDist_dowkerCounterexample` in
  [DowkerPersistence.lean](Papers/arxiv_2412_02020/DowkerPersistence.lean) prove that for the $1 \times 1$ hypernetworks
  `dowkerCounterexampleLeft` (weight $0$) and `dowkerCounterexampleRight` (weight $1$) and any field
  $\mathbb{F}$, $d_{\mathcal{H}} = \frac{1}{2}$ (`hypernetworkDist_dowkerCounterexample`) whereas the
  degree-$0$ interleaving distance is $d_I = 1$ (`realInterleavingDist_dowkerCounterexample`).
- **Formalized statement**: `realInterleavingDist_dowkerNodePersistence_le` and
  `realInterleavingDist_dowkerEdgePersistence_le` (plus real-valued variants
  `toReal_realInterleavingDist_dowkerNodePersistence_le` and
  `toReal_realInterleavingDist_dowkerEdgePersistence_le`) establish the sharp bound
  $d_I(PH_k(\mathfrak{D}_H^*), PH_k(\mathfrak{D}_{H'}^*)) \le 2\, d_{\mathcal{H}}(H, H')$.

### 5. Network Boundedness Hypothesis in Theorem 7

- **Source location**: `main_body.tex` (`arXiv:2412.02020v1`),
  Section 5.1, definition of $\mathrm{Haus}(X)$ and Theorem 7
  (lines 916–931).
- **Note**: For a general network $N = (X, \omega)$, Theorem 7
  defines $\mathrm{Haus}(X) = \{A \subset X \mid \sup_{x, y \in A} \omega(x, y) < \infty\}$ and
  states $d_{\mathcal{N}}(\mathrm{Haus}(N), \mathrm{Haus}(N')) \le d_{\mathcal{N}}(N, N')$ without
  assuming boundedness of $\omega$ and $\omega'$ (unlike the hypernetwork setup at line 995, which
  explicitly imposes boundedness of $\omega$ and $\omega'$). On an unbounded network, two nonempty
  subsets $A, B \in \mathrm{Haus}(X)$ can each have bounded self-kernel on $A \times A$ and
  $B \times B$ while $\sup_{x \in A} \inf_{y \in B} \omega(x, y) = +\infty$, so
  $\omega_{\mathrm{Haus}}(A, B)$ fails to be real-valued (the metric-space case in
  Theorem 6 avoids this via the triangle inequality).
- **Lean counterexample**: `unbounded_networkHaus_not_bddAbove` in
  [CostStability.lean](Papers/arxiv_2412_02020/CostStability.lean) constructs the network on $\mathbb{N} \sqcup \{()\}$ with
  $\omega(\mathrm{inl}\ n, \mathrm{inr}\ ()) = n$ and $0$ otherwise, together with nonempty subsets
  $A = \mathrm{range}(\mathrm{inl})$ and $B = \{\mathrm{inr}\ ()\}$ both satisfying
  $A, B \in \mathrm{Haus}(X)$ (kernel identically $0$ on $A \times A$ and $B \times B$), for which
  $\{\inf_{y \in B} \omega(x, y) \mid x \in A\} = \mathbb{N}$ is not bounded above.
- **Formalized statement**: `networkEDist_networkHausdorffMap_le`,
  `networkDist_networkHausdorffMap_le_of_ne_top`, and `networkDist_networkHausdorffMap_le` include
  `N.IsBounded` and `N'.IsBounded` (matching the boundedness hypothesis imposed for hypernetworks at
  line 995), with standard nonempty-subset Hausdorff hyperspace conventions.

## Source & Attribution

- **Title**: *Stability of Hypergraph Invariants and Transformations*
- **Author(s)**: Tom Needham, Ethan Semrad
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2412.02020 (`arXiv:2412.02020v1`); arXiv math.MG (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from `arXiv:2412.02020v1`. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All results are formalized under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero external `megatheorem`s.
- All paper-specific definitions, theorems, instances, and examples live in namespace
  `Papers.arxiv_2412_02020`, exported by `Papers.arxiv_2412_02020` (`Papers/arxiv-2412.02020.lean`).
- Reusable order-free simplicial precomplex homology (`PreAbstractSimplicialComplex.precomplexHomologyOrderFree`),
  covariant/contravariant contiguity interleaving stability, and the functorial Dowker theorem for
  binary relations reside in `PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityHomology`
  and `PaperLib.AlgebraicTopology.SimplicialComplex.DowkerTheorem`.
- Five mathematical discrepancies identified in `arXiv:2412.02020v1` during formalization (scaling
  factors in Definition 3.4 / Theorem 2 and Theorem 5 / Example 4.8, an intermediate proof
  step in Corollary 3.8, equality vs inequality in Theorem 4 and omitted `0` in
  Table 1, and network boundedness in Theorem 7) are documented with
  amended statements and compiling Lean counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | [Hypernetwork.lean](Papers/arxiv_2412_02020/Hypernetwork.lean) | `Network`, `Hypernetwork`, `Hypernetwork.ofHypergraph`, `Hypernetwork.ofIncidenceWeightedHypergraph`, `WeightedHypergraph`, `Hypernetwork.StrongIso`, `Hypernetwork.WeakIso`, `networkEDist`, `hypernetworkEDist`, `instEMetricSpaceHypernetworkQuot`, `instMetricSpaceBoundedNonemptyHypernetworkQuot`, `hypernetworkMapEDist_eq_hypernetworkEDist` |
| Section 3 | [Graphification.lean](Papers/arxiv_2412_02020/Graphification.lean) | `FiniteNetwork`, `FiniteHypernetwork`, `exists_weakIso_lift_hypernetwork`, `bipartiteGraph`, `cliqueGraph`, `lineGraph`, `LabeledBipartiteNetwork`, `bipartiteEquiv`, `hypernetworkEDist_eq_labeledNetworkEDist`, `two_mul_hypernetworkDist_eq_labeledNetworkDistRaw`, `NodeChain`, `EdgeChain`, `nodeAffinityGraph`, `edgeAffinityGraph`, `networkDist_nodeAffinityGraph_le`, `networkDist_cliqueGraph_le`, `networkDist_lineGraph_le`, `neg_nodeAffinity_le_max` |
| Sections 2 & 3.4 (Definition 2.6, Example 3.11) | [AffinityExample.lean](Papers/arxiv_2412_02020/AffinityExample.lean) | `exampleHypergraph`, `exampleWeightedHypergraph`, `exampleIncidenceWeightedHypergraph`, `strongIso_exampleWeightedHypergraph`, `exampleAffinityChain`, `energy_exampleAffinityChain`, `nodeAffinity_exampleLeft_zero_four`, `exampleAffinityMatrix`, `nodeAffinity_exampleLeft_eq` |
| Section 4.1 | [Invariants.lean](Papers/arxiv_2412_02020/Invariants.lean) | `hypernetworkCap`, `nodeCap`, `edgeCap`, `nodeRad`, `edgeRad`, `hypernetworkSpec`, `nodeSpec`, `edgeSpec`, `corrMinMax`, `localNodeMatchLowerBound_le_hypernetworkDist`, `localNodeSpecDist_le_hypernetworkDist`, `half_abs_hypernetworkCap_le_hypernetworkDist`, `hypernetworkCap_eq_of_weakIso`, `exampleHypernetworkLeft`, `exampleHypernetworkRight`, `node_bound_example`, `edge_bound_example` |
| Section 4.2 | [DowkerPersistence.lean](Papers/arxiv_2412_02020/DowkerPersistence.lean) | `dowkerRelation`, `dowkerNodeComplex`, `dowkerEdgeComplex`, `dowkerNodePersistence`, `dowkerEdgePersistence`, `dowkerNodePersistenceIsoEdge`, `dowker_contiguity_stability`, `realInterleavingDist_dowkerNodePersistence_le`, `realInterleavingDist_dowkerEdgePersistence_le`, `realInterleavingDist_dowkerCounterexample` |
| Section 4.2 (Example 4.8) | [DowkerBarcodeHelpers.lean](Papers/arxiv_2412_02020/DowkerBarcodeHelpers.lean), [DowkerExample.lean](Papers/arxiv_2412_02020/DowkerExample.lean) | `h0ThreeIntervalIso`, `dowkerNodePersistenceExampleLeftIso`, `dowkerNodePersistenceExampleRightIso`, `dowkerEdgePersistenceExampleLeftIso`, `dowkerEdgePersistenceExampleRightIso`, `realInterleavingDist_dowkerExample`, `dowker_bound_example` |
| Section 5 | [CostStability.lean](Papers/arxiv_2412_02020/CostStability.lean) | `Network.HausSet`, `networkHausdorffMap`, `networkEDist_networkHausdorffMap_le`, `Network.ofMetricSpace`, `networkEDist_ofMetricSpace_closedBoundeds_le`, `correspondenceEGHDist_closedBoundeds_le`, `ghDist_nonemptyCompacts_le`, `hypernetworkHausdorffMap`, `hypernetworkEDist_hypernetworkHausdorffMap_le`, `Hypernetwork.IsNNCC`, `hypernetwork_isBounded_of_tendsto`, `hypernetwork_isNNCC_of_tendsto`, `isNNCC_unitIntervalSq_via_stability` |
