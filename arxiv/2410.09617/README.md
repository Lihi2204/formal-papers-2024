# On Turán-Type Problems and the Abstract Chromatic Number (`arXiv:2410.09617v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Turán-Type Problems and the Abstract Chromatic Number* (`main.tex`). All declarations live in `namespace Papers.arxiv_2410_09617` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on discrepancies between literal statements in
`main.tex` (`arXiv:2410.09617v1`, *On Turán-type problems and the
abstract chromatic number*, by Dániel Gerbner, Hilal Hama Karim, and Gaurav Kucheriya) and the
corresponding formalized statements in `namespace Papers.arxiv_2410_09617`. Every
counterexample and amended theorem below is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### Statement Discrepancies and Repairs

#### 1. Non-emptiness hypothesis in `Lemma 1.2` (`main.tex:108–116`)

- **Literal statement vs. proof**: Lemma 1.2 states that every hereditary partition is suitable.
  However, the empty hereditary partition $(\emptyset, \text{all graphs})$ has no allowed graphs
  (in particular, no $K_n$ and no complete $(k-1)$-partite graphs are allowed), so it is not
  suitable.
- **Counterexample**:
  `Papers.arxiv_2410_09617.not_isSuitable_empty_hereditary` (`AbstractChromatic.lean`) proves
  that `GraphPartition.ofAllowed (fun ⦃_⦄ _ ↦ False) ...` is hereditary (`IsHereditary`) yet
  not suitable (`¬ IsSuitable`).
- **Formalized repair**:
  `Papers.arxiv_2410_09617.GraphPartition.IsHereditary.isSuitable` adds the non-emptiness
  hypothesis `hne : P.HasAllowedGraph` (asserting that `P.allowed` contains at least one finite
  graph).

#### 2. Weak $k$-ESS transfer on non-hereditary suitable partitions (`Theorem 1.1`, `main.tex:147–158`)

- **Literal statement vs. proof**: Theorem 1.1 states that if a Turán-type function $g = g_h$ is
  weakly $k$-ESS, then it is weakly $k$-ESS with respect to *any* suitable partition
  $(\mathcal{A}, \mathcal{F})$ with abstract chromatic number $k$. However, its proof (line 155)
  assumes that a complete $(k-1)$-partite graph $T$ witnessing the extremal value among all
  complete $(k-1)$-partite graphs automatically lies in $\mathcal{A}$ (which only holds once all
  parts of $T$ are sufficiently large, or when $(\mathcal{A}, \mathcal{F})$ is hereditary).
- **Counterexample**:
  `Papers.arxiv_2410_09617.exists_counterexample_weaklyESS_suitable` (`AbstractChromatic.lean`)
  constructs a graph parameter $h$ ($2n$ on stars $K_{1,n-1}$, $1$ on non-star complete bipartite
  graphs, $n$ otherwise) and a non-hereditary suitable partition $P$ (triangle-free graphs with
  minimum degree $\ge 2$) of abstract chromatic number $3$ such that $h$ is weakly $3$-ESS, yet
  $g_h(n, P) = n$ while every complete bipartite graph has $h(T) \in \{1, 2n\}$, refuting
  `h.IsWeaklyESSWrt 3 P`.
- **Formalized repairs**:
  - Strongly $k$-ESS transfers to all suitable partitions:
    `Papers.arxiv_2410_09617.GraphParameter.IsStronglyESS.wrt_of_isSuitable`.
  - Weakly $k$-ESS transfers to all hereditary suitable partitions:
    `Papers.arxiv_2410_09617.GraphParameter.IsWeaklyESS.wrt_of_isHereditary`.
  - Weakly $k$-ESS transfers to general suitable partitions whenever weak-ESS witness sequences
    can be replaced by complete $(k-1)$-partite sequences with diverging minimum part sizes:
    `Papers.arxiv_2410_09617.GraphParameter.IsWeaklyESS.wrt_of_isSuitable_of_minPart`.

#### 3. Weak $k$-ESS-stability transfer on non-hereditary suitable partitions (`Theorem 2.1`, `main.tex:171–177`)

- **Literal statement vs. proof**: Analogously to Theorem 1.1, Theorem 2.1 states that weak
  $k$-ESS-stability transfers to any suitable partition of abstract chromatic number $k$, while the
  proof implicitly relies on Theorem 1.1.
- **Counterexample**:
  `Papers.arxiv_2410_09617.exists_counterexample_weaklyESSStable_suitable` (`Stability.lean`)
  exhibits a weakly $3$-ESS-stable parameter $h$ and a suitable partition $P$ (triangle-free graphs
  not isomorphic to $K_{1,n-1}$) of abstract chromatic number $3$ for which two disjoint balanced
  complete bipartite components give allowed extremal graphs at $\Omega(n^2)$ edit distance from
  every complete bipartite graph, giving a counterexample to `h.IsWeaklyESSStableWrt 3 P`.
- **Formalized repairs**:
  - Strongly $k$-ESS-stable transfer for all suitable partitions:
    `Papers.arxiv_2410_09617.GraphParameter.IsStronglyESSStable.wrt_of_isSuitable`.
  - Weakly $k$-ESS-stable transfer for hereditary suitable partitions:
    `Papers.arxiv_2410_09617.GraphParameter.IsWeaklyESSStable.wrt_of_isHereditary`.
  - Weakly $k$-ESS-stable transfer with diverging minimum part sizes:
    `Papers.arxiv_2410_09617.GraphParameter.IsWeaklyESSStable.wrt_of_isSuitable_of_minPart`.
  - Unconditional weak $k$-ESS-stability transfer for all suitable partitions when $h$ is balanced
    with exponent $a \ge 0$ (used directly in Theorem 4.1):
    `Papers.arxiv_2410_09617.GraphParameter.IsBalancedForNonneg.isWeaklyESSStableWrt_of_isSuitable`
    (`BalancedStability.lean`).

#### 4. Apex multipartite indices and transfer in `Theorem 2.2` (`main.tex:181, 188–198`)

- **Clerical index mismatch (lines 181 & 188)**: Line 181 describes an $n$-vertex complete
  $(k+\sigma(F)-1)$-partite graph with $\sigma(F)-1$ parts of size $1$ and $k-1$ remaining parts
  (totaling $k + \sigma(F) - 2$ parts), matching $T(n, k-1, \sigma(F)-1)$. Line 188 similarly
  writes "some $n$-vertex complete $k$-partite graph $T$ with $\sigma(\mathcal{A},\mathcal{F})-1$
  parts of order $1$" and "$T(n, k-1)$" for the strong case, where a complete
  $(k + \sigma(\mathcal{A},\mathcal{F}) - 2)$-partite graph ($k-1$ large parts together with
  $\sigma(\mathcal{A},\mathcal{F})-1$ apex vertices of order $1$) and
  $T(n, k-1, \sigma(\mathcal{A},\mathcal{F})-1)$ are intended.
- **Counterexamples**:
  - `Papers.arxiv_2410_09617.exists_counterexample_literal_line188_stronglyESSSigma`
    (`SigmaTransfer.lean`) gives a monotone suitable partition $P$ ($\chi_{\mathrm{abs}}(P) = 3$,
    $\sigma(P, 3) = 2$) and a strongly $3$-ESS-sigma parameter $h$ satisfying the apex statement
    `h.IsStronglyESSSigmaWrt 3 P` while failing the literal `turanGraph n (3 - 1)` formula on
    line 188.
  - Even under the apex definition (`apexTuranGraph n (k - 1) (P.sigma k - 1)`), the proof on
    line 197 asserts $T \in \mathcal{A}$, which need not hold for general suitable partitions.
    `Papers.arxiv_2410_09617.exists_counterexample_stronglyESSSigma_suitable`
    (`SigmaTransfer.lean`) exhibits a strongly $3$-ESS-sigma parameter $h$ and a suitable partition
    $P$ of abstract chromatic number $3$ (and $\sigma = 2$, forbidding universal vertices and
    $K_{2,2,2}$) for which `h.IsWeaklyESSSigmaWrt 3 P` and `h.IsStronglyESSSigmaWrt 3 P` both fail.
- **Formalized repairs**:
  - Whenever the extremal apex multipartite graphs are eventually allowed:
    `Papers.arxiv_2410_09617.GraphParameter.IsWeaklyESSSigma.wrt_of_allowed` and
    `Papers.arxiv_2410_09617.GraphParameter.IsStronglyESSSigma.wrt_of_allowed`.
  - Unconditionally when $\sigma(\mathcal{A},\mathcal{F}) = 1$:
    `Papers.arxiv_2410_09617.GraphParameter.IsStronglyESSSigma.wrt_of_sigma_eq_one`.
  - Unconditionally for monotone suitable partitions with $\sigma(\mathcal{A},\mathcal{F}) \le 2$:
    `Papers.arxiv_2410_09617.GraphParameter.IsWeaklyESSSigma.wrt_of_isMonotone_of_sigma_le_two`
    and
    `Papers.arxiv_2410_09617.GraphParameter.IsStronglyESSSigma.wrt_of_isMonotone_of_sigma_le_two`.

#### 5. Reversed inequality and counterexample in `Theorem 2.3` (`main.tex:206–212`)

- **Proof reversal and counterexample**: The proof of Theorem 2.3 on line 211 deduces
  $g(n, (\mathcal{A}, \mathcal{F})) \ge g(n, T(m, k))$ from $T(m, k)$-freeness of $\mathcal{A}$,
  which reverses the true inequality $g(n, (\mathcal{A}, \mathcal{F})) \le g(n, T(m, k))$. Without
  control of $g(n, T(m, k))$ relative to $g(n, (\mathcal{A}, \mathcal{F}))$, general suitable
  partitions can stay bounded away from $g(n, T(m, k))$.
- **Counterexample**:
  `Papers.arxiv_2410_09617.exists_counterexample_essSupersat_suitable` (`Supersaturation.lean`)
  constructs a $3$-ESS-supersat parameter $h$ and a suitable partition $P$ (forbidding triangles,
  non-empty graphs with a vertex of degree $< 2$, and cycles of length $\ge 5$) with
  $\chi_{\mathrm{abs}}(P) = 3$ such that $C_n$ ($n \ge 5$) satisfies
  $h(C_n) = 2n > (1 + 1/2) g_h(n, P)$ while having at most $2 n^{|V(F)| - 1}$ copies of any
  non-edgeless forbidden graph $F$, giving a counterexample to `h.IsESSSupersatWrt 3 P`.
- **Formalized repairs**:
  - Hereditary suitable partitions when $h$ is also weakly $k$-ESS:
    `Papers.arxiv_2410_09617.GraphParameter.IsESSSupersat.wrt_of_isHereditary`.
  - General suitable partitions when $h$ is also strongly $k$-ESS:
    `Papers.arxiv_2410_09617.GraphParameter.IsESSSupersat.wrt_of_isStronglyESS`.

#### 6. Induced-subgraph collapse in `Ordinary` extra structures and `Theorem 2.4` (`main.tex:216–226`)

- **Literal definition issue**: Line 216 defines $G|_U$ as the *induced* subgraph of $G$ on
  $U \subseteq V(G)$, and line 218 defines $(\mathcal{Q}, <)$ to be ordinary if
  $(F, Y) < (G, X) \iff \exists U \subseteq V(G),\ (F, Y) \equiv (G|_U, f(U))$. Together with
  arbitrary subgraph restriction from line 118 (every subgraph $G' \le G$ admits $X'$ with
  $(G', X') < (G, X)$), taking $G' = \overline{K}_{|V(G)|}$ yields an induced subgraph of $G$
  isomorphic to $\overline{K}_{|V(G)|}$, forcing $G$ to be edgeless. In addition, the copy $T$ of
  $T(m, k)$ in the proof of Theorem 2.4 (line 225) need not be induced, and the reduction invokes
  Theorem 2.3 (thus requiring weak $k$-ESS as well).
- **Refutation of the literal induced definition**:
  `Papers.arxiv_2410_09617.LiteralInducedOrdinaryExtraStructure.eq_bot_of_inFamily` and
  `Papers.arxiv_2410_09617.isEmpty_literalInducedOrdinaryExtraStructure_vertexOrdered`
  (`OrdinaryExtra.lean`) prove that any `LiteralInducedOrdinaryExtraStructure` forces every finite
  graph in $\mathcal{Q}$ to be edgeless (`G = ⊥`), and that `vertexOrderedFamily` admits no such
  structure.
- **Formalization**: `Papers.arxiv_2410_09617.OrdinaryExtraStructure` restricts along
  arbitrary subgraphs $H \le G|_U$ on vertex subsets $U$, instantiated on vertex-ordered graphs via
  `Papers.arxiv_2410_09617.vertexOrderedExtraStructure`, and proves Theorem 2.4 with `h.IsWeaklyESS k`
  in `Papers.arxiv_2410_09617.OrdinaryExtraStructure.supersat_of_isESSSupersat`.

### Exponent Boundary Note

- **Exponent boundary (`a = 0` vs. `a > 0`) in `Definition 4.1` (`main.tex:302, 318`)**:
  Definition 4.1 writes $a > 0$, while line 318 relates Theorem 4.1 to Simonovits's edge-count
  theorem ($a = 0$). Both are formalized: `GraphParameter.IsBalancedForNonneg` ($a \ge 0$, satisfied
  by `edgeCountParameter` at $a = 0$ in `isBalancedForWithExp_edgeCountParameter_zero`) and
  `GraphParameter.IsBalancedFor` ($a > 0$, satisfied by `vertexScaledEdgeParameter` at $a = 1$ in
  `isBalancedFor_vertexScaledEdgeParameter`), with Theorem 4.1 proved for both
  (`GraphParameter.IsBalancedForNonneg.exact_of_isEdgeCritical` and
  `GraphParameter.IsBalancedFor.exact_of_isEdgeCritical`).

### Minor Remark and Closure Hypotheses

- **Infinite abstract chromatic number remark (`main.tex:151`)**:
  `Papers.arxiv_2410_09617.eventually_partitionTuranFun_eq_top` (`AbstractChromatic.lean`)
  includes the explicit hypothesis that `h G ≤ h (⊤ : SimpleGraph (Fin n))` eventually, since
  without monotonicity or maximization on $K_n$ (e.g., $h(G) = -|E(G)|$), $g_h(n, P)$ need not
  equal $h(K_n)$.
- **Section 3 parameter closure (`main.tex:252`)**:
  `GraphParameter.IsStronglyESS.add_of_nonneg`, `GraphParameter.IsStronglyESS.mul_of_nonneg`,
  `GraphParameter.IsWeaklyESS.add_of_littleO_bound`, and
  `GraphParameter.IsStronglyESS.add_of_littleO_bound` (`ParameterClosure.lean`) assume
  `∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V), 0 ≤ h G` so that products preserve extrema and
  leading terms $h_1(T(n, k - 1)) + h_2(T(n, k - 1))$ cannot cancel.

## Source & Attribution

- **Title**: *On Turán-Type Problems and the Abstract Chromatic Number*
- **Author(s)**: Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya
- **Copyright**: Copyright © 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.09617v1 (`arXiv:2410.09617v1`, 2024); DOI: https://doi.org/10.37236/13541; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Axioms**: Every theorem in `Papers.arxiv_2410_09617` is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Counterexample and formalization**: Several transfer claims in Sections 1–2 (`Theorem 1.1`, `Theorem 2.1`, `Theorem 2.2`, `Theorem 2.3`, and the induced-subgraph definition of `Ordinary` extra structures in `Theorem 2.4`) fail as stated literally in the manuscript. For each case, the formalization provides an explicit counterexample theorem on canonical graph carriers under standard Lean axioms together with repaired transfer theorems matching the intended hypotheses (`## Formalization Notes`). Section 4's exactness theorem (`Theorem 4.1`) is formalized both for nonnegative exponents `a ≥ 0` (covering edge counts) and for literal `a > 0` exponents (witnessed by `vertexScaledEdgeParameter`).
- **Section 3 & Section 5 examples**: All original combinatorial constructions and proofs (parameter combinations `+`, `*`, `o(h)` perturbations, rainbow Turán suitability, abstract chromatic number and $\sigma$, rainbow Simonovits exactness, robust Turán-type functions, and monotone graph speed bounds) are formalized alongside concrete intended-domain witnesses (`edgeCountParameter`, `vertexScaledEdgeParameter`, `vertexOrderedFamily`, `rainbowPartition`). The remaining paragraphs in Sections 3 and 5 summarizing external literature results for specialized graph parameters and omitted hypergraph shadow definitions are documented as background remarks rather than re-proved external monographs.

## Module Map

- [AbstractChromatic.lean](Papers/arxiv_2410_09617/AbstractChromatic.lean): Complete multipartite predicates, `GraphPartition`, suitability (`Lemma 1.2`), `ExtraStructureFamily`, `abstractChromaticNumber`, `GraphParameter`, `turanTypeFun`, `partitionTuranFun`, `k`-ESS transfer (`Theorem 1.1`), and `edgeCountParameter`.
- [RainbowColoring.lean](Papers/arxiv_2410_09617/RainbowColoring.lean): `minColorClassCard` ($\sigma(F)$), `unbalancedMultipartiteGraph`, `apexTuranGraph`, `turanGraphPlus`, proper rainbow-free edge colorings, greedy rainbow embedding (`Lemma 3.1`), and color-critical $T^+(n, k-1)$ embeddings.
- [ParameterClosure.lean](Papers/arxiv_2410_09617/ParameterClosure.lean): `editDist`, quantitative Turán stability bridge, additive/multiplicative/$o(h)$ closure of $k$-ESS parameters, and `rainbowPartition`.
- [Stability.lean](Papers/arxiv_2410_09617/Stability.lean): `Theorem 2.1` (`IsWeaklyESSStable`, `IsStronglyESSStable`, transfer counterexample and repairs) and Erdős–Simonovits stability `isStronglyESSStable_edgeCountParameter`.
- [SigmaTransfer.lean](Papers/arxiv_2410_09617/SigmaTransfer.lean): `familySigma`, `GraphPartition.sigma`, `Theorem 2.2` (`IsWeaklyESSSigma`, `IsStronglyESSSigma`, counterexamples and repairs), and rainbow Turán `abstractChromaticNumber_rainbowPartition` and `sigma_rainbowPartition`.
- [Supersaturation.lean](Papers/arxiv_2410_09617/Supersaturation.lean): Labeled `copyCount`, `Theorem 2.3` (`IsESSSupersat`, counterexample and repairs), and `isESSSupersat_edgeCountParameter`.
- [OrdinaryExtra.lean](Papers/arxiv_2410_09617/OrdinaryExtra.lean): Literal induced-restriction collapse (`LiteralInducedOrdinaryExtraStructure.eq_bot_of_inFamily`), repaired `OrdinaryExtraStructure`, `Theorem 2.4` (`OrdinaryExtraStructure.supersat_of_isESSSupersat`), and the `VertexOrder` / ordered-triangle benchmark.
- [RobustSpeed.lean](Papers/arxiv_2410_09617/RobustSpeed.lean): Section 5 `IsRobust`, `IsSuitableForRobust`, asymptotic lower bound `GraphParameter.IsRobust.lower_bound_of_isSuitableForRobustAt`, and `monotone_classSpeed_bounds`.
- [BalancedParameters.lean](Papers/arxiv_2410_09617/BalancedParameters.lean): `cloneVertex`, `IsCompleteMultipartiteWithRealMinPart`, `Definition 4.1` (`IsBalancedForWithExp`, `IsBalancedFor`, `IsBalancedForNonneg`), `Definition 4.2` (`GraphPartition.IsEdgeCritical`), and `Proposition 4.5` (`isEdgeCritical_rainbowPartition`).
- [BalancedStability.lean](Papers/arxiv_2410_09617/BalancedStability.lean): `Claim 4.3` balancing dichotomy (`exists_minPart_or_improve`, `eventually_realMinPart_of_editDist_littleO`) and weak `k`-ESS-stability transfer for balanced parameters without requiring heredity (`isWeaklyESSStableWrt_of_isSuitable`).
- [BalancedExact.lean](Papers/arxiv_2410_09617/BalancedExact.lean): `Claim 4.4` (`claim_no_adj_good_goodOrBad`) and `Theorem 4.1` (`GraphParameter.IsBalancedForNonneg.exact_of_isEdgeCritical`, `GraphParameter.IsBalancedFor.exact_of_isEdgeCritical`).
- [RainbowSimonovits.lean](Papers/arxiv_2410_09617/RainbowSimonovits.lean): `edgeCountParameter` (`a = 0`) and `vertexScaledEdgeParameter` (`a = 1 > 0`) balancedness witnesses, plus exact Rainbow Simonovits theorems (`eventually_partitionTuranFun_edgeCount_rainbowPartition_of_isEdgeCritical`, `eventually_partitionTuranFun_edgeCount_rainbowPartition_top`).
- [`## Formalization Notes`](#formalization-notes): Detailed statement discrepancies, counterexample references, and formalized repairs.
