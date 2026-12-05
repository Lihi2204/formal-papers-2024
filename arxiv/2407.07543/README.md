# A New Approach for Approximating Directed Rooted Networks (`arXiv:2407.07543`)

Lean 4 (`v4.36.0`) formalization of Sarel Cohen, Lior Kamma, and Aikaterini Niklanovits, *"A New Approach for Approximating Directed Rooted Networks"* (`arXiv:2407.07543v1`), establishing the zero-error randomized $O(|S| \log |T|)$-approximation algorithm for rooted connectivity augmentation (Theorem 2, `th:approxAugm`) and the zero-error randomized $O(k |S| \log |T|)$-approximation algorithm for $k$-edge-connected Directed Steiner Tree ($k$-DST, Theorem 1, `th:main`) on directed networks whose terminals have out-degree $0$.

Every definition, algorithm, lemma, proposition, claim, corollary, and theorem is formalized in `namespace Papers.arxiv_2407_07543` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *A New Approach for Approximating Directed Rooted Networks*
- **Author(s)**: Sarel Cohen, Lior Kamma, Aikaterini Niklanovits
- **Copyright**: © 2024 Sarel Cohen, Lior Kamma, Aikaterini Niklanovits
- **Source**: https://arxiv.org/abs/2407.07543 (`arXiv:2407.07543v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical `Mathlib` and `CslibFrontier` carriers and algorithms:

- **Directed graphs and connectivity**: `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`), `CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity` (`IsDipath`, `ArcDisjoint`, `IsArcCut`, `outArcs`).
- **Max-flow, min-cut, and Menger's theorem**: `CslibFrontier.Algorithms.Lean.MaxFlow.Basic`, `CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp` (`Network`, `edmondsKarpDense`, `edmondsKarpDense_correct`), `CslibFrontier.Algorithms.Lean.MaxFlow.Menger` (`exists_arcDisjoint_iff_forall_isArcCut`).
- **Shortest paths and metric completion**: `CslibFrontier.Algorithms.ShortestPaths.FloydWarshall`, `.Power`, `.Walk` (`fwStep`, `isShortestDistances_foldl_fwStep`, `isShortestDistances_one_add_pow`, `exists_walk_of_one_add_pow`, `NoNegCycle`).
- **Real-capacitated cuts**: `CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut` (`cutWeight`, `minRealCutBetween`, `exists_cutWeight_eq_minRealCutBetween`, `minRealCutBetween_le_cutWeight`).
- **Ellipsoid method**: `CslibFrontier.Algorithms.Ellipsoid.Basic` (`IsStrongSeparationOracle`, `run`, `center_mem_of_ball_subset`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2407_07543.lean](Papers/arxiv_2407_07543/) | Root export umbrella for `Papers.arxiv_2407_07543`. |
| [Defs.lean](Papers/arxiv_2407_07543/Defs.lean) | $k$-DST and connectivity augmentation instances, cuts $\varrho_F$, Menger equivalences, tight and residual families ($\mathcal{U}, \mathcal{U}_\ell, \mathcal{F}^F$), cores, strict cores, and optima. |
| [TIntersecting.lean](Papers/arxiv_2407_07543/TIntersecting.lean) | $T$-intersecting families (Proposition 1, `p:tight`; hereditary $\mathcal{F}^F$), minimal-element partition (Lemma 2, `l:partition`), halving (Lemma 3, `l:half`), strict-core bound (Lemma 4, `l:approxValue`), zero-terminal-outdegree core collapse, computable Edmonds–Karp extraction of $C_t$ (Claim 2, `c:minCuts`), and Proposition 2 (`prop:minSets`). |
| [AuxGraph.lean](Papers/arxiv_2407_07543/AuxGraph.lean) | Auxiliary graphs $G^0$, $G^1$ (Floyd–Warshall equivalence), literal vs. repaired $G^F$, Algorithm `alg:GFConst` via `edmondsKarpDense`, Lemma 5 (`l:reduce`), Lemma 7 (`l:strictEnough`), repaired Lemma 6 (`l:strictPossible`), and compiling counterexamples to literal `main.tex:493`. |
| [EllipsoidLP.lean](Papers/arxiv_2407_07543/EllipsoidLP.lean) | Implicit hitting-set LP relaxation (Equation (1), `appEq:HSLP`) and exact-arithmetic doubling-search ellipsoid LP solver (`ellipsoidSolveLP`). |
| [HittingSetRounding.lean](Papers/arxiv_2407_07543/HittingSetRounding.lean) | Product Bernoulli rounding, $r$-round union rounding, zero-error Las Vegas amplification (`lasVegasPMF`), `PMF.bind` union bounds, Algorithm 3 (`appAlg:HSRR`) / Lemma 9 (`appC:hitSetEffApprox`), and Steiner/terminal split rounding (`splitRoundLasVegasPMF`). |
| [SeparationOracle.lean](Papers/arxiv_2407_07543/SeparationOracle.lean) | Strict-core LP (`eq:LPCores`), Algorithm `alg:LPSep` (`lpSepOracle`), Claims 3–4 (`main.tex:822, 833`), Corollary 1 (`cor:seperation`), computable rational Edmonds–Karp oracle (`lpSepOracleRat`), and Lemma 8 (`l:strictAlgorithm`, both generic HSRR and unconditional split-rounding forms). |
| [MainResults.lean](Papers/arxiv_2407_07543/MainResults.lean) | Algorithm 2 (`alg:gen`) and Theorem 2 (`th:approxAugm`), Algorithm 1 (`alg:iter`, Observation `main.tex:341`, Lemma 1 at `main.tex:344-346`) and Theorem 1 (`th:main`), plus a concrete non-degenerate joint-hypothesis non-vacuity witness (`kdst_nonvacuity_witness`). |

## Source-to-Lean Correspondence

| Paper reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2407_07543` |
| :--- | :--- |
| Menger equivalences (`main.tex:236, 248`) | `hasEdgeDisjointPaths_iff_forall_cut`, `isFeasibleKDST_iff_forall_cut`, `isFeasibleAug_iff_forall_tightCut`, `isFeasibleAug_iff_residualTightFamily_eq_empty` |
| Theorem 1 (`th:main`, `main.tex:224-226, 354`) | `kdstPMF`, `theorem_main` |
| Theorem 2 (`th:approxAugm`, `main.tex:241-243, 579-591`) | `connAugPMF`, `theorem_approxAugm` |
| Proposition 1 (`p:tight`, `main.tex:292-294, 642-647`) | `tightFamily_isTIntersecting` |
| Algorithm 1 (`alg:iter`) & Obs. (`main.tex:324-341`) | `kdstLoopPMF`, `kdstPMF`, `kdst_support_feasible` |
| Lemma 1 (`main.tex:344-346`) | `isFeasibleAug_sdiff_of_isFeasibleKDST`, `optAug_le_optKDST`, `kdst_support_weight_le` |
| Hereditary $\mathcal{F}^F$ (`main.tex:388-397`) | `IsTIntersecting.filter_uncovered`, `residualTightFamily_isTIntersecting` |
| Lemma 2 (`l:partition`, `main.tex:405-407, 650-659`) | `minimal_disjoint_or_subset`, `minimal_pairwise_terminal_disjoint` |
| Lemma 3 (`l:half`, `main.tex:411-413, 662-670`) | `card_minimal_union_le_half`, `card_minimal_union_le_half_real`, `halving_reaches_zero` |
| Strict cores $\subseteq$ cores (`main.tex:448`) | `IsTIntersecting.isCore_of_isStrictCore`, `coreFamily_eq_strictCoreFamily` |
| Lemma 4 (`l:approxValue`, `main.tex:459-461`) | `card_strictCoreFamily_le` |
| Auxiliary graphs $G^0, G^1, G^F$ (`main.tex:489-493`) | `zeroEdges`, `auxEdges0`, `metricEdges`, `metricWeight`, `floydWarshall_eq_metricDist`, `auxGraphLiteralEdges`, `auxGraphEdges` |
| Lemma 5 (`l:reduce`, `main.tex:499-507`) | `reduce_coreCover` |
| Lemma 6 (`l:strictPossible`, `main.tex:511-521`) | `exists_auxGraph_coreCover_le_optAug` (repaired; literal counterexample `lemma_strictPossible_literal_counterexample`) |
| Lemma 7 (`l:strictEnough`, `main.tex:523-540`) | `coversCores_iff_coversStrictCores` |
| Lemma 8 (`l:strictAlgorithm`, `main.tex:543-545, 849-852`) | `strictCoreCoverPMF`, `strictCoreCover_support_spec`, `strictCoreCover_prob_lt`, `strictCoreHSRRPMF`, `strictCoreHSRR_support_spec` (literal $G^F$ counterexample `lemma_strictAlgorithm_literal_counterexample`) |
| Algorithm 2 (`alg:gen`, `main.tex:563-577`) | `connAugLoopPMF`, `connAugPMF`, `connAugLoop_support_inv`, `connAugLoop_prob_le` |
| Equation (1) (`appEq:HSLP`), Algorithm 3 (`appAlg:HSRR`) & Lemma 9 (`appC:hitSetEffApprox`, `main.tex:613-640`) | `HittingSetInstance.ellipsoidSolveLP`, `ellipsoidSolveLP_spec`, `hsrrPMF`, `hsrr_support_spec`, `hsrr_prob_lt` |
| Claim 1 (`main.tex:676-682`) | `minSetContaining`, `IsTIntersecting.minSetContaining_spec`, `IsTIntersecting.exists_unique_minSetContaining` |
| Claim 2 (`c:minCuts`, `main.tex:685-698`) | `exists_residualTight_containing_iff_minCut_eq`, `computeMinTightSet`, `computeMinTightSet_spec` |
| Proposition 2 (`prop:minSets`, `main.tex:701-707`) | `IsTIntersecting.minimalElements_subset_image_minSet`, `IsTIntersecting.minSet_mem_minimalElements_iff_exists_strictCore` |
| Algorithm `alg:GFConst` (`main.tex:711-727`) | `mem_zeroEdges_iff_forall_minCut_ge`, `sepZeroNetwork`, `decideZeroEdge`, `decideZeroEdge_spec` |
| Strict-core LP (`eq:LPCores`), Alg. `alg:LPSep`, Claims 3–4 & Corollary 1 (`cor:seperation`, `main.tex:747-844`) | `strictCoreHSInstance`, `lpSepOracle`, `lpSepOracle_verifies_feasible`, `lpSepOracle_finds_violated_strictCore`, `lpSepOracle_mem_of_eq_none`, `lpSepOracle_isCoverSepOracle`, `lpSepOracle_isStrongSeparationOracle`, `lpSepOracleRat`, `lpSepOracleRat_spec` |
| Joint non-vacuity witness | `witnessInstance`, `kdst_nonvacuity_witness` |

## Formalization Notes

1. **Edge-deletion direction in the definition of $G^F$ (`main.tex:493` vs. `main.tex:517`, `arXiv:2407.07543v1`)**:
   In `main.tex:493`, $G^F$ is defined by deleting all outgoing edges from every vertex $u \in V \setminus \bigcup_{C \in \mathcal{M}(\mathcal{F}^F)} (C \cap T)$ for which there exists $s \in \bigcup_{C \in \mathcal{M}(\mathcal{F}^F)} (C \cap T)$ satisfying $\forall X \in \mathcal{F}^F,\, s \in X \implies u \in X$ (i.e., $us \in E^0$). In contrast, the proof of Lemma 6 (`l:strictPossible`, `main.tex:517`) relies on the reverse implication $\forall Z \in \mathcal{F}^F,\, u \in Z \implies s \in Z$ (i.e., $su \in E^0$). Under the literal rule of `main.tex:493` (`auxGraphLiteralEdges`), Steiner vertices can lose all outgoing edges when an edge from a Steiner node into a covered terminal lies in $F$:
   - `starCounterexample_literal_coreCover_ge` and `lemma_strictPossible_literal_counterexample` (`AuxGraph.lean`) show on `starCounterexampleInstance` (a 1-Steiner-node directed star with `TerminalsZeroOutDeg` and $F = \{(s_1, t_1)\}$) that for every $m \in \mathbb{N}$ and $M \ge 0$, every core cover $A \subseteq E(G^F_{\mathrm{lit}})$ has $w^1(A) \ge m(M + 1)$ whereas $\mathrm{opt}_{\mathrm{aug}} = M + m + 1$ (instantiated concretely at $m = 2, M = 10$ with $\mathrm{opt}_{\mathrm{aug}} = 13 < w^1(A)$), refuting the literal bound $w^1(A) \le \mathrm{opt}_{\mathrm{aug}}$ in Lemma 6 (`l:strictPossible`, `main.tex:511`).
   - `lemma_strictAlgorithm_literal_counterexample` (`AuxGraph.lean`) further shows that for every $C \in \mathbb{R}$ there exist instances with $|S| = 1$ in which every core cover $A \subseteq E(G^F_{\mathrm{lit}})$ satisfies $C \cdot |S| \cdot \mathrm{opt}_{\mathrm{aug}} < w^1(A)$.
   - **Sharp repair**: Defining `auxGraphEdges` by restricting deletion to non-minimal terminals $u \in T \setminus \bigcup_{C \in \mathcal{M}(\mathcal{F}^F)} (C \cap T)$ satisfying the `main.tex:517` condition ($\forall X \in \mathcal{F}^F,\, u \in X \implies s \in X$) preserves all edges of $E \setminus E_\ell$ (including outgoing edges from $r$ and $S$) under `TerminalsZeroOutDeg`, yielding `exists_auxGraph_coreCover_le_optAug` and all downstream results.

2. **Eliminating the $\log |T|$ term in Lemma 8 (`l:strictAlgorithm`, `main.tex:543-545, 849-852`, `arXiv:2407.07543v1`)**:
   In `main.tex:851`, applying generic implicit hitting-set randomized rounding (Algorithm 3, `appAlg:HSRR`) to $|\mathcal{S}^F| \le 2^{|S|} |T|$ produces an approximation factor of $O(\log(2^{|S|} |T|)) = O(|S| + \log |T|)$, which simplifies to $O(|S|)$ when $|S| = \Omega(\log |T|)$ but leaves an extra $\log |T|$ factor when $|S| = o(\log |T|)$. We formalize both:
   - `strictCoreHSRRPMF` / `strictCoreHSRR_support_spec` (`SeparationOracle.lean`), capturing the paper's generic Algorithm 3 (`appAlg:HSRR`) application with factor $16(\lceil \ln(4 \cdot 2^{|S|} |T|) \rceil + 1)$.
   - `strictCoreCoverPMF` / `strictCoreCover_support_spec` (`SeparationOracle.lean`), built on `splitRoundLasVegasPMF` (`HittingSetRounding.lean`), which partitions $E \setminus E_\ell \subseteq E(G^F)$ into Steiner-headed edges $E_{\mathrm{top}}$ (whose intersections with strict-core cuts depend only on $X \cap S$, at most $2^{|S|}$ distinct projections) and terminal-headed edges (at most $|S| + 1$ edges per strict core under `TerminalsZeroOutDeg`). Deterministic threshold rounding on terminal-headed edges combined with $|S| + 2$ independent Bernoulli rounds on $E_{\mathrm{top}}$ unconditionally yields $w^1(A) \le w(A) \le 32(|S| + 2) \cdot \mathrm{opt}_{\mathrm{aug}}$ for **all** $|S|$ and $|T|$, establishing Theorems 2 and 1 (`th:approxAugm`, `th:main`) unconditionally under `TerminalsZeroOutDeg`.

3. **Additional formalization clarifications**:
   - In `reduce_coreCover` (Lemma 5, `l:reduce`, `main.tex:499-507`), extracted original edges are taken in $(E \setminus E_\ell) \setminus (F \cup E^0)$ (excluding $E^0$ as well as $F$, since $w^0$ vanishes on $E^0$ while $w$ may be positive).
   - In `decideZeroEdge` (Algorithm `alg:GFConst`, `main.tex:711-724`), checking whether all minimum cuts over $C \in \mathcal{M}(\mathcal{F}^F)$ satisfy capacity $\ge \ell + 1$ takes place after inspecting every $C$ (matching the proof at `main.tex:723`).
   - In `sepAuxCap` and `lpSepRatNetwork` (Algorithm `alg:LPSep`, `main.tex:765-816`), unit-capacity arcs $(r, s)$ for $s \in T \setminus C_t$ are added in parallel as depicted in Figure 1(b) (`main.tex:777`), and the exact cut-violation threshold is $< 1$ on $A_{\mathrm{avail}}$ (equivalently $< \ell + 1$ in $H_t$).
   - Algorithm 2 (`alg:gen`) executes $\lfloor \log_2 |T| \rfloor + 1$ halving iterations (`connAugIters`) with per-iteration trial budget $|E| + 1$, giving exact failure probability $\le (\lfloor \log_2 |T| \rfloor + 1) \cdot 2^{-(|E|+1)} \le \frac{\log_2 |T|}{2^{|E|}}$ for all $|T| \ge 2$.
