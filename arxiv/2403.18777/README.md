# New Graph and Hypergraph Container Lemmas with Applications in Property Testing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Eric Blais** and **Cameron Seth**, *"New Graph and Hypergraph Container Lemmas with Applications in Property Testing"* (`arXiv:2403.18777`).

All definitions, container procedures, auxiliary probability bounds (hypergeometric Chernoff and median inequalities), and main property-testing theorems (Theorem 1, Corollary 2, Corollary 3, Lemma 5 of Blais–Seth FOCS 2023, the graph and hypergraph container lemmas, and Theorem 4) are formalized in `namespace Papers.arxiv_2403_18777` and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorem axioms.

## Source & Attribution

- **Title**: *New Graph and Hypergraph Container Lemmas with Applications in Property Testing*
- **Author(s)**: Eric Blais, Cameron Seth
- **Copyright**: Copyright © 2024 Eric Blais, Cameron Seth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18777 (`arXiv:2403.18777v1`); arXiv:2403.18777
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

This formalization builds directly on canonical upstream carriers from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- **Hypergraphs**: `TauCeti.UniformHypergraph` (`TauCeti.Combinatorics.Hypergraph.Basic`).
- **Dense Graph Property Testing**: `Cslib.DenseGraphTesting.{Tester, pairSpec, adjOracle, acceptProb, editDist, IsFar, IsOneSidedTester, canonicalTester, queryRow, queryInduced, evalWith_queryRow, evalWith_queryInduced, isQueryBounded_queryRow, isQueryBounded_queryInduced}` (`CslibFrontier.Computability.PropertyTesting.DenseGraph.{Basic, Canonical}`).
- **Probabilistic Oracle Computations & Uniform Distributions**: `Cslib.ProbOracleComp.{IsQueryBounded, sample, evalWith_sumHandler_unifOracle_sample}` (`CslibFrontier.Languages.Probabilistic.Oracle.{QueryCount, Norm}`) and `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`, `CslibFrontier.Probability.PMF.Uniform`).
- **Hypergeometric Distributions**: `MeasureTheory.Measure.uniformOn` and `Finset.map_card_inter_uniformOn_powersetCard` (`Mathlib.Probability.Distributions.Hypergeometric`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2403_18777.lean` | Barrel module exporting all 13 submodules. |
| `Papers/arxiv_2403_18777/Defs.lean` | Hypergraph, `(q,k)`-SAT, `k`-SHPP, `ρ`-IndepSet, and sample/query complexity definitions. |
| `Papers/arxiv_2403_18777/HypergraphContainer.lean` | Algorithm 1 (`hContainerFingerprint`, `hContainerSet`) and Propositions `prop:edges-bound`, `prop:container-closure`, `prop:container-degree`. |
| `Papers/arxiv_2403_18777/SatContainer.lean` | `cspHypergraph`, Observation `prop:edgeConstraintEquiv`, and Lemmas `lem:GCL-sat` & `lem:sat`. |
| `Papers/arxiv_2403_18777/SatTesting.lean` | Theorem 1 (`thm:sat`): `O((k q^3 / ε) ln^2(k q / ε))` sample complexity of `(q,k)`-SAT. |
| `Papers/arxiv_2403_18777/SatCorollaries.lean` | Corollary 2 (`cor:k-col`) for `(q,k)`-Colorability and Corollary 3 (`cor:01-partition`) for `k`-SHPP on `Cslib.DenseGraphTesting.canonicalTester`. |
| `Papers/arxiv_2403_18777/HypergeometricChernoff.lean` | Self-contained proof of the hypergeometric upper-tail Chernoff bound (`lem:chernoff`) via Poisson-binomial representation. |
| `Papers/arxiv_2403_18777/HypergeometricMedian.lean` | Self-contained proof of the hypergeometric median inequality `Pr[X ≥ ⌊n K / N⌋] ≥ 1/2` (Neumann 1970 / Kaas–Buhrman 1980). |
| `Papers/arxiv_2403_18777/IndepSetStarContainer.lean` | `IsIndepSetStar`, Algorithm 2 (`starFingerprint`, `starInnerContainer`, `starOuterContainer`), `prop:container-closure-queries`, and counterexample `literal_alg2_drops_core_vertex`. |
| `Papers/arxiv_2403_18777/BlaisSethContainer.lean` | Outer Container Shrinking Lemma (`lem:containers-shrinking2`) and Blais–Seth FOCS 2023 Lemma 5 (`lem:GCL-indepset`, `lem:BSindepset`). |
| `Papers/arxiv_2403_18777/IndepSetStarLemma.lean` | Graph Container Lemma for independent set stars (`lem:GCL-indepset-queries`), counterexample `literal_lem_ISstar_counterexample`, and repaired `lem:ISstar` Forms A & B. |
| `Papers/arxiv_2403_18777/IndepSetStarTester.lean` | Non-adaptive `indepSetStarTester` (`queryInduced` + `queryCross`), query bound, and completeness (`≥ 1/4`). |
| `Papers/arxiv_2403_18777/IndepSetQueryTesting.lean` | Soundness (`≤ 1/8`) and Theorem 4 (`thm:cliques-queries`): `O((ρ^5 / ε^(7/2)) ln^5(1/ε))` query complexity of `ρ`-IndepSet. |
| `Papers/arxiv_2403_18777/Witnesses.lean` | Concrete non-degenerate joint non-vacuity witnesses for core structures and main theorems. |

## Theorem & Definition Mapping

Every formalizable compiled item in `main.tex` maps to the following declarations in `namespace Papers.arxiv_2403_18777`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Preliminaries (`L386–467`) | `UniformCSP`, `IsHyperColorable`, `IsHyperFar`, `SemiHomogeneousPartitionProp`, `HasRhoIndepSet`, `IsCanonicalCSPTester`, `cspSampleComplexity`, `IsCanonicalHyperTester`, `hyperSampleComplexity`, `IsTwoSidedGraphTester`, `graphSampleComplexity`, `graphQueryComplexity` | `Defs.lean` |
| Theorem 1 (`thm:sat`, `L180–183`, `L745–772`) | `sat_sample_complexity` | `SatTesting.lean` |
| Corollary 2 (`cor:k-col`, `L195–198`, `L783–799`) | `kCol_sample_complexity` | `SatCorollaries.lean` |
| Corollary 3 (`cor:01-partition`, `L214–217`, `L802–830`) | `shpp_sample_complexity` | `SatCorollaries.lean` |
| Theorem 4 (`thm:cliques-queries`, `L234–237`, `L1072–1142`) | `indepSet_query_complexity`, `indepSet_query_complexity_of_ge_half` | `IndepSetQueryTesting.lean` |
| Lemma (`lem:BSindepset`, `L258–267`) | `graph_container_family_indepset` | `BlaisSethContainer.lean` |
| Lemma (`lem:sat`, `L309–317`) | `hypergraph_container_family_sat` | `SatContainer.lean` |
| Lemma (`lem:ISstar`, `L362–374`) | `literal_lem_ISstar_counterexample`, `indepSetStar_container_family_indexed`, `indepSetStar_container_family_large_core` | `IndepSetStarLemma.lean` |
| Algorithm 1 (`alg:FingerprintContainer`, `L532–575`) | `hContainerFingerprint`, `hContainerSet` | `HypergraphContainer.lean` |
| Proposition (`prop:container-closure`, `L589–601`) | `hContainer_closure` | `HypergraphContainer.lean` |
| Proposition (`prop:edges-bound`, `L609–620`) | `hypergraph_edges_bound`, `hypergraph_edges_bound_finset` | `HypergraphContainer.lean` |
| Proposition (`prop:container-degree`, `L625–653`) | `hContainer_maxSubDeg_le` | `HypergraphContainer.lean` |
| Definition (`L661–665`) | `cspHypergraph` | `SatContainer.lean` |
| Observation (`prop:edgeConstraintEquiv`, `L675–678`) | `card_inducedEdges_cspHypergraph` | `SatContainer.lean` |
| Lemma (`lem:GCL-sat`, `L686–736`) | `hypergraph_container_lemma_sat` | `SatContainer.lean` |
| Definition (`L850–854`) | `IsIndepSetStar` | `IndepSetStarContainer.lean` |
| Algorithm 2 (`alg:FingerprintContainerQueries`, `L874–901`) | `starFingerprint`, `starInnerContainer`, `starOuterContainer`, `literal_alg2_drops_core_vertex` | `IndepSetStarContainer.lean` |
| Proposition (`prop:container-closure-queries`, `L924–936`) | `starContainer_closure` | `IndepSetStarContainer.lean` |
| Lemma (`lem:containers-shrinking2`, `L944–967`) | `outerContainer_shrinking` | `BlaisSethContainer.lean` |
| Lemma (`lem:GCL-indepset`, `L979–987`) | `graph_container_lemma_indepset`, `graph_container_lemma_indepset_of_int` | `BlaisSethContainer.lean` |
| Lemma (`lem:GCL-indepset-queries`, `L992–1051`) | `graph_container_lemma_indepset_queries`, `graph_container_lemma_indepset_queries_of_int` | `IndepSetStarLemma.lean` |
| Lemma (`lem:chernoff`, `L1059–1067`) | `hypergeometric_chernoff_upper`, `powersetCard_inter_chernoff_upper` | `HypergeometricChernoff.lean` |
| Hypergeometric median fact (`L1087`) | `hypergeometric_median_ge_half`, `powersetCard_inter_median_ge_half` | `HypergeometricMedian.lean` |

## Formalization Notes

During formalization of `arXiv:2403.18777` (`main.tex`), two subtle statement-level discrepancies in the source text were identified, witnessed by compiling counterexample theorems under standard Lean axioms, and repaired so that every downstream theorem holds in full strength:

1. **Algorithm 2 degree-pruning filter (`main.tex:898`, `arXiv:2403.18777`)**:
   In Algorithm 2 (`alg:FingerprintContainerQueries`), step `t` chooses `u_t ∈ I ∩ C_{t-1}` maximizing `deg_{C_{t-1}}(·)` and `v_t ∈ (I ∩ C_{t-1}) \ {u_t}` maximizing `deg_{D_{t-1}}(·)`, and then defines
   `C_t := C_{t-1} \ ({w ∈ C_{t-1} : deg_{C_{t-1}}(w) > deg_{C_{t-1}}(u_t) ∨ deg_{D_{t-1}}(w) > deg_{D_{t-1}}(v_t)} ∪ N(u_t) ∪ N(v_t))`.
   Because `v_t` is chosen from `(I ∩ C_{t-1}) \ {u_t}`, the vertex `u_t ∈ I` itself can satisfy `deg_{D_{t-1}}(u_t) > deg_{D_{t-1}}(v_t)`, in which case the literal pruning set removes `u_t` from `C_t`, violating the standing invariant `I ⊆ C_t` (`main.tex:916`).
   - **Witness**: `Papers.arxiv_2403_18777.literal_alg2_drops_core_vertex` (`IndepSetStarContainer.lean`) exhibits a concrete graph `K_{1,2} ⊔ K_1` on `Fin 4` with independent set `I = {1, 3}` where `u_1 = 1`, `v_1 = 3`, and `deg_{D_0}(u_1) = 2 > 0 = deg_{D_0}(v_1)`, so the literal update drops `u_1 ∈ I` from `C_1`.
   - **Repair**: Guarding the `v_t`-degree comparison with `w ≠ u_t` (retaining `w ∈ C_{t-1}` when `deg_{C_{t-1}}(w) ≤ deg_{C_{t-1}}(u_t)` and either `w = u_t` or `deg_{D_{t-1}}(w) ≤ deg_{D_{t-1}}(v_t)`) preserves `I ⊆ C_t` (`core_subset_starInnerContainer`), `prop:container-closure-queries` (`starContainer_closure`), the degree upper bound on `C_t \ F_t`, and all downstream container shrinking lemmas and Theorem 4.

2. **Introduction container-family statement `lem:ISstar` (`main.tex:362–374`, `arXiv:2403.18777`)**:
   In Section 1.2, `lem:ISstar` states that for every graph `G` that is `ε`-far from `ρ`-IndepSet there exist functions `C, D : ℱ → P(V)` such that every independent set star `(I, J)` admits `F ∈ ℱ` with `F ⊆ I ⊆ C(F) ⊆ D(F)`, `I ∪ J ⊆ D(F)`, and whenever `|F| < 4 ρ ln(2 ρ / ε) / √ε`, `|D(F)| ≤ (ρ - |F| ε / (8 ρ ln(2 ρ / ε))) n`. However, for an independent set star whose core `I` is small (even nonempty, e.g. `|I| = 1`), any subset `F ⊆ I` satisfies `|F| ≤ 1 < 4 ρ ln(2 ρ / ε) / √ε`, whereas `I ∪ J` may cover the entire vertex set `V` (e.g., an isolated vertex paired with the remaining `n - 1` vertices).
   - **Witness**: `Papers.arxiv_2403_18777.literal_lem_ISstar_counterexample` (`IndepSetStarLemma.lean`) proves on `G = K_1 ⊔ K_9` (`Fin 10`, `ρ = 1/2`, `ε = 1/100`, exact integer `ρ n = 5`) that `G` is `ε`-far from `HasRhoIndepSet (1/2)` and `(I, J) = ({0}, {1, ..., 9})` is an independent set star with nonempty core `I` for which no container pair `(C, D)` can satisfy the literal small-fingerprint bound on `|D(F)|`.
   - **Repair**: Section 4.3 proves the operational step-indexed formulation `lem:GCL-indepset-queries` (`graph_container_lemma_indepset_queries`, `main.tex:992–999`), where the threshold compares the step index `t` (which can exceed `|I| / 2`, at which point `C_t = I` and `D_t = V \ N(I)`). From it we obtain two sharp container-family forms:
     - `indepSetStar_container_family_indexed`: `(F, t)`-indexed family valid for **all** independent set stars `(I, J)`.
     - `indepSetStar_container_family_large_core`: unindexed pure functions `C, D : Finset V → Finset V` valid for every independent set star with core size `|I| ≥ (16 (ρ')^2 / ε) ln(2 ρ' / ε)` (where `|F| = 2 t` determines `t = |F| / 2`, matching the exact regime used in Theorem 4).

3. **Integrality, step-indexing, and notation conventions**:
   - Following the paper's explicit convention (`main.tex:494`) of ignoring integer rounding in expressions such as `ρ n`, Section 4 container lemmas are proved uniformly for all `n : ℕ` using `ρ' = ⌈ρ n⌉ / n`, together with exact-integer corollaries `graph_container_lemma_indepset_of_int` and `graph_container_lemma_indepset_queries_of_int` recovering `ρ' = ρ` whenever `ρ n ∈ ℕ`.
   - For `(q, k)`-SAT (`main.tex:309–317` vs. `main.tex:686–692`, `759–765`), Algorithm 1 adds at most `q - 1` vertices per step (`#F ≤ t (q - 1)`), so `hypergraph_container_family_sat` uses the step index `t` matching `lem:GCL-sat` and the proof of Theorem 1 (`main.tex:759–766`).
   - Theorem 4 (`indepSet_query_complexity`) holds unconditionally for every `n : ℕ`, `0 < ρ ≤ 1`, and `0 < ε ≤ 1/2`, with `indepSet_query_complexity_of_ge_half` recording the trivial zero-query regime `ε ≥ 1/2`.
