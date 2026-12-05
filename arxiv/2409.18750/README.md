# Temporal Queries for Dynamic Temporal Forests (`arXiv:2409.18750`)

Lean 4 (`v4.36.0`) formalization of **all** compiled definitions, lemmas, theorems, corollaries,
and appendices of *Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`), verified
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Temporal queries for dynamic temporal forests*
- **Author(s)**: Davide Bilò, Luciano Gualà, Stefano Leucci, Guido Proietti, Alessandro Straziota
- **Copyright**: Davide Bilò, Luciano Gualà, Stefano Leucci, Guido Proietti, and Alessandro Straziota
- **Source**: https://arxiv.org/abs/2409.18750 (`arXiv:2409.18750`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Theorem Correspondence

Every compiled result in `main.tex` is formalized inside
`namespace Papers.arxiv_2409_18750` and exported via `Papers/arxiv_2409_18750.lean`:

| Source label (`main.tex`) | Lean declaration (`Papers.arxiv_2409_18750.*`) | Module | Summary |
| :--- | :--- | :--- | :--- |
| Lemma 1 (`lemma:LD_eq_minusLA`, L165–167) | `lemma_LD_eq_minusEA`, `lat_lemma_LD_eq_minusEA` | `TemporalPath.lean`, `LatencyPath.lean` | `LD(u, v, t) = -EA_{-F}(v, u, -t)` for latency-free and latency temporal forests |
| Theorem 1 (`thm:static_path`, L202–204) | `thm_static_path` | `StaticPath.lean` | Linear space (`≤ 8M`), `O(n + M log L)` build, worst-case `O(log M)` updates and EA/LD/reachability queries on static temporal paths |
| Lemma 2 (`lm:correct_updates`, L378–411) & L416 | `lm_correct_updates`, `auxNode_children_card_le_two` | `AuxForest.lean` | At most 3 nodes change auxiliary parent per label update; every node in `ℱ(λ)` has `≤ 2` children |
| Lemma 3 (`lemma:correctness_ea_query`, L451–454, L697–728) | `lemma_correctness_ea_query`, `lat_lemma_correctness_ea_query` | `AuxForest.lean`, `LatencyForest.lean` | Upward `EA(u, v, t)` computed by `(d(u) - d(v) - 1)`-th weighted level ancestor in `ℱ(λ)` |
| Theorem 2 (`thm:fully_dynamic_forest`, L294–296) | `thm_fully_dynamic_forest` | `DynamicForest.lean` | Linear space (`≤ n + 8M`), fully dynamic temporal forests: worst-case `O(log M)` label/link/cut/singleton updates and reachability, `O(log L · log M)` EA/LD queries |
| Theorem 3 (`thm:incremental_decremantal_latencies`, L501–505) | `thm_incremental_decremental_latencies` | `LatencyDynamicBounds.lean` | Linear space (`≤ n + 12M`), incremental and decremental latency forests: amortized `O(log M)` updates via harmonic potentials, worst-case `O(log M)` reachability, `O(log L · log M)` EA/LD queries |
| Corollary 1 (`cor:uniform_latencies`, L604–607) | `cor_uniform_latencies` | `LatencyUniformForest.lean` | Linear space (`≤ n + 12M`), fully dynamic uniform-latency (`δ ≥ 0`) forests: worst-case `O(log M)` updates and reachability, `O(log L · log M)` EA/LD queries |
| Appendix A (`apx:heavy_light_decomposition`, L619–658) | `thm_heavy_light_static_forest` | `HeavyLightDecomp.lean`, `HeavyLight.lean` | Linear space (`≤ n + 8M`), `O(n + M log L)` build, HLD composition over Theorem 1: worst-case `O(log M)` label updates and `O(log n · log M)` EA/LD/reachability queries |
| Appendix B (`lemma:path_query_correctness_1`, L666–693) | `lemma_path_query_correctness_1` | `AuxForest.lean` | Structural induction characterizing `weightedLA` on upward paths in `ℱ(λ)` |
| Concrete Witnesses | `witness_thm_static_path`, `witness_thm_fully_dynamic_forest`, `witness_thm_incremental_decremental_latencies`, `witness_cor_uniform_latencies`, `witness_thm_heavy_light_static_forest` | `Witnesses.lean` | Unconditional non-degenerate `Fin 4`/`Fin 5` joint-hypothesis witnesses for all 5 main theorems |

## Module Architecture

- **Core graph & temporal-path foundations**: `Defs.lean` (`ExtInt`, `RootedForest`, `lca`, `pathBetween`, `extSucc`, `extPred`), `LatencyPath.lean` (`LatencyTemporalForest`, `latEA`, `latLD`, `lat_lemma_LD_eq_minusEA`, `latLD_upward_eq_max_EA_le`), `TemporalPath.lean` (`TemporalForest`, `EA`, `LD`, `lemma_LD_eq_minusEA`, `temporalReachable_iff_lca`).
- **Auxiliary forests & structural lemmas**: `AuxForest.lean` (`AuxNode`, `auxSigma`, `weightedLA`, `lm_correct_updates`, `auxNode_children_card_le_two`, `lemma_path_query_correctness_1`, `lemma_correctness_ea_query`), `LatencyForest.lean` (`LatNode`, `nextHopLabel`, `latSigma`, `lat_lemma_correctness_ea_query`), `LatencyUpdates.lean` (incremental/decremental rewiring, harmonic potentials `incPotential`/`decPotential`, `star_decremental_potential_theta_M_log_M`).
- **Verified concrete lower data structures (`Cslib`)**: `AVLQueries.lean` (verified successor/predecessor/min-arrival/head-discovery queries and `avlOfList` construction on `Cslib.DataStructure.AVLTree`), `LowerSpecs.lean` (`dwfSpec`/`dwfSemanticImpl`, `avlDictSpec`/`avlDictImpl`, `latDictSpec`/`latDictImpl`, `productImpl`), `ActiveTopTree.lean` (`activeTopTreeSpec`, `vertexSetSpec`).
- **Section 2 (Theorem 1)**: `StaticPathState.lean`, `StaticPathUpdates.lean`, `StaticPath.lean`.
- **Section 3 (Theorem 2)**: `DynamicForestState.lean`, `DynamicForestUpdates.lean`, `DynamicForest.lean`.
- **Section 4 (Theorem 3 & Corollary 1)**: `LatencyDynamicState.lean`, `LatencyDynamicIncUpdates.lean`, `LatencyDynamicDecUpdates.lean`, `LatencyDynamicCut.lean`, `LatencyDynamicForest.lean`, `LatencyDynamicBounds.lean`, `LatencyUniformForest.lean`.
- **Appendix A & Witnesses**: `HeavyLightDecomp.lean`, `HeavyLight.lean`, `Witnesses.lean`.

## Cost Model & Upstream Reuse

All data structures are formalized using `Cslib`'s state-transition specification, refinement,
worst-case `Bound`, and amortized `Amortized` framework (`Cslib.DataStructure.StateTransitionSpec`,
`Cslib.DataStructure.Refinement`, `Cslib.DataStructure.Module`, `Cslib.DataStructure.Amortized`,
and `Cslib.DataStructure.AVLTree`):

- **Dictionary & block operations (`D_v`, `ℬ_v`, `ℋ_v`, `V_set`)** are realized concretely on
  `Cslib.DataStructure.AVLTree` with exact tree-node-visit cost bounds (`avlDict_nodeVisitBound`,
  `latDict_nodeVisitBound`, `avlOfListVisits_le`).
- **Dynamic weighted forest / top-tree operations (`ℱ(λ)`, `F_top`)** are modeled via the semantic
  `Cslib` `StateTransitionSpec` / `StateTransitionImpl` oracle `dwfSpec` / `dwfSemanticImpl`
  charging `logBound |V(ℱ)| = ⌊log₂(|V(ℱ)| + 1)⌋ + 1` per link, cut, root, depth, LCA, or
  weighted level-ancestor query, mirroring the paper's black-box use of weighted top trees
  (Alstrup–Holm–de Lichtenberg–Thorup 2005; Bender–Farach-Colton 2000).
- **Appendix A (`HeavyLight.lean`)** composes `staticForestHLDRefinement` directly over an indexed
  family `hldOracleImpl` of realized Theorem 1 (`thm_static_path`) instances.

## Formalization Notes

During formalization of `arXiv:2409.18750`, five small boundary or precision subtleties in the
source text were resolved with sharp repairs and verified counterexample witnesses (all proved
under standard Lean axioms):

1. **Boundary guards in the LCA reachability characterization (`main.tex:469`, `arXiv:2409.18750`)**:
   The text states that `v` is reachable from `u` in `[t_d, t_a]` iff
   `EA(u, w, t_d) ≤ LD(w, v, t_a)` where `w = lca(u, v)`. When `u ≠ v` and `w = u` with
   `t_d = -∞` (or symmetrically `w = v` with `t_a = +∞`), `EA(u, u, -∞) = -∞ ≤ -∞ = LD(u, v, t_a)`
   holds vacuously even if no temporal path exists from `u` to `v`. The compiling counterexample
   `Papers.arxiv_2409_18750.not_unguarded_reachability_lca` (`TemporalPath.lean`) exhibits this on
   a 2-vertex edge with label set `{5}` and `t_d = -∞, t_a = 0`; the repaired equivalence
   `Papers.arxiv_2409_18750.temporalReachable_iff_lca` adds the finiteness guard
   `EA(u, w, t_d) ≠ ⊤ ∧ LD(w, v, t_a) ≠ ⊥` (which our query methods implement).
2. **Finiteness guard in upward LD binary search (`main.tex:460`, `arXiv:2409.18750`)**:
   The upward LD procedure searches for the largest `ℓ* ∈ λ(e_u)` such that `EA(u, v, ℓ*) ≤ t`.
   When `t = +∞` and no temporal path exists from `u` to `v`, `EA(u, v, ℓ*) = +∞ ≤ +∞` holds even
   though `LD(u, v, +∞) = -∞`. The compiling counterexample
   `Papers.arxiv_2409_18750.not_unguarded_upward_ld_top` (`Witnesses.lean`) demonstrates this on a
   3-vertex path; our verified characterization `Papers.arxiv_2409_18750.latLD_upward_eq_max_EA_le`
   (`LatencyPath.lean`) includes the guard `EA(u, v, ℓ*) ≠ ⊤`.
3. **Depth-difference sign in Lemma `lemma:correctness_ea_query` (`main.tex:447, 452, 701`, `arXiv:2409.18750`)**:
   The text writes `LA((ℓ, u), d_v - d_u - 1)` when `v` is a proper ancestor of `u` (and on
   `main.tex:453` writes `"v is a proper ancestor of v"` for `"v is a proper ancestor of u"`).
   Because `d_v < d_u`, the signed difference `d_v - d_u - 1` is negative, as witnessed on
   `witnessForest5` by `Papers.arxiv_2409_18750.not_neg_depth_diff_level_ancestor`
   (`Witnesses.lean`). Our formalized `Papers.arxiv_2409_18750.lemma_correctness_ea_query`
   (`AuxForest.lean`) and `lat_lemma_correctness_ea_query` (`LatencyForest.lean`) use the
   nonnegative offset `d_u - d_v - 1`.
4. **Latency tie-breaking in label addition (`main.tex:554`) and head-discovery test in label deletion (`main.tex:578`, `arXiv:2409.18750`)**:
   - In label addition (`main.tex:554`), `ℓ⁻` is defined as the maximum `ℓ''` over pairs
     `(ℓ'', α'') ∈ λ(e_v)` with strict inequality `α'' < α`. When two labels on `e_v` share the same
     arrival time `α` (`(1, 5)` and `(3, 5)`), the larger-departure label `(3, 5)` dominates `(1, 5)`
     under the tie-breaking order (`main.tex:516`) even though `α'' = α`.
   - In label deletion (`main.tex:578`), the head-discovery predicate is written
     `NextHop(α', ℓ', u') ≠ z iff ℓ' < ℓ_z⁻`, comparing departure time `ℓ'` strictly against `ℓ_z⁻`
     instead of arrival time `α' ≤ ℓ_z⁻`.
   Both discrepancies are witnessed in `Papers.arxiv_2409_18750.not_unguarded_latency_tiebreak_and_head_check`
   (`Witnesses.lean`) and resolved cleanly in `LatencyUpdates.lean`, `LatencyDynamicIncUpdates.lean`,
   and `LatencyDynamicDecUpdates.lean` (using `α'' < α ∨ (α'' = α ∧ ℓ < ℓ'')` for domination and
   `α' ≤ ℓ_z⁻` for head discovery).
5. **Construction cost & decremental initial potential on unbounded-degree forests (`main.tex:295, 504, 585, 605`, `arXiv:2409.18750`)**:
   - While Theorem 1 (`thm_static_path`) and Appendix A (`thm_heavy_light_static_forest`) construct
     in exact `O(n + M log L)` time (`≤ 4n + 4M(2⌊log₂(L+1)⌋ + 1)` and
     `≤ 9n + 4M(2⌊log₂(L+1)⌋ + 1)`), on general dynamic forests the block dictionaries `ℬ_v` aggregate
     labels across all children of `v` (up to `B_max ≤ M` elements per block), so explicit AVL
     construction costs `O(n + M (log L + log B_max)) ≤ O(n + M log M)` (`buildDynamicForestCost`,
     `buildLatencyForestCost`), matching `O(n + M log L)` whenever vertex degree is `O(1)`.
   - Moreover, in the decremental latency structure (`main.tex:504, 585`), the paper's own analysis
     on `main.tex:585` notes an amortized construction potential of `O(M log M)` coins on initial
     red/root nodes; `Papers.arxiv_2409_18750.star_decremental_potential_theta_M_log_M`
     (`LatencyUpdates.lean`) formally verifies that on an `m`-leaf star with `L = 1` label per edge
     (`M = m`), the initial coin potential `decPotential c F` (where `c` is the harmonic-potential
     coin multiplier) is indeed `Θ(M log M)`.
