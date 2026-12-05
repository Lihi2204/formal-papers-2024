# CSSTs: A Dynamic Data Structure for Partial Orders in Concurrent Execution Analysis (`arXiv:2403.17818`)

Lean 4 formalization of the compiled theorems and supporting data-structure foundations from
the source paper's `main.tex` (the *Incremental CSSTs* section, lines 179–240), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *CSSTs: A Dynamic Data Structure for Partial Orders in Concurrent Execution Analysis*
- **Author(s)**: Hünkar Can Tunç, Ameya Prashant Deshmukh, Berk Çirisci, Constantin Enea, Andreas Pavlogiannis
- **Copyright**: Copyright © 2024 Hünkar Can Tunç, Ameya Prashant Deshmukh, Berk Çirisci, Constantin Enea, Andreas Pavlogiannis (rights retained)
- **Source**: https://arxiv.org/abs/2403.17818 (`arXiv:2403.17818`, DOI: `10.1145/3620666.3651358`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization models chain DAGs, dynamic suffix minima arrays, minima-indexed Sparse Segment
Trees (SSTs), and Incremental Collective Sparse Segment Trees (Incremental CSSTs) inside
`namespace Papers.arxiv_2403_17818`, proving every compiled mathematical statement in `main.tex`:

1. **Chain DAGs & Partial Orders** (`Papers/arxiv_2403_17818/ChainDAG.lean`):
   - A chain DAG `G : ChainDAG chainLen` over `k` chains of lengths `chainLen : Fin k → ℕ`
     (`n = totalNodes chainLen = ∑ t, chainLen t`) has vertex set
     `ChainNode chainLen = Σ t : Fin k, Fin (chainLen t)`, permanent intra-chain edges
     `⟨t, j⟩ → ⟨t, j + 1⟩`, and an acyclic finite set of cross-chain edges `G.crossEdges`.
   - `ChainDAG.toPartialOrder` shows reachability `G.Reach` defines a `PartialOrder` on
     `ChainNode chainLen`.
   - `ChainDAG.insertEdge` inserts any cycle-preserving cross-chain edge (`¬ G.Reach v u`) and
     `ChainDAG.reach_insertEdge_iff` characterizes post-insertion reachability exactly.
   - `ChainDAG.crossChainDensity` defines the cross-chain density `d` as the maximum over chains
     `t₁` of the number of nodes in `t₁` having an outgoing cross-chain edge.
2. **Suffix Minima Arrays & Minima-Indexed SSTs** (`Papers/arxiv_2403_17818/SuffixMinArray.lean`,
   `Papers/arxiv_2403_17818/SparseSegmentTree.lean`):
   - `suffixMin`, `argleq`, and `arrayDensity` define the exact semantics of suffix minima arrays
     over `Fin m → ℕ∞`.
   - `SST` implements the actual minima-indexed binary tree (`pos`, `val`, `left`, `right`) with
     dyadic-interval and rightmost-minimum heap invariant `SST.Valid`.
   - Executable single-path operations `queryMin`, `queryArgleq`, `delete` (via `popRoot`),
     `insert`, and `update` are paired with exact node-visit step counters (`*Steps`).
   - `SuffixMinSST.edgeHeight_le_min` proves the SST height bound
     `edgeHeight ≤ min (Nat.clog 2 m) (arrayDensity T.toArray)` (`lem:sparse_tree_height`, cited
     at `main.tex:232`), and `SuffixMinSST.nodeCount_eq_arrayDensity` proves exact node count.
3. **Incremental CSSTs** (`Papers/arxiv_2403_17818/IncrementalCSST.lean`):
   - `IncrementalCSST` maintains `k(k - 1)` `SuffixMinSST` trees (`t₁ ≠ t₂`) with executable
     `succ`, `pred`, `reachable`, and sequential double-loop `insertEdge` operations (Algorithm 3)
     and exact cumulative step counters (`succSteps`, `predSteps`, `reachableSteps`,
     `insertEdgeSteps`).
   - `ReachablePair` captures arbitrary online sequences of cycle-preserving cross-chain edge
     insertions starting from the empty chain DAG.
   - Proves invariance of `pred u t'₁` and `succ v t'₂` across all iterations of Algorithm 3's
     sequential loop under DAG acyclicity, establishing equivalence with the simultaneous
     transitive-closure update and proving Soundness, Completeness, Sparsity, query correctness,
     tree-height bounds, and exact time and space complexity bounds.
4. **Non-Degenerate Witnesses & Space Lower Bound** (`Papers/arxiv_2403_17818/Witnesses.lean`):
   - `ds_inc_nondegenerate_witness` exhibits an unconditional 3-chain, 11-node reachable state
     with cross-chain density `2`, multi-hop transitive reachability, negative reachability, and
     a 2-node SST.
   - `ds_inc_total_space_omega_k_sq` and `ds_inc_not_linear_in_k_times_maxDensity` prove the
     tight `Ω(d · k²)` lower bound on total SST node count under per-chain maximum density `d`.

## Statement Correspondence (`main.tex`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2403_17818`) |
| :--- | :--- |
| Theorem `thm:ds_incremental` (`main.tex:184-187`) | `thm_ds_incremental`, `thm_ds_incremental_asymptotic` |
| Query correctness for `succ`, `pred`, `reachable` (`main.tex:197, 210`) | `ds_inc_succ_correct`, `ds_inc_pred_correct`, `ds_inc_reachable_correct` |
| Lemma (Soundness) `lem:ds-inc-soundness` (`main.tex:212-214`) | `ds_inc_soundness` |
| Lemma (Completeness) `lem:ds-inc-completeness` (`main.tex:217-219`) | `ds_inc_completeness` |
| Lemma (Sparsity) `lem:ds-inc-sparsity` (`main.tex:226-229`) | `ds_inc_sparsity` |
| SST height bound (`lem:sparse_tree_height`, cited at `main.tex:232`) | `SuffixMinSST.edgeHeight_le_min`, `ds_inc_tree_edgeHeight_le` |
| Space usage analysis (`main.tex:236-239`) | `ds_inc_total_space_le_totalSources`, `ds_inc_total_space_le_density`, `ds_inc_total_space_omega_k_sq`, `ds_inc_not_linear_in_k_times_maxDensity` |

## Formalization Notes

1. **Compiled source scope (`arXiv:2403.17818`, `main.tex`)**: The staged source file
   `main.tex` contains the complete compiled *Incremental CSSTs* section (lines 179–240) together
   with its four formal statements (`thm:ds_incremental`, `lem:ds-inc-soundness`,
   `lem:ds-inc-completeness`, `lem:ds-inc-sparsity`), while earlier sections of the full paper
   (*Preliminaries*, *Sparse Segment Trees*, *Fully Dynamic CSSTs*) are omitted/commented out in
   the staged TeX. Accordingly, this formalization defines chain DAGs, cross-chain density,
   suffix minima arrays, and minima-indexed Sparse Segment Trees self-containedly matching
   `arXiv:2403.17818` and formalizes 100% of the compiled mathematical statements in `main.tex`.
   Experimental sections (`main.tex:242-281`) and the Artifact Appendix (`main.tex:343-477`)
   contain empirical benchmarks and Docker evaluation instructions rather than mathematical
   theorems.
2. **Space-usage bound clarification (`main.tex:236-239`, `arXiv:2403.17818`)**: The prose
   paragraph under *Space usage* (`main.tex:236-239`) remarks that, by `lem:ds-inc-sparsity`, the
   total space used by the `k(k - 1)` suffix minima arrays `A_{t₁}^{t₂}` is `O(d k)`. In terms of
   the total number of cross-chain-source nodes across all chains
   `D_total = ∑ t₁, chainCrossDensity G t₁` (directly analogous to `n = ∑ t₁, chainLen t₁` in the
   `O(n k)` Vector Clock comparison on `main.tex:239`), the exact total SST node count is indeed
   bounded by `(k - 1) * D_total` (`ds_inc_total_space_le_totalSources`). In terms of the
   per-chain maximum cross-chain density `d = max_{t₁} chainCrossDensity G t₁`, however, each of
   the `k(k - 1)` arrays has density up to `d`, giving the upper bound `k(k - 1) * d`
   (`ds_inc_total_space_le_density`), and `O(d k)` does not hold uniformly as `k` grows:
   `ds_inc_total_space_omega_k_sq` constructs for every `k ≥ 2` and `d : ℕ` a reachable
   Incremental CSST state with `crossChainDensity = d` and total SST node count at least
   `(k * (k - 1) / 2) * d`, and `ds_inc_not_linear_in_k_times_maxDensity` verifies that no
   constant `C` satisfies `totalTreeNodes ≤ C * d * k` uniformly.
3. **Asymptotic vs. exact step bounds (`thm:ds_incremental`, `main.tex:184-187`)**:
   `thm_ds_incremental` proves unconditional exact step bounds valid for all `n, k, d : ℕ`
   (including degenerate boundary cases `n ≤ 1` or `d = 0`, where a query still performs `1`
   root-inspection step while `min (Nat.clog 2 n) d = 0`). For `2 ≤ n` and `1 ≤ d`,
   `thm_ds_incremental_asymptotic` derives the exact multiplicative bounds
   `≤ 3 * min (Nat.clog 2 n) d` (`succ`/`pred`), `≤ 4 * min (Nat.clog 2 n) d` (`reachable`), and
   `≤ 15 * k ^ 2 * min (Nat.clog 2 n) d'` (`insertEdge`).
