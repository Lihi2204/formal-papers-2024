# All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Masaru Kikuchi and Shunsuke Inenaga,
*"All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings"* (`arXiv:2407.17814`).

## Source & Attribution

- **Title**: *All-Pairs Suffix-Prefix on Fully Dynamic Set of Strings*
- **Author(s)**: Masaru Kikuchi, Shunsuke Inenaga
- **Copyright**: Copyright © 2024 Masaru Kikuchi, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17814 (`arXiv:2407.17814v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary & Upstream Reuse

Every problem specification, observation, lemma, remark, theorem, and corollary in
`main.tex` is formalized unconditionally in Lean 4 under
`namespace Papers.arxiv_2407_17814`, re-exported via `Papers/arxiv-2407.17814.lean`.

Key upstream libraries reused directly:

- `Cslib.Algorithms.Lean.AhoCorasick`: canonical failure-link (`failure`) and trie-node (`IsNode`)
  theory for Aho–Corasick automata.
- `Cslib.DataStructure.BTree`: balanced 2–3–4 B-trees with exact comparison query accounting
  (`BTree.lookupQ`, `BTree.insertQ`, `BTree.eraseQ`) via `Cslib.FreeM.countQueries` and
  `BTree.orderOracle`.
- `Cslib.DataStructure.StateTransition` and `Cslib.DataStructure.Amortized`: state-transition
  specifications (`StateTransitionSpec`), executable implementations (`StateTransitionImpl`),
  and potential-method amortization certificates (`Amortized`) for both insert-only dynamic APSP
  and fully dynamic APSP.
- `Mathlib`: finite sets, lists, arrays, linear orders, and elementary combinatorics.

## Correspondence with `main.tex`

| Paper Item | Location (`main.tex`) | Lean 4 Declaration (`Papers.arxiv_2407_17814.*`) | Module |
| :--- | :--- | :--- | :--- |
| Problem 1 (static-APSP) | L291–297 | `staticAPSP` | `Defs.lean` |
| Problem 2 (length-bounded static-APSP) | L302–309 | `staticAPSPLengthBounded` | `Defs.lean` |
| Problem 3 (dynamic APSP) | L318–326 | `dynamicAPSPSpec α 0` | `Defs.lean` |
| Problem 4 (length-bounded dynamic APSP) | L330–339 | `dynamicAPSPSpec α ℓ` | `Defs.lean` |
| Problem 5 (fully dynamic APSP) | L347–358 | `fullyDynamicAPSPSpec α 0` | `Defs.lean` |
| Problem 6 (length-bounded fully dynamic APSP) | L360–373 | `fullyDynamicAPSPSpec α ℓ` | `Defs.lean` |
| Theorem 1 (`theo:AC_const`, ordered alphabet) | L448–456 | `theo_AC_const_ordered` | `OrderedAC.lean` |
| Theorem 1 (`theo:AC_const`, integer alphabet) | L448–456 | `theo_AC_const_integer` | `LinearAC.lean` |
| Observation 1 (`obs:LPT`) | L539–543 | `obs_LPT` | `DAWGSpec.lean` |
| Theorem 2 (`theo:DAWG_update`) | L548–554 | `theo_DAWG_update` | `DAWGUpdate.lean` |
| Theorem 3 (`theo:STree_insert`) | L611–617 | `theo_STree_insert` | `SuffixTreeInsert.lean` |
| Algorithm 1 (static APSP traversal) | L628–660 | `staticAPSPAlgorithm`, `staticAPSPAlgorithm_output_eq`, `staticAPSPAlgorithm_cost_le` | `StaticAPSP.lean` |
| Theorem 4 (`theo:static`, ordered alphabet) | L663–671 | `theo_static_ordered` | `OrderedAC.lean` |
| Theorem 4 (`theo:static`, integer alphabet) | L663–671 | `theo_static_integer` | `LinearAC.lean` |
| Corollary 1 (`coro:static_length`, ordered) | L705–713 | `coro_static_length_ordered` | `OrderedAC.lean` |
| Corollary 1 (`coro:static_length`, integer) | L705–713 | `coro_static_length_integer` | `LinearAC.lean` |
| Theorem 5 (`theo:dynamic`) | L733–740 | `theo_dynamic` | `DynamicAPSP.lean` |
| Corollary 2 (`coro:dynamic_length`) | L742–749 | `coro_dynamic_length` | `DynamicAPSP.lean` |
| Lemma 1 (`lem:forward`) | L824–828 | `lem_forward` | `DynamicAPSP.lean` |
| Remark (DAWG suffix links simulate AC `flink`) | L830–836 | `dawg_slink_simulates_flink` | `DAWGSlink.lean` |
| Corollary 3 (Section 5.2, computing `ℬ_i`) | L846–850 | `coro_reverse` | `DynamicAPSP.lean` |
| Observation 2 (`sec:suffix_tree_induced`) | L861–868 | `obs_suffix_tree_induced` | `SuffixTreeSpec.lean` |
| Section 6.1 (suffix-tree insertions) | L871–897 | `stree_insert_forward_backward`, `ConcreteSTree.insertAndQueryForward_spec` | `FullyDynamicAPSP.lean`, `SuffixTreeInsert.lean` |
| Section 6.2 (suffix-tree deletions & `F`/`B`) | L899–958 | `ConcreteSTree.deleteString_spec`, `DynamicOutputTable.insert_spec`, `DynamicOutputTable.delete_spec` | `SuffixTreeDelete.lean`, `FullyDynamicAPSP.lean` |
| Theorem 6 (`theo:fully_dynamic`) | L962–968 | `theo_fully_dynamic` | `FullyDynamicAPSP.lean` |
| Corollary 4 (`coro:fully_dynamic_length`) | L970–977 | `coro_fully_dynamic_length` | `FullyDynamicAPSP.lean` |

Unconditional non-degenerate intended-domain witnesses (including the 9-string benchmark from
Figure 1 at `main.tex:246–254` and a live multi-step insert/delete execution trace over `Fin 3`)
are verified in `witness_fig1_static` and `witness_fully_dynamic_trace` (`FullyDynamicAPSP.lean`).

## Formalization Notes

During formalization of `arXiv:2407.17814`, four minor boundary details in the printed text of
`main.tex` were identified, witnessed by compiling counterexample
theorems on standard Lean axioms, and cleanly repaired so that every main theorem and corollary
holds unconditionally:

1. **DAWG `End_Pos` range for the empty string (`main.tex:478`, `arXiv:2407.17814`)**:
   The printed definition sets $\mathrm{End\_Pos}(w) = \{(i, j) \mid 1 \le j \le |S_i|,\, w = S_i[j - |w| + 1 .. j]\}$,
   which omits $j = 0$ for the empty string $\varepsilon$. On $\mathcal{S} = \{\text{"0"}\}$, this
   makes $\mathrm{End\_Pos}(\varepsilon) = \{(0, 1)\} = \mathrm{End\_Pos}(\text{"0"})$, collapsing
   the source $[\varepsilon]$ with $[\text{"0"}]$ (`endPos_literal_collapse_counterexample` in
   `DAWGSpec.lean`). Including $j = 0$ (`0 ≤ j ≤ |S_i|`, the standard Blumer et al. convention)
   keeps $[\varepsilon]$ distinct and makes `obs_LPT`, `dawg_slink_simulates_flink`, and
   `theo_DAWG_update` hold verbatim.
2. **Boundary check order in Corollary 1 (`main.tex:718–719`, `arXiv:2407.17814`)**:
   The proof sketch of Corollary 1 checks $|\mathrm{str}(v)| \le \ell$ *after* executing Step (2)
   and climbing `flink(v)`. When a failure link jumps from length $> \ell$ to a non-empty prefix
   of length strictly $< \ell$ (e.g., $\mathcal{S} = \{\text{"012"}, \text{"23"}\}$, $\ell = 2$,
   where $\mathrm{flink}(\text{"012"}) = \text{"2"}$ of length $1 < 2$), executing Step (2) before
   testing $|\mathrm{str}(v)| < \ell$ spuriously reports an overlap of length $1 < 2$
   (`post_step_length_check_counterexample` in `StaticAPSP.lean`). Checking $|\mathrm{str}(v)| < \ell$
   *before* Step (2) (`algorithm1Loop` in `StaticAPSP.lean`) repairs the boundary check and yields
   both `coro_static_length_ordered` and `coro_static_length_integer` for all $\ell \ge 0$.
3. **Amortized vs. worst-case per-string DAWG update (`main.tex:548–554`, `arXiv:2407.17814`)**:
   Theorem 2 (`theo:DAWG_update`) states $O(|S_i| \log \sigma)$ update time for online DAWG
   insertion (citing Blumer et al., 1987). On a single length-$1$ insertion of $S_2 = \text{"a"}$
   into $S_1 = \text{"bac}_1\text{bac}_2\cdots\text{bac}_m$ over alphabet size $\sigma = m + 2$,
   cloning the state $[\text{"ba"}]$ copies $m = \sigma - 2$ outgoing edges, so $|E(\mathrm{DAWG})|$
   increases by at least $m$ on a length-$1$ string
   (`dawg_update_worst_case_edge_jump_counterexample` in `DAWGSlink.lean`). Thus the $O(|S_i| \log \sigma)$
   bound is **amortized** (and `main.tex` likewise omits "amortized" in Section 5 for Theorem 5,
   Corollary 2, Lemma 1, and Corollary 3, which rely on Theorem 2's DAWG updates), proved via the
   exact nonnegative edge-slack potential `dawgPotential` in `theo_DAWG_update` (`DAWGUpdate.lean`),
   `lem_forward`, `coro_reverse`, `theo_dynamic`, and `coro_dynamic_length` (`DynamicAPSP.lean`).
4. **Suffix-tree deletion cutoff when a suffix is a proper suffix of another string (`main.tex:907–916`, `arXiv:2407.17814`)**:
   Section 6.2 defines the deletion stopping point $p = \min\{r, t\}$ using branching nodes ($r$)
   and suffixes equal to another active string $S_j$ ($t$), and deletes every suffix node $v_q$ for
   $1 \le q < p$. On $\mathcal{S} = \{\text{"ab"}, \text{"bb"}\}$ when deleting $S_0 = \text{"ab"}$,
   neither suffix of $\text{"ab"}$ is branching and neither equals $\text{"bb"}$, yet $\text{"b"}$
   is a proper suffix of $S_1 = \text{"bb"}$ and therefore must remain a node of
   $\mathrm{STree}(\{\text{"bb"}\})$ (`stree_deletion_proper_suffix_counterexample` in
   `SuffixTreeSpec.lean`). Maintaining per-node active suffix counts (`sufCount` / `IsSufDLL`) and
   deleting or contracting a node only when its remaining suffix count drops to $0$ (as in
   `isSTreeNode_erase_iff` and `ConcreteSTree.deleteString_spec` in `SuffixTreeDelete.lean`)
   cleanly repairs deletion in worst-case $O(|S_i| (\log \sigma + 1))$ time and yields Theorem 6
   (`theo_fully_dynamic`) and Corollary 4 (`coro_fully_dynamic_length`).

## Module Layout

- `Papers/arxiv-2407.17814.lean`: root re-export module.
- **Specifications & Static APSP**: `Defs.lean`, `StaticAPSP.lean`, `OrderedTrie.lean`,
  `OrderedAC.lean`, `RadixSort.lean`, `SuffixArrayDC3.lean`, `LinearPrep.lean`,
  `LinearTrie.lean`, `LinearComTrie.lean`, `LinearFlink.lean`, `LinearAC.lean`.
- **Insert-Only Dynamic APSP (DAWG + `ComTrie`)**: `DAWGSpec.lean`, `DAWGSlink.lean`,
  `DAWG.lean`, `DAWGUpdateHelpers.lean`, `DAWGExtend.lean`, `DAWGUpdate.lean`,
  `DynamicComTrie.lean`, `DynamicComTrieInsert.lean`, `DynamicComTrieQuery.lean`,
  `DynamicAPSP.lean`.
- **Fully Dynamic APSP (Generalized Suffix Trees + `LeafOrderTree` + Output Tables)**:
  `SuffixTreeSpec.lean`, `LeafOrderTree.lean`, `LeafOrderTreeContract.lean`,
  `LeafOrderTreeRemove.lean`, `LeafOrderTreeInsert.lean`, `LeafOrderTreeSplit.lean`,
  `SuffixTree.lean`, `SuffixTreeQuery.lean`, `SuffixTreeInsertOps.lean`,
  `SuffixTreeInsertSplit.lean`, `SuffixTreeScan.lean`, `SuffixTreeMcCreight.lean`,
  `SuffixTreeComHelpers.lean`, `SuffixTreeInsert.lean`, `SuffixTreeComContract.lean`,
  `SuffixTreeComDelete.lean`, `SuffixTreeDeleteOps.lean`, `SuffixTreeDeleteLeaf.lean`,
  `SuffixTreeDelete.lean`, `FullyDynamicAPSP.lean`.
