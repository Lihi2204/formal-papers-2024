# Formalization of `arXiv:2410.06837`: *Faster and Simpler Online Computation of String Net Frequency*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Shunsuke Inenaga,
*"Faster and Simpler Online Computation of String Net Frequency"* (`arXiv:2410.06837`),
verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Faster and Simpler Online Computation of String Net Frequency*
- **Author(s)**: Shunsuke Inenaga
- **Copyright**: Copyright © 2024 Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06837 (`arXiv:2410.06837v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

Every compiled combinatorial lemma, online suffix-tree structural characterization, concrete
executable online algorithm, space bound, worst-case query bound, and amortized time bound of
`main.tex` is proved in full under `namespace Papers.arxiv_2410_06837`.
The formalization directly reuses upstream `CslibFrontier` libraries:

- `CslibFrontier.Foundations.Data.List.CommonPrefix` (`List.longestCommonPrefix` and its prefix/maximality API) in `Defs.lean`.
- `CslibFrontier.DataStructure.BTree.Comparisons.Insert` (`Cslib.DataStructure.BTree`, `BTree.IsWF 2`, `BTree.lookupQ`, `BTree.insertQ`, `countQueries_lookupQ_le_log`, `countQueries_insertQ_le_log`) to implement genuine `O(log σ)`-comparison ordered-alphabet child and Weiner-link dictionaries in `WeinerState.lean` through `WeinerAlgorithm.lean`.
- `CslibFrontier.DataStructure.StateTransition` (`StateTransitionSpec.ofFn`, `StateTransitionImpl.ofStep`, `Execution.run`, `Amortized.ofFn`, `Amortized.client`) to certify adaptive interactive clients interleaving `prepend`, `Single-NF`, `All-NF`, and `All-NF-Extract` operations in `Complexities.lean`.

## Module Guide

All declarations live under `namespace Papers.arxiv_2410_06837` and are re-exported by
[Papers/arxiv_2410_06837.lean](Papers/arxiv_2410_06837/):

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2410_06837/Defs.lean) | Core string, repeat, maximal repeat, net occurrence pair `Φ_S(u)`, net frequency `φ_S(u)`, `PNF(S)`, unique-sentinel predicate, suffix tree `STree(S)`, soft/hard Weiner links, `treeDepth`, and pure-list evaluators |
| [Combinatorics.lean](Papers/arxiv_2410_06837/Combinatorics.lean) | Lemma 1 (`lem:NF_MR`), Lemma 2 (`lem:DAWG_linear`), Lemma 3 (`lem:unique_pair`), Corollary 1 (`coro:NF_upperbound`), Lemma 4 (`lem:total_NF_upperbound`), sentinel-extension remark, and Example 1 |
| [WeinerStructure.lean](Papers/arxiv_2410_06837/WeinerStructure.lean) | Lemma 6 (`lem:NF_iff`), `lowestWeinerAncestor` (`v`), `lowestHardWeinerAncestor` (`z`), `STree(aS)` node/Weiner-link transition theorems, and visited-node potential bound |
| [OnlineNFUpdate.lean](Papers/arxiv_2410_06837/OnlineNFUpdate.lean) | Lemma 7 (`lem:type_i`), Lemma 8 (`lem:new_node`) counterexample & sharp repair, Lemma 9 (`lem:type-ii`) counterexample & unified repair, Type (iii)-1 & (iii)-2 counterexample & sharp characterizations, and exact update identity `netFreq_cons_add_eq` |
| [WeinerState.lean](Papers/arxiv_2410_06837/WeinerState.lean) | Concrete `WeinerNFState` with `BTree` child/Weiner-link tables (`IsWF 2`), `ValidState`, `O(n)` space bound `ValidState.stateSpace_le` (`≤ 9n`), `initState`, and `O(1)` active-list updates `setNodeNF` |
| [WeinerQueries.lean](Papers/arxiv_2410_06837/WeinerQueries.lean) | Cost-instrumented `singleNFStep` (`O(m log σ)`), `allNFStep` (`O(\lvert PNF(S)\rvert)`), and `allNFExtractStep` (`O(\lvert PNF(S)\rvert)`) |
| [WeinerTransition.lean](Papers/arxiv_2410_06837/WeinerTransition.lean) | Pure suffix-tree parent/edge transitions and cost-instrumented `climbToV`, `climbVtoZ`, and `applyWLinks` |
| [WeinerFinalize.lean](Papers/arxiv_2410_06837/WeinerFinalize.lean) | `PreNFState`, `NFTargetsSpec`, `O(1)` net-frequency application `applyNFUpdates`, and Problem-1 symmetric-difference output `computeNFDelta` |
| [WeinerTreeNoSplit.lean](Papers/arxiv_2410_06837/WeinerTreeNoSplit.lean) | Weiner Cases 1 and 2 (`prependTreeNone`, `prependTreeHard`) with `PreNFState` preservation and cost bounds |
| [WeinerTreeSoft.lean](Papers/arxiv_2410_06837/WeinerTreeSoft.lean) | Weiner Case 3 (`prependTreeSoft`) edge-splitting, Weiner-link copying, `PreNFState` preservation, and cost bound |
| [WeinerAlgorithm.lean](Papers/arxiv_2410_06837/WeinerAlgorithm.lean) | Complete single-character online step `prependStep`, amortized potential `weinerPotential`, charge `prependCharge`, and master theorem `prependStep_spec` |
| [Complexities.lean](Papers/arxiv_2410_06837/Complexities.lean) | `Cslib.DataStructure.StateTransition` wrapper (`onlineNFSpec`, `onlineNFImpl`, `onlineNFAmortized`, `onlineNF_adaptive_client`), Lemma 5 (`lem:Weiner_time`), Theorem 1, Corollaries 2–4, and concrete non-vacuity execution witnesses |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2410.06837`), three
localized edge-case discrepancies were identified in intermediate lemmas of Section 4. None affects
the validity of the paper's main theorems (Lemma 5, Theorem 1, Corollaries 2–4); each is
documented below with a public compiling counterexample under standard Lean axioms and the sharp
repaired characterization proved and used downstream in `WeinerAlgorithm.lean` and
`Complexities.lean`.

1. **Lemma 8 (`lem:new_node`, `main.tex:852-855`) — existing maximal repeat gaining positive net
   frequency via Type (i):**
   The literal statement claims that whenever a string `w` satisfies `φ_S(w) = 0` and
   `φ_{aS}(w) ≥ 1`, `w` cannot already be a maximal repeat of `S` (`w ∉ M(S)`). The source proof
   (`main.tex:864-869`) overlooks the case where `w` is already the Type (i) parent `u` of leaf `S`
   with `occ_S(a w) = 0`.
   - **Counterexample:** `Papers.arxiv_2410_06837.counterexample_lem_new_node` on
     `S = "axbaybay$"` (`sentinel = '$'`), `a = 'c'`, `w = "a"`: `w ∈ M(S)`, `φ_S(w) = 0`,
     `φ_{aS}(w) = 1`, `parentNode S S = some w`, and `weinerLink S 'c' w = none`.
   - **Sharp repair:** `Papers.arxiv_2410_06837.type_ii_sharp_repair` proves that `φ_S(w) = 0`
     and `φ_{aS}(w) ≥ 1` imply `w ∈ M(aS)` and *either* `w` satisfies `typeICond S a w` (parent
     of leaf `S` with no `a`-Weiner link, which may already lie in `M(S)`), *or* `w ∉ M(S)` and
     `w = a :: v` satisfies `typeIICond S a w` (the newly created internal node).

2. **Lemma 9 (`lem:type-ii`, `main.tex:898-905`) — boundary case `ax = S`:**
   The literal statement assumes that when `v = lowestWeinerAncestor S a` has a soft Weiner link
   `W_link_a(v) = ax` to a leaf `ax`, there exists a character `d` immediately preceding `ax` in
   `S` (which fails when `ax = S`, the longest suffix of `S`).
   - **Counterexample:** `Papers.arxiv_2410_06837.counterexample_lem_type_ii_eq_text` on
     `S = "aa$"` (`sentinel = '$'`), `a = 'a'`: `v = "a"`, `W_link_a(v) = S` (a leaf), no `d`
     satisfies `d :: S <:+ S`, yet `('a', '$') ∈ Φ_{aS}("aa") \ Φ_S("aa")` where `d = a = 'a'`
     immediately precedes `ax = S` in `aS = "aaa$"`.
   - **Unified repair:** `Papers.arxiv_2410_06837.type_ii_mem_diff` states the characterization
     uniformly using the unique character `d` immediately preceding `ax` in `a :: S` (so `d = a`
     when `ax = S`, and `d` is the predecessor in `S` otherwise), and
     `Papers.arxiv_2410_06837.type_ii_mem_diff_of_ne_text` preserves the literal `ax ≠ S` case.

3. **Type (iii)-1 & Type (iii)-2 Lemmas (`main.tex:959-966, 1055-1064`) — simultaneous loss of two
   pairs on one node and root boundary `z = ⊥`:**
   The prose surrounding the Type (iii)-1 and Type (iii)-2 lemmas states that at most one pair is
   removed from `Φ_S(w)` (so `φ_{aS}(w) = φ_S(w) - 1`), and the Type (iii)-2 statement names the
   parent of leaf `ax` as `az` (assuming a hard `a`-Weiner ancestor `z` exists, whereas when
   `lowestHardWeinerAncestor S a = none` the parent of `ax` is the root `[]`). When `v = az`
   simultaneously satisfies both Type (iii)-1 and Type (iii)-2, the node loses *two* distinct
   net-occurrence pairs, so `φ_{aS}(w) = φ_S(w) - 2`.
   - **Counterexample:** `Papers.arxiv_2410_06837.counterexample_type_iii_uniqueness` on
     `S = "abdaa$"` (`sentinel = '$'`), `a = 'a'`, `w = "a"`: `v = "a"`, `z = ""` (`az = "a" = v`),
     and both `('a', '$')` (Type (iii)-1) and `('d', 'a')` (Type (iii)-2) belong to
     `Φ_S("a") \ Φ_{aS}("a")`, giving `(Φ_S("a") \ Φ_{aS}("a")).card = 2`.
   - **Sharp repair:** `Papers.arxiv_2410_06837.type_iii_1_iff`,
     `Papers.arxiv_2410_06837.type_iii_2_iff` (unified across `z = ⊥` and `z ≠ ⊥` using
     `parentNode S ax = some w`), `Papers.arxiv_2410_06837.not_type_iii_both_for_pair`
     (disjointness at the pair level), and the exact cardinality equation
     `Papers.arxiv_2410_06837.netFreq_cons_add_eq` (`φ_{aS}(w) + [III-1] + [III-2] = φ_S(w) + [I] + [II]`),
     which `WeinerFinalize.applyNFUpdates` implements directly in `O(1)` time by applying all four
     independent target slots sequentially.

## Statement-by-Statement Coverage

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2410_06837.*`) | Status |
| :--- | :--- | :--- |
| Section 2 definitions (`occ`, `M(S)`, `Φ_S`, `φ_S`, `PNF(S)`, `STree(S)`, Weiner links) | `occ`, `IsRepeat`, `IsMaximalRepeat`, `netOccPairs`, `netFreq`, `posNetFreq`, `EndsWithUniqueSentinel`, `IsSuffixTreeNode`, `weinerLink`, `IsHardWeinerLink`, `IsSoftWeinerLink` (`Defs.lean`) | Faithful |
| Lemma 1 (`lem:NF_MR`, `main.tex:313-325`) | `isMaximalRepeat_of_netFreq_pos` (`Combinatorics.lean`) | Faithful |
| Problem 1 (`prob:online_NF_right_to_left`, `main.tex:357-368`) | `prependStep_delta_spec`, `onlineNFSpec`, `theorem1_online_NF` (`WeinerAlgorithm.lean`, `Complexities.lean`) | Faithful |
| Example 1 (`main.tex:398-406`) | `example1_posNetFreq`, `example1_cons_posNetFreq` (`Combinatorics.lean`) | Faithful |
| Lemma 2 (`lem:DAWG_linear`, `main.tex:492-502`) | `card_weinerLinks_le`, `card_weinerLinks_le_three_mul` (`Combinatorics.lean`) | Faithful |
| Lemma 3 (`lem:unique_pair`, `main.tex:527-548`) | `unique_right_of_mem_netOccPairs`, `unique_left_of_mem_netOccPairs` (`Combinatorics.lean`) | Faithful |
| Corollary 1 (`coro:NF_upperbound`, `main.tex:550-558`) | `netFreq_le_min_card_ext` (`Combinatorics.lean`) | Faithful |
| Lemma 4 (`lem:total_NF_upperbound`, `main.tex:560-575`) | `sum_netFreq_le_length_sub_one`, `sum_netFreq_le` (`Combinatorics.lean`) | Faithful |
| Sentinel-extension remark (`main.tex:577-595`) | `unique_repeat_with_sentinel_right` (`Combinatorics.lean`) | Faithful |
| Lemma 5 (`lem:Weiner_time`, `main.tex:636-640`) | `totalVisitedNodes_add_treeDepth_le`, `lemma5_weiner_time` (`Complexities.lean`) | Faithful |
| Lemma 6 (`lem:NF_iff`, `main.tex:661-687`) | `mem_netOccPairs_iff_suffixTree` (`WeinerStructure.lean`) | Faithful |
| Lemma 7 (`lem:type_i`, `main.tex:768-779`) | `type_i_mem_diff`, `mem_netOccPairs_cons_diff_iff` (`OnlineNFUpdate.lean`) | Faithful |
| Lemma 8 (`lem:new_node`, `main.tex:852-855`) | `counterexample_lem_new_node`, `type_ii_sharp_repair` (`OnlineNFUpdate.lean`) | Repaired (see Notes §1) |
| Lemma 9 (`lem:type-ii`, `main.tex:898-905`) | `counterexample_lem_type_ii_eq_text`, `type_ii_mem_diff`, `type_ii_mem_diff_of_ne_text` (`OnlineNFUpdate.lean`) | Repaired (see Notes §2) |
| Type (iii)-1 Lemma (`main.tex:959-966`) | `counterexample_type_iii_uniqueness`, `type_iii_1_iff`, `not_type_iii_both_for_pair` (`OnlineNFUpdate.lean`) | Repaired (see Notes §3) |
| Type (iii)-2 Lemma (`main.tex:1055-1064`) | `counterexample_type_iii_uniqueness`, `type_iii_2_iff`, `netFreq_cons_add_eq` (`OnlineNFUpdate.lean`) | Repaired (see Notes §3) |
| Theorem 1 (`main.tex:1100-1105`) | `prependStep_spec`, `onlineNFAmortized`, `onlineNF_adaptive_client`, `theorem1_online_NF` (`WeinerAlgorithm.lean`, `Complexities.lean`) | Faithful |
| Corollary 2 (`main.tex:1127-1132`) | `singleNFStep_spec`, `corollary2_single_NF` (`WeinerQueries.lean`, `Complexities.lean`) | Faithful |
| Corollary 3 (`main.tex:1136-1141`) | `allNFStep_spec`, `corollary3_all_NF` (`WeinerQueries.lean`, `Complexities.lean`) | Faithful |
| Corollary 4 (`main.tex:1149-1154`) | `allNFExtractStep_spec`, `corollary4_all_NF_extract` (`WeinerQueries.lean`, `Complexities.lean`) | Faithful |
| End-to-end non-vacuity witnesses | `nonvacuity_online_pipeline`, `nonvacuity_adaptive_client` (`Complexities.lean`) | Verified |

## Building & Verification

```bash
lake build
lake exe module-system Papers.arxiv_2410_06837
lake exe axioms --module Papers.arxiv_2410_06837
lake exe runLinter --no-build
```
