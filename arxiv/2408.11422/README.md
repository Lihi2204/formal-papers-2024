# Scenario-Based Robust Optimization of Tree Structures (`arXiv:2408.11422v1`)

Complete Lean 4 (`v4.36.0`) formalization of Spyros Angelopoulos, Christoph Dürr, Alex Elenter,
and Georgii Melidi, *"Scenario-Based Robust Optimization of Tree Structures"* (`arXiv:2408.11422v1`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Scenario-Based Robust Optimization of Tree Structures*
- **Author(s)**: Spyros Angelopoulos, Christoph Dürr, Alex Elenter, Georgii Melidi
- **Copyright**: Copyright © 2024 Spyros Angelopoulos, Christoph Dürr, Alex Elenter, Georgii Melidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11422v1 (`arXiv:2408.11422v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Remark 15 is formalized as a `Prop` definition `Papers.arxiv_2408_11422.FairnessConjecture` rather than an axiom, accompanied by unconditional proofs of its base cases (`fairnessConjecture_of_countOnes_le_one`, `fairnessConjecture_of_countZeros_le_one`).

## Modules

All declarations live in `namespace Papers.arxiv_2408_11422` and are publicly re-exported by
[`Papers/arxiv_2408_11422.lean`](Papers/arxiv_2408_11422/):

- [`BSTDefs.lean`](Papers/arxiv_2408_11422/BSTDefs.lean): Definition 1 (`IsBSTLevelVector`), BST cost/ratio/regret metrics,
  level capacity bounds, Example 2, and the BST MILP formulation.
- [`RobustBST.lean`](Papers/arxiv_2408_11422/RobustBST.lean): Algorithms 1 & 2 (`R-bst`), Theorem 4 (`⌈log₂(k+1)⌉`
  competitive ratio), Theorem 5 (`O(k n²)` segment-tree & Knuth implementation + Word-RAM bound),
  and Theorem 6 (`⌈log₂(k+1)⌉` lower bound).
- [`RobustBSTHardness.lean`](Papers/arxiv_2408_11422/RobustBSTHardness.lean): Theorem 3 (`NP`-hardness of 2-scenario robust
  BST optimization under worst-case cost, competitive ratio, and regret).
- [`RobustHuffman.lean`](Papers/arxiv_2408_11422/RobustHuffman.lean): Valid Huffman level vectors, Kraft characterization,
  HT MILP formulation, Algorithm 3 (`R-ht`), Theorem 8 (`⌈log₂ k⌉` regret upper bound),
  Proposition 9 (`O(k n log n)` Word-RAM time), Theorem 10 (`⌊log₂ k⌋` regret lower bound), and
  Corollary 11 (`⌈log₂ k⌉ + 1` / `⌊log₂ k⌋ + 1` competitive ratio bounds).
- [`HuffmanECP.lean`](Papers/arxiv_2408_11422/HuffmanECP.lean): `EqualCardinalityPartition` `NP`-hardness reduction and
  counterexample witness for the `u_j` exchange step in `main.tex:451`.
- [`RobustHuffmanHardness.lean`](Papers/arxiv_2408_11422/RobustHuffmanHardness.lean): Theorem 7 (`NP`-hardness of 2-scenario
  robust Huffman tree optimization under worst-case cost, competitive ratio, and regret).
- [`BSTDedication.lean`](Papers/arxiv_2408_11422/BSTDedication.lean): Proposition 12 (reduction to dedicated BST instances
  for arbitrary `k ≥ 1` scenarios).
- [`FairnessBSTDefs.lean`](Papers/arxiv_2408_11422/FairnessBSTDefs.lean): Equation (2) (`uniformOptBSTCost`), constructive
  complete BST optimality, binary-string scenario counts/costs/regrets, Definition 13 (`IsFair`,
  `RegretPoint`, `Dominates`, `ParetoFront`), and the `0001` non-antitonicity witness.
- [`FairnessBSTBounds.lean`](Papers/arxiv_2408_11422/FairnessBSTBounds.lean): Gap-tree embedding, Lemma 14
  (`exists_zero_oneRegret_tree_le`), and exact sharpness on `1 0^a 1^{b-1}`
  (`lemma12_sharp_lower_bound`).
- [`FairnessBST.lean`](Papers/arxiv_2408_11422/FairnessBST.lean): Executable Pareto-frontier dynamic program
  (`dpMinOneRegret`, `mem_paretoFront_iff_dp`), `O(n^5 log^2 n)` and `O(n^{1+2k} log^{2k-2} n)`
  complexity bounds, and Remark 15 (`FairnessConjecture` plus unconditional base cases).

## Claim-to-Declaration Mapping

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2408_11422.*`) | Module |
| :--- | :--- | :--- |
| Definition 1 (L98–100) | `IsBSTLevelVector`, `bstLevelVec_isBSTLevelVector`, `exists_isBST_le_of_isBSTLevelVector` | `BSTDefs` |
| Example 2 (L136–189) | `ex1F1`, `ex1F2`, `ex1Tree1`–`ex1Tree5`, `example1_costs`, `example1_optCosts`, `example1_distinct_optima` | `BSTDefs` |
| Theorem 3 (L202–237) | `RobustBSTCost`, `RobustBSTCompRatio`, `RobustBSTRegret`, `robustBSTCost_npHard`, `robustBSTCompRatio_npHard`, `robustBSTRegret_npHard`, `robustBST_hardness_nonvacuous` | `RobustBSTHardness` |
| Algorithms 1 & 2 (L240–272) | `minLevelTable`, `procedureA`, `rbstTree`, `rbstOfScenarios`, `rbstTree_isBST` | `RobustBST` |
| Theorem 4 (L274–290) | `rbst_level_le`, `rbst_competitive_ratio`, `rbst_competitive_ratio_metric` | `RobustBST` |
| Theorem 5 (L292–302) | `SegTree`, `rbstFastTree`, `rbstFastTree_eq_rbstOfScenarios`, `rbstFastOps_le`, `knuthBST_scenarios_wordRAM_time` | `RobustBST` |
| Theorem 6 (L304–321) | `bstLowerBoundScenarios`, `rbst_lower_bound`, `rbst_lower_bound_tree` | `RobustBST` |
| Theorem 7 (L342–462) | `EqualCardinalityPartition`, `equalCardinalityPartition_npHard`, `RobustHTCost`, `RobustHTCompRatio`, `RobustHTRegret`, `robustHTCost_npHard`, `robustHTCompRatio_npHard`, `robustHTRegret_npHard`, `robustHT_hardness_nonvacuous` | `HuffmanECP`, `RobustHuffmanHardness` |
| Algorithm 3 (L466–485) | `rhtTree`, `rht_level_le`, `rhtMinLength`, `rhtMinLength_isValid` | `RobustHuffman` |
| Theorem 8 (L490–498) | `rht_regret_general_le`, `rht_regret_le` | `RobustHuffman` |
| Proposition 9 (L500–506) | `rhtMinLength_isValid`, `rht_wordRAM_time` | `RobustHuffman` |
| Theorem 10 (L508–525) | `htLowerBoundScenarios`, `ht_regret_lower_bound` | `RobustHuffman` |
| Corollary 11 (L528–536) | `one_le_optHTCost`, `ht_comp_upper_bound`, `ht_comp_lower_bound` | `RobustHuffman` |
| Proposition 12 (L544–573) | `IsDedicatedInstance`, `bstSplitFreq`, `bstSplit_optBSTCost_eq`, `bstSplit_tree_dominates`, `exists_dedicated_bst_instance`, `dedicated_instance_metrics_ge` | `BSTDedication` |
| Equation (2) (L586–589) | `uniformOptBSTCost`, `uniformOptBSTCost_cast_int`, `uniformOptBSTCost_eq_optBSTCostNat` | `FairnessBSTDefs` |
| Definition 13 (L593–605) | `IsFair`, `RegretPoint`, `Dominates`, `ParetoFront`, `exact_fair_not_antitone` | `FairnessBSTDefs` |
| Lemma 14 (L612–621) | `exists_zero_oneRegret_tree_le`, `lemma12_sharp_lower_bound`, `smallestAlpha`, `smallestAlpha_le` | `FairnessBSTBounds`, `FairnessBST` |
| Section 4.1 DP & complexity (L672–706) | `regretLoss`, `subRegret_node`, `dpMinOneRegret`, `dpMinOneRegret_spec`, `dpMinOneRegret_antitone`, `mem_paretoFront_iff_dp`, `dpStepCount_le`, `dpMultiStepCount_le` | `FairnessBST` |
| BST & HT MILPs (Equations (3)–(7), L746–766) | `BST_MILP_Feasible`, `bst_milp_feasible_iff`, `HT_MILP_Feasible`, `ht_milp_feasible_iff` | `BSTDefs`, `RobustHuffman` |
| Remark 15 (L803–806) | `FairnessConjecture`, `fairnessConjecture_of_countOnes_le_one`, `fairnessConjecture_of_countZeros_le_one` | `FairnessBST` |

## Upstream Reuse

The formalization directly reuses upstream `Cslib`, `CslibFrontier`, and `Mathlib` definitions and
theorems:

- **Optimal BSTs**: `Cslib.DataStructure.SearchTree.BinaryTree`, `searchVisits`,
  `Cslib.Algorithms.Lean.OptimalBST.{IsBST, optCost, optTree, optCost_le_treeCost, treeCost_optTree, sum_knuth_window_le}`,
  and `Cslib.Algorithms.WordRAM.OptimalBST.knuthProgram_spec`.
- **Huffman coding & Kraft's inequality**: `Cslib.Algorithms.Lean.Huffman.{CodeTree, exists_isPrefixFree_iff_kraft_le_one, treeOfCodebook_spec, huffman_spec}`,
  `InformationTheory.IsPrefixFree`, and `Cslib.Algorithms.WordRAM.Huffman.huffmanProgram_spec`.
- **Complexity theory & polynomial-time reductions**: `Cslib.Complexity.{NPHard, Partition, Partition_npHard}`
  and the `Turing.MultiTapeTM.ComputableInPolyTime` library over binary `encNat`, `encList`, and
  `encPair` encodings.

## Formalization Notes

During formalization of `arXiv:2408.11422v1`, five minor source discrepancies were observed and
documented with compiling standard-Lean-axioms witnesses:

1. **Definition 1 (`main.tex:98-100`)**: The level-vector axioms
   (`1 ≤ L_i ≤ n` plus strict separation between equal levels) are satisfied by every genuine BST
   (`bstLevelVec_isBSTLevelVector`) and every valid level vector is componentwise dominated by a
   genuine BST (`exists_isBST_le_of_isBSTLevelVector`), so all optimal costs, competitive ratios,
   and regrets agree identically. However, the condition does not characterize exact BST depth
   vectors: `Papers.arxiv_2408_11422.levelVec_not_exact_bst` shows that `L = ![3, 1, 2]` satisfies
   Definition 1 while no 3-node BST has `bstLevelVec 3 t = ![3, 1, 2]`.
2. **Example 2 (`main.tex:136-189`)**: In the compiled TikZ figure (`main.tex:156-169`), the third
   and fourth tree diagrams are swapped relative to the numerical cost table printed directly below
   them. `Papers.arxiv_2408_11422.example1_costs` and `example1_distinct_optima` verify the exact
   costs of all five 3-node BSTs and confirm the paper's conclusion that worst-case cost,
   competitive ratio, and regret each have a distinct unique optimal tree.
3. **Theorem 7 proof exchange step (`main.tex:451`)**: The statement of
   Theorem 7 holds unconditionally across all three metrics. However, the exchange step claimed in
   `main.tex:451` (moving a key `u_j` from level `m + 2` to level `m + 3` while moving a key `v_i`
   from `m + 3` to `m + 2`) can increase the scenario-2 cost because `F²(u_j) = M ≥ M - a_i = F²(v_i)`.
   `Papers.arxiv_2408_11422.ecp_paper_exchange_counterexample` exhibits an explicit NO-instance
   `a = [1, 1, 1, 3] ∉ EqualCardinalityPartition` whose level vector `![4, 4, 4, 3, 3, 4, 1]`
   (placing a `u_j` key at level `m + 2 = 3`) achieves the YES-threshold in both scenarios. We prove
   Theorem 7 (`robustHTCost_npHard`, `robustHTCompRatio_npHard`, `robustHTRegret_npHard`) via a
   clean `(3n + 1)`-key reduction from `Partition` padded with `≥ n = 2^m` zeros (`X = 0`), where
   `OPT₁ = OPT₂` and a tangent-line Kraft bound (`kraft_tangent_ineq`) enforces the exact reduction.
4. **Huffman MILP constraint typo (`main.tex:761`)**: The displayed inequality `main.tex:761` writes
   `|\{i : L_i = \ell\}|` inside the sum over `b = 0, …, \ell`, whereas the expanded linear
   constraint immediately below (`main.tex:765`) uses the intended index `x_{b,i}` (corresponding
   to `L_i = b`). `Papers.arxiv_2408_11422.ht_milp_feasible_iff` proves exact equivalence of the
   expanded MILP (`main.tex:765`) with Kraft-valid level vectors of bounded worst-case cost.
5. **Definition 13 exact vs. bounded `0`-regret (`main.tex:593-596,610,702`)**:
   Under literal exact equality `0`-regret `= α` (`main.tex:594-595`), the minimum achievable
   `1`-regret is not non-increasing in `α` (contrary to `main.tex:610`):
   `Papers.arxiv_2408_11422.exact_fair_not_antitone` verifies on `s = 0001` that the minimum
   `1`-regret for exact `α = 0, 1, 2, 3` is `(2, 1, 2, 0)`. Under the bounded formulation (`0`-regret
   at most `α`, as explicitly stated in the DP correctness proof on `main.tex:702`), the DP
   `dpMinOneRegret` is antitone (`dpMinOneRegret_antitone`), satisfies Lemma 14 (`smallestAlpha_le`),
   and characterizes the exact Pareto frontier (`mem_paretoFront_iff_dp`).
