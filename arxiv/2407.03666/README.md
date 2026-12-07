# Greedy BST on Permutation Initial Tree (`arXiv:2407.03666`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Akash Pareek, *"Greedy BST on Permutation Initial Tree"* (`arXiv:2407.03666`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms.

## Source & Attribution

- **Title**: *Greedy BST on Permutation Initial Tree*
- **Author(s)**: Akash Pareek
- **Copyright**: Copyright © 2024 Akash Pareek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03666 (`arXiv:2407.03666v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All declarations live in `namespace Papers.arxiv_2407_03666` and are exported by `Papers/arxiv_2407_03666.lean`. In addition to the paper's main theorems on permutation initial trees and preorder sequences, this formalization proves both cited external results unconditionally under standard Lean axioms:

1. **Lemma 1 (`lem:bsttogeometry`, Demaine–Harmon–Iacono–Pătraşcu, SODA 2009 Lemma 2.3)**: every online geometric arborally satisfied set algorithm `A : OnlineGeomAlg n` is simulated by an online BST algorithm `onlineBSTOfGeom A : OnlineBSTAlg n` using finger-encoded 2-3-4 recursive block trees with pure-`ℕ` amortized potential, achieving `A.cost S ≤ (onlineBSTOfGeom A).cost t₀ S ≤ 2424 * A.cost S + 2425 * n` from any valid initial BST `t₀` (and `≤ 4849 * A.cost S` whenever `n ≤ m`, in particular for all permutation sequences).
2. **Corollary 3 (`cor:preorderparinya`, Chalermsook et al., FOCS 2015 Corollary 1.5)**: `Greedy` serves every `(2, 3, 1)`-avoiding permutation (preorder sequence) in cost at most `4 * n` from the flat initial tree `I_f` (and at most `5 * n` from an arbitrary initial tree with `n`-point flat preprocessing).

### Upstream Declarations Reused

- `Mathlib.Data.Tree.Basic`: `BinaryTree`
- `CslibFrontier.DataStructure.SearchTree.Basic`: `Cslib.DataStructure.SearchTree.Ordered`, `elements`, `card_elements`, `mem_elements_node`
- `CslibFrontier.DataStructure.SplayTree.AccessLemma`: `Cslib.DataStructure.SplayTree.splaySeqTime`

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2407_03666.Defs` | Key-time grid `GridPoint`, `InRect`, `RectSatisfied`, `IsArborallySatisfied`, `optArboralCost`, `Greedy` sweep-line algorithm, mirror point sets, flat/empty/permutation initial trees, pattern avoidance, and preorder sequences / initial trees. |
| `Papers.arxiv_2407_03666.PermutationInitialTree` | Lemma 2 (`lem:notouchinitial`), Theorem 3 (`lem:samecost`), Theorem 1 (`lem:informalsamecost`), Question (`main.tex:688–690`), Corollary 1 (`cor:samecost`), and Corollary 2 (`cor:samecost1`). |
| `Papers.arxiv_2407_03666.PreorderSequences` | Definition 2 equivalence (`isPreorderSeq_iff_avoids_231`), Corollary 3 (`cor:preorderparinya`), Theorem 4 (`thm:preorder`), Theorem 2 (`thm:informalpreorder`), Definition 6 (`isPreorderInitialTree_iff`), and Corollary 4 (`cor:preorder`). |
| `Papers.arxiv_2407_03666.BSTModel` | Root-connected BST reconfiguration model (`BSTReconfig`, `BSTStep`, `BSTExecution`, `optBSTCost`), `OnlineBSTAlg`, `OnlineGeomAlg`, Definition 1 (`IsDynamicallyOptimal`), Conjecture 1 (`DynamicOptimalityConjecture`), and Conjecture 2 (`SatisfiesTraversalConjecture`). |
| `Papers.arxiv_2407_03666.Tree234` | Height-balanced 2-3-4 trees (`Tree234`, `SizedTree`, `Is234`), BST projections, local rotation reconfigurations, `joinLeftAux`/`joinRightAux`, `ofFinset`, and `split234`. |
| `Papers.arxiv_2407_03666.Tree234Spine` | Spine-inverted finger BST encodings (`invertLeft`, `invertRight`, `toFingerBT`) and left/right zippers. |
| `Papers.arxiv_2407_03666.Tree234Underflow` | Potential-bounded 2-3-4 underflow restoration (`fixLeftUnderflow`, `fixRightUnderflow`). |
| `Papers.arxiv_2407_03666.FingerSplitLeftRight` | Logarithmic-depth spine splitting (`splitInvertLeft_spec`, `splitInvertRight_spec`). |
| `Papers.arxiv_2407_03666.FingerSplitTree` | Pure-`ℕ` amortized potential `Tree234.potential`, single-key `fingerSplit_spec`, and multi-key batch split `fingerSplitBatch_spec`. |
| `Papers.arxiv_2407_03666.BlockTreeSim` | Recursive equal-timestamp `BlockTree`, arboral row extraction (`BlockTree.step_spec`), and `initBlockTree`. |
| `Papers.arxiv_2407_03666.OnlineGeometryToBST` | Lemma 1 (`onlineBSTOfGeom`, `onlineBSTOfGeom_cost_bounds`, `onlineBSTOfGeom_cost_equiv_perm`) and `Greedy` instantiation (`greedyOnlineGeomAlg`, `greedyOnlineBST`, `greedyOnlineBST_cost_equiv_perm`). |
| `Papers.arxiv_2407_03666.Witnesses` | Non-degenerate intended-domain joint-hypothesis witnesses (`n = 3, 4`) for all main theorems, corollaries, and Lemma 1. |

## Paper-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2407_03666` | Notes |
| :--- | :--- | :--- |
| Conjecture 1 (`con:dynamic`, L672–673) | `DynamicOptimalityConjecture` | Open conjecture (`Prop` def) on `splaySeqTime` and `optBSTCost`. |
| Definition 1 (L677–679) | `IsDynamicallyOptimal` | Online BST family dynamic optimality. |
| Question / Problem (L688–690) | `exists_permInitialTree_same_cost`, `exists_nonFlat_permInitialTree_same_cost` | Affirmative answer (`I_p ≠ I_f` for `2 ≤ n`). |
| Pattern avoidance & Example (L707) | `ContainsPattern`, `AvoidsPattern`, `pattern231`, `pattern12`, `avoids_pattern231_iff`, `avoids_pattern12_iff`, `example_decreasing_avoids_12` | Includes `(50, 40, 30, 20, 10)` avoiding `(1, 2)`. |
| Definition 2 (L711–712) | `preorderList`, `IsPreorderSeq`, `isPreorderSeq_iff_avoids_231` | Preorder traversal iff `(2, 3, 1)`-avoiding. |
| Conjecture 2 (`con:preorder`, L715–716) | `SatisfiesTraversalConjecture` | Open traversal conjecture (`Prop` def). |
| Theorem 1 (`lem:informalsamecost`, L731–733) | `exists_permInitialTree_same_cost`, `exists_nonFlat_permInitialTree_same_cost` | Matches `Greedy_{I_f}(S)` with non-flat `I_p` (`2 ≤ n`). |
| Theorem 2 (`thm:informalpreorder`, L739–741) | `exists_nonFlat_permInitialTree_preorder_linear` | Explicit constant `≤ 4 * n` with `I_p ≠ I_f` (`2 ≤ n`). |
| Definition 3 (L757, L788–791) | `GridPoint`, `InRect`, `RectSatisfied`, `IsArborallySatisfied`, `optArboralCost` | Arboral satisfaction and optimal superset cost. |
| Lemma 1 (`lem:bsttogeometry`, L795–798) | `OnlineGeomAlg`, `OnlineBSTAlg`, `onlineBSTOfGeom`, `onlineBSTOfGeom_cost_bounds`, `onlineBSTOfGeom_cost_equiv_of_le`, `onlineBSTOfGeom_cost_equiv_perm`, `greedyOnlineGeomAlg`, `greedyOnlineBST`, `greedyOnlineBST_cost_equiv_perm` | Proved unconditionally (`≤ 4849 * A.cost S` for `n ≤ m`). |
| Definition 4 & `Greedy` (L804, L834–838) | `greedyTouchKeys`, `greedyStep`, `greedyStateAux`, `greedyPoints`, `greedyTouchedAt`, `greedyCost`, `isArborallySatisfied_greedyPoints` | Online sweep-line `Greedy` and touched keys. |
| Definition 5 (`def:mirror`, L842–843) | `mirrorPoint`, `mirrorSet`, `mirrorSet_involutive`, `seqPoints` | Reflection across the key axis. |
| Flat / empty initial trees (L855) | `emptyInit`, `flatInit`, `greedyCost_flatInit_eq_emptyInit` | Equivalence of `I_f` and empty initial set. |
| Definition 6 (`def:initialtree`, L916–917) & Remark (L922–924) | `permInitialTree`, `IsPermutationInitialTree`, `permInitialTree_distinct_coords`, `permInitialTree_ne_flatInit`, `isPermutationInitialTree_iff` | Permutation initial trees parameterized by `Equiv.Perm (Fin n)`. |
| Lemma 2 (`lem:notouchinitial`, L964–971) | `greedy_no_touch_initial_tree`, `greedy_no_touch_permInitialTree` | No point of `I_p = ℳ(S)` is touched at any step. |
| Theorem 3 (`lem:samecost`, L1012–1031) | `greedyStateAux_mirror_eq`, `greedyTouchedAt_mirror_eq_flat`, `greedyCost_mirror_eq_flat_seq`, `greedyCost_mirror_eq_flat` | Identical per-step touched sets and total cost. |
| Corollary 1 (`cor:samecost`, L1035–1037) | `greedyCost_of_seq_eq_mirror_initialTree` | Dual form starting from `I_p` and `S = ℳ(I_p)`. |
| Corollary 2 (`cor:samecost1`, L1040–1042) | `greedyCost_mirror_eq_of_flat_eq`, `greedyCost_mirror_eq_opt_of_flat_eq_opt` | Optimality transfer when `OPT(S) = Greedy_{I_f}(S)`. |
| Corollary 3 (`cor:preorderparinya`, L1054–1057) | `greedyCost_emptyInit_le_of_avoids_231`, `greedyCost_flatInit_le_of_isPreorderSeq`, `preprocessFlat`, `isArborallySatisfied_preprocessFlat`, `greedyCost_with_preprocessing_le_of_isPreorderSeq` | Proved unconditionally (`≤ 4 * n` flat, `≤ 5 * n` preprocessed). |
| Theorem 4 (`thm:preorder`, L1062–1064) | `greedyCost_mirror_le_of_isPreorderSeq` | `Greedy_{ℳ(S)}(S) ≤ 4 * n` for preorder `S`. |
| Definition 7 (L1068–1071) | `IsPreorderInitialTree`, `isPreorderInitialTree_iff` | `(2, 3, 1)`-avoiding permutation initial tree. |
| Corollary 4 (`cor:preorder`, L1074–1076) | `exists_preorderSeq_linear_cost_of_preorderInitialTree` | Linear-cost preorder sequence `S = ℳ(I_pre)`. |
| Concrete witnesses | `witness_preorder_and_nonFlat_permInitialTree`, `witness_not_isPreorderSeq`, `witness_cor_samecost1_n3`, `witness_lem_bsttogeometry_n4` | Non-degenerate `n = 3, 4` joint-hypothesis witnesses. |

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None of the proved theorems assume any conjecture or preprint hypothesis; `DynamicOptimalityConjecture` (`con:dynamic`) and `SatisfiesTraversalConjecture` (`con:preorder`) are formalized purely as `Prop` definitions.
