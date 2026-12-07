# Characterization of Trees with Maximum Security (`arXiv:2411.19188`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all compiled definitions, constructions, lemmas,
claims, propositions, theorems, remarks, and structural figure witnesses from Sections 1–4 of
Alochukwu et al., *Characterization of Trees with Maximum Security* (`dmtcs_14872_validated.tex`),
verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

**Paper**: Alex S. A. Alochukwu, Audace A. V. Dossou-Olory, Fadekemi J. Osaye,
Valisoa R. M. Rakotonarivo, Shashank Ravichandran, Sarah J. Selkirk, Hua Wang, and Hays Whitlatch,
*Characterization of Trees with Maximum Security*, `arXiv:2411.19188`
(Discrete Mathematics & Theoretical Computer Science, vol. 28:2, 2026, DOI:
https://doi.org/10.46298/dmtcs.14872).

## Source & Attribution

- **Title**: *Characterization of Trees with Maximum Security*
- **Author(s)**: Alex S. A. Alochukwu, Audace A. V. Dossou-Olory, Fadekemi J. Osaye, Valisoa R. M. Rakotonarivo, Shashank Ravichandran, Sarah J. Selkirk, Hua Wang, Hays Whitlatch
- **Copyright**: Copyright © 2026 Alex S. A. Alochukwu, Audace A. V. Dossou-Olory, Fadekemi J. Osaye, Valisoa R. M. Rakotonarivo, Shashank Ravichandran, Sarah J. Selkirk, Hua Wang, Hays Whitlatch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19188 (`arXiv:2411.19188v5`); DOI: https://doi.org/10.46298/dmtcs.14872; Discrete Mathematics & Theoretical Computer Science, vol. 28:2, Graph Theory (April 9, 2026) dmtcs:14872
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Scope**: Formalizes all compiled mathematical results in Sections 1–4 of
  `dmtcs_14872_validated.tex` (up to `\end{document}`), excluding
  commented-out manuscript blocks and the four open research problems in Section 5 (*Conclusions
  and future work*, `dmtcs_14872_validated.tex:2307–2325`).
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

All declarations reside strictly inside `namespace Papers.arxiv_2411_19188`:

- `Papers/arxiv_2411_19188.lean`: Top-level public module re-exporting the eight submodules below.
- `Papers/arxiv_2411_19188/Defs.lean`: Rooted leaves (`IsRootedLeaf`, `rootedLeaves`,
  `numRootedLeaves`), leaf descendants (`leafDescendants`), protection number / rank
  (`protectionNumber`), security (`security`), `l`-protected vertex counts (`IsProtected`,
  `numProtected`, `security_eq_sum_numProtected`), rank-transfer principles, and proper binary trees
  (`IsProperBinaryTree`, `card_eq_two_mul_numRootedLeaves_sub_one`).
- `Papers/arxiv_2411_19188/TreeOperations.lean`: Rooted binary gluing (`graftRoot`,
  `exists_iso_graftRoot`) and finite edge rewiring (`rewireEdges`,
  `isTree_rewireEdges_of_connected`).
- `Papers/arxiv_2411_19188/BinaryPowerTree.lean`: Perfect binary tree invariants, binary power
  representations (`IsBinaryPowerRep`, `binaryPowerRep`, `numBinaryZeros`), binary-power trees
  (`binaryPowerTree`, `security_binaryPowerTree`, `security_binaryPowerTree_binaryPowerRep`),
  complete binary subtrees (`IsCompleteBinarySubtree`), saturated vertices (`IsSaturatedVertex`,
  `saturatedVertices`), and partition vectors (`partitionVector`,
  `not_nodup_partitionVector_of_ne_binaryPowerRep`).
- `Papers/arxiv_2411_19188/SwitchingLemmas.lean`: Subtree swaps (`swapSubtrees`) and the
  security-nondecreasing switching operations (`switching_incomparable_parents`,
  `switching_ancestor_le_sibling`, `switching_ancestor_gt_sibling_parent_le`,
  `switching_ancestor_internal_insert`, `switching_ancestor_above_root_insert`,
  `exists_switching_step_of_saturated_eq_rank`).
- `Papers/arxiv_2411_19188/AlmostCompleteTree.lean`: Almost-complete proper binary trees `F(ℓ)`
  (`almostCompleteBinaryTree`), constructive algorithm step recurrence
  (`security_almostCompleteBinaryTree_step`), and security equality
  (`security_almostCompleteBinaryTree_eq_binaryPowerTree`, `security_almostCompleteBinaryTree`).
- `Papers/arxiv_2411_19188/MaxSecurityBinary.lean`: Two-stage switching and spine-insertion
  reductions (`exists_partitionVector_eq_binaryPowerRep`, `moveMinSaturatedToRoot`), optimality of
  `T_L` and `F(ℓ)` (`security_le_security_binaryPowerTree`,
  `security_le_security_almostCompleteBinaryTree`), and the closed-form maximum security theorem
  (`security_le_two_mul_sub_log_add_numBinaryZeros`, `isGreatest_security_properBinaryTree`,
  `sSup_security_properBinaryTree_eq`).
- `Papers/arxiv_2411_19188/FlipConstructions.lean`: Subtree-flip and spine-flip maximal
  constructions (`security_binaryPowerTree_flipSubtrees`, `security_binaryPowerTree_flipSpine`,
  `propFlips_seven_witness`, `nonIso_propFlips_seven`), `l`-protected vertex formulas, and
  concrete figure checks (`figRankExamplesTree_invariants`, `figMaxbin_seven_trees`,
  `nonIso_figMaxbin_seven_trees`).
- `Papers/arxiv_2411_19188/RootProtection.lean`: Extremal root protection numbers for general
  trees (`protectionNumber_root_eq_card_sub_one_iff`, `exists_root_max_protectionNumber_tree`),
  starlike trees (`protectionNumber_root_le_div_degree`, `spiderGraph_starlike_root_protectionNumber`,
  `exists_balanced_spiderGraph_protectionNumber_eq_div`), `k`-ary trees
  (`exists_root_max_protectionNumber_karyTree`), rooted complete `k`-ary trees
  (`IsRootedCompleteKaryTree`, `isRootedCompleteKaryTree_completeKaryTree`,
  `protectionNumber_root_le_log_of_isRootedFullKaryTree`,
  `protectionNumber_root_eq_log_of_isRootedCompleteKaryTree`), and fixed outdegree multisets
  (`outdegreeMultiset`, `exists_root_max_protectionNumber_of_outdegreeMultiset`).

## Source Correspondence

| Source Item (`dmtcs_14872_validated.tex`) | Lean Declaration(s) in `Papers.arxiv_2411_19188` |
|:--- |:--- |
| Section 1, Protection number (`L172–177`) | `protectionNumber`, `protectionNumber_eq_inf'`, `le_protectionNumber_iff`, `protectionNumber_eq_one_add_inf'_children` |
| Section 1, `fig:rank-examples` (`L180–218`, `L247`) | `figRankExamplesTree`, `isProperBinaryTree_figRankExamplesTree`, `figRankExamplesTree_invariants` |
| Section 1, Security (`L239–245`, `item:1`–`item:2`) | `security`, `IsProtected`, `numProtected`, `security_eq_sum_numProtected` |
| Section 2, `fig:maxbin` (`L256–323`) | `figMaxbinTree2`, `figMaxbinTree4`, `figMaxbin_seven_trees`, `nonIso_figMaxbin_seven_trees` |
| Section 2, `def:T-L` (`L331–337`) | `IsBinaryPowerRep`, `binaryPowerRep`, `binaryPowerTree`, `binaryPowerTreeRoot`, `isProperBinaryTree_binaryPowerTree`, `numRootedLeaves_binaryPowerTree` |
| Section 2, `theo:tl` (`L400–402`) | `security_le_security_binaryPowerTree`, `security_le_security_binaryPowerTree_binaryPowerRep`, `security_le_security_binaryPowerTree_of_partition` |
| Section 2.1, Saturated vertices & partition (`L409–413`) | `IsCompleteBinarySubtree`, `IsSaturatedVertex`, `saturatedVertices`, `partitionVector`, `sum_pow_protectionNumber_saturatedVertices`, `sum_two_pow_partitionVector` |
| Section 2.2, `lem:sw1` (`L535–537`) | `switching_incomparable_parents` |
| Section 2.2, `lem:sw2` (`L634–636`) | `switching_ancestor_le_sibling` |
| Section 2.2, `lem:sw3` (`L715–718`) | `switching_ancestor_gt_sibling_parent_le` |
| Section 2.2, `lem:sw4` (`L819–831`) | `switching_ancestor_internal_insert`, `switching_ancestor_above_root_insert`, `exists_switching_step_of_saturated_eq_rank` |
| Section 2.3, Claim (`L966–968`) | `nodup_partitionVector_iff`, `not_nodup_partitionVector_of_ne_binaryPowerRep`, `exists_ne_saturated_eq_protectionNumber` |
| Section 2.4, `theo:count` (`L1120–1127`) | `numBinaryZeros`, `security_binaryPowerTree_binaryPowerRep`, `security_le_two_mul_sub_log_add_numBinaryZeros`, `isGreatest_security_properBinaryTree`, `sSup_security_properBinaryTree_eq` |
| Section 2.4, `prop:flips` (`L1142–1149`) & Remark (`L1401–1403`) | `security_binaryPowerTree_flipSubtrees`, `security_binaryPowerTree_flipSpine`, `security_binaryPowerTree_flipSubtrees_of_isBinaryPowerRep`, `security_binaryPowerTree_flipSpine_of_isBinaryPowerRep`, `propFlips_seven_witness`, `nonIso_propFlips_seven` |
| Section 3, `F(ℓ)` definition & algorithm (`L1538–1544`) | `almostCompleteBinaryTree`, `almostCompleteRoot`, `isProperBinaryTree_almostCompleteBinaryTree`, `numRootedLeaves_almostCompleteBinaryTree`, `security_almostCompleteBinaryTree_step` |
| Section 3, `R(F(ℓ)) = R(T_L)` proposition (`L1907–1910`) | `security_almostCompleteBinaryTree_eq_binaryPowerTree`, `security_almostCompleteBinaryTree_eq_of_isBinaryPowerRep`, `security_almostCompleteBinaryTree`, `security_le_security_almostCompleteBinaryTree` |
| Section 4, `fig:ex1` (`L1935–1958`) | `exists_tree_root_protectionNumber_one_and_vertex_eq` |
| Section 4.1, `prop:path1` (`L2032–2035`) | `protectionNumber_le_card_sub_one`, `protectionNumber_root_eq_card_sub_one_iff`, `protectionNumber_root_eq_card_sub_one_iff_pathGraph_and_degree_eq_one`, `exists_root_max_protectionNumber_tree`, `isTree_rewireEdges_parent_leaf_and_le_protectionNumber` |
| Section 4.1, `prop:starlike1` (`L2098–2103`) & Remark (`L2116–2118`) | `protectionNumber_root_le_div_degree`, `spiderGraph_starlike_root_protectionNumber`, `balancedSpiderArms`, `exists_balanced_spiderGraph_protectionNumber_eq_div` |
| Section 4.2, `prop:prop1'` (`L2125–2127`) | `exists_root_max_protectionNumber_karyTree`, `exists_reroot_outdegreeMultiset_eq_and_le_protectionNumber` |
| Section 4.2, Complete `k`-ary tree def (`L2190–2192`) | `IsRootedCompleteKaryTree`, `isRootedCompleteKaryTree_completeKaryTree` |
| Section 4.2, `prop:kary1` (`L2270–2274`) | `card_level_eq_pow_of_le_protectionNumber`, `protectionNumber_root_le_log_of_isRootedFullKaryTree`, `protectionNumber_root_eq_log_of_isRootedCompleteKaryTree` |
| Section 4.2, `prop:proPPP` (`L2297–2299`) | `outdegreeMultiset`, `exists_root_max_protectionNumber_of_outdegreeMultiset` |
