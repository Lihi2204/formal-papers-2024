# An Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications to LIS

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jaehyun Koo, *"An Optimal MPC Algorithm for Subunit-Monge
Matrix Multiplication, with Applications to LIS"* (`arXiv:2404.13486`, SPAA 2024).

All definitions, intermediate lemmas, algorithms, and all six headline theorems and corollaries of
the compiled manuscript (`main.tex`) are formalized `sorry`-free in
`namespace Papers.arxiv_2404_13486` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero new axioms or megatheorems. One intermediate bound
from Section 3.3 (`main.tex:629-631`) is recorded in `## Formalization Notes` below together with
a compiling standing-hypothesis counterexample and a sharp aggregate repair proving all downstream
results unconditionally.

## Source & Attribution

- **Title**: *An Optimal MPC Algorithm for Subunit-Monge Matrix Multiplication, with Applications to LIS*
- **Author(s)**: Jaehyun Koo
- **Copyright**: Copyright © 2024 Jaehyun Koo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13486 (`arXiv:2404.13486v1`); DOI: https://doi.org/10.1145/3626183.3659974
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

- **`CslibFrontier.Algorithms.Lean.EditDistance.LCS`** (`Cslib.Algorithms.Lean.EditDistance.lcsLength`,
  `lcs`, `lcs_spec`, `length_le_lcsLength`): canonical Longest Common Subsequence specification
  used directly in `LCSReduction.lean`, `HSGridMPC.lean`, `ApplicationsLCS.lean`, and
  `HeadlineWitnesses.lean` (`cor_main_lcs`, `cor_main_semilocal_lcs`).
- **`TauCeti.Combinatorics.Young.RobinsonSchensted`** (`TauCeti.robinsonSchensted`): Schensted's
  theorem bridge (`lisLength_eq_robinsonSchensted_row0`) in `LISCombinatorics.lean`.
- **`Mathlib`**: `Equiv.Perm`, `PEquiv`, `Matrix`, `Fin`, `OrderEmbedding`, `Real.rpow`,
  `Nat.ceil`, and `Nat.log`.

## Formalization Notes

- **Lemma 3.12 (Section 3.3 per-point subgrid bound, `main.tex:629-631`, `arXiv:2404.13486`)**:
  Under the point-addition procedure described at `main.tex:627`, the manuscript states at
  `main.tex:629-631` that each point is added to at most `4` subgrid instances containing an
  interesting point. Under all standing parameter hypotheses of Section 3 (`H = 3`,
  `G = H^10 = 59049`, `n = 15 * G`, `G ≤ n`, `H ∣ n`, `G ∣ n`), a single point `r₀` lying in a
  horizontal row-band crossed by multiple demarcation-pierced columns can be added to strictly
  more than `4` (in fact `5`, and parametrically arbitrarily many) distinct subgrids that each
  contain an interesting point.
  - **Standing-hypothesis disproofs (standard Lean axioms):**
    - `Papers.arxiv_2404_13486.disproof_per_point_four_subgrids_standing_hyps`
      (`SubgridCounterexample.lean`),
    - `Papers.arxiv_2404_13486.counterexample_point_added_to_five_interesting_subgrids`
      (`SubgridCounterexample.lean`).
  - **Sharp repair (preserving all downstream results unconditionally):**
    Although the per-point bound of `4` does not hold, the *aggregate* number of `(point, subgrid)`
    insertions across all subgrids in an `M × M` grid of side length `G` is bounded by
    `4 * n + 2 * (H - 1) * (2 * M - 1)` (`Papers.arxiv_2404_13486.total_added_points_le`,
    `SubgridGeometry.lean`), which is `O(n)` whenever `H ≤ G`. Combined with
    `Papers.arxiv_2404_13486.lemma_subgrid_trivial` (`≤ (H - 1) * (2 * M - 1)` non-trivial
    subgrids), every Section 3 space and round bound—and all six headline theorems and
    corollaries—holds unconditionally.

## Summary of Formalized Source Results

Every declaration below lives in `namespace Papers.arxiv_2404_13486` and is exported from
`Papers/arxiv-2404.13486.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| **Theorem 1.1** (Main Theorem, `main.tex:215-218, 355`) | `thm_main`, `witness_thm_main` | `UnitMongeMPC.lean`, `HeadlineWitnesses.lean` |
| **Theorem 1.2** (`main.tex:224-227, 643-674`) | `thm_main_ext`, `witness_thm_main_ext` | `ApplicationsExt.lean`, `HeadlineWitnesses.lean` |
| **Theorem 1.3** (`main.tex:231-234, 676-681`) | `thm_main_lis`, `witness_thm_main_lis` | `ApplicationsLIS.lean`, `HeadlineWitnesses.lean` |
| **Corollary 1.3.1** (`main.tex:238-241`) | `cor_main_lcs`, `witness_cor_main_lcs` | `ApplicationsLCS.lean`, `HeadlineWitnesses.lean` |
| **Corollary 1.3.2** (`main.tex:247-250`) | `cor_main_semilocal_lis`, `witness_cor_main_semilocal_lis` | `ApplicationsLIS.lean`, `HeadlineWitnesses.lean` |
| **Corollary 1.3.3** (`main.tex:252-255`) | `cor_main_semilocal_lcs`, `witness_cor_main_semilocal_lcs` | `ApplicationsLCS.lean`, `HeadlineWitnesses.lean` |
| **Lemma 2.1** (Unit-Monge closure, `main.tex:310-312`) | `existsUnique_perm_minPlusProd`, `permBoxdot` | `SubunitMonge.lean` |
| **Lemma 2.2** (Subunit-Monge closure, `main.tex:314-316`) | `existsUnique_subPerm_minPlusProd`, `lemma_subPerm_closure`, `boxdot` | `SubunitMonge.lean` |
| Section 2.1, Distribution matrix injectivity (`main.tex:318`) | `distMatrix_injective` | `SubunitMonge.lean` |
| **Lemma 2.3** (Inverse Permutation, `main.tex:323-329`) | `mpcInvPermProto`, `mpcInvPermProto_correct` | `MPCToolsBasic.lean` |
| **Lemma 2.4** (Prefix Sums, `main.tex:332-335`) | `mpcPrefixScanExclProto`, `mpcPrefixScanExclProto_correct`, `fwPrefixScanExclNat_correct_and_space` | `MPCToolsBasic.lean`, `MPCFixedScan.lean` |
| **Lemma 2.5** (Sorting, `main.tex:337-342`) | `mpcSortArrayProto`, `mpcSortArrayProto_correct_and_space`, `fwSortWVec_correct_and_space` | `MPCColumnSort.lean`, `MPCFixedWidth.lean` |
| **Lemma 2.6** (Offline Rank Searching, `main.tex:344-349`) | `mpcSearchProto`, `mpcSearchProto_correct_and_space`, `fwSearchWVec_correct_and_space` | `MPCSearch.lean`, `MPCFixedWidth.lean` |
| **Lemma 3.1** (`main.tex:366-385`) | `lemma_idk` | `BlockDecomp.lean` |
| **Lemma 3.2** (`main.tex:387-399`) | `lemma_pointwisemin` | `BlockDecomp.lean` |
| **Lemma 3.3** (`main.tex:411-430`) | `lemma_inc1` | `BlockCharacterization.lean` |
| **Lemma 3.4** (`main.tex:432-451`) | `lemma_inc2` | `BlockCharacterization.lean` |
| **Lemma 3.5** (`main.tex:456-462`) | `lemma_opt1` | `BlockCharacterization.lean` |
| **Lemma 3.6** (`main.tex:463-469`) | `lemma_opt2` | `BlockCharacterization.lean` |
| **Lemma 3.7** (`main.tex:473-492`) | `lemma_char1` | `BlockCharacterization.lean` |
| **Lemma 3.8** (`main.tex:494-500`) | `lemma_char2` | `BlockCharacterization.lean` |
| **Lemma 3.9** (`main.tex:502-518`) | `lemma_char3` | `BlockCharacterization.lean` |
| **Lemma 3.10** (`main.tex:520-536`) | `lemma_char4`, `permBoxdot_eq_of_interesting_and_union` | `BlockCharacterization.lean` |
| Section 3.2, `opt(i, j)` on selected lines (`main.tex:538-582`) | `blockOpt_eq_iff_cmpCol`, `blockOpt_eq_iff_cmpRow`, `unitMongeGridLine_correct_and_space` | `SubgridGeometry.lean`, `UnitMongeGridMPC.lean` |
| **Lemma 3.11** (`main.tex:590-595`) | `lemma_subgrid_trivial`, `card_subgridIntersected_le` | `SubgridGeometry.lean` |
| Section 3.3, Local subgrid DP (`main.tex:597-621, 636`) | `solveSubgrid`, `solveSubgrid_correct` | `SubgridSolver.lean` |
| **Lemma 3.12** (Section 3.3 per-point bound, `main.tex:629-634`, repaired) | `disproof_per_point_four_subgrids_standing_hyps`, `total_added_points_le` | `SubgridCounterexample.lean`, `SubgridGeometry.lean` |
| Section 4.1, Sub-permutation reduction (`main.tex:640-674`) | `boxdot_compact`, `extendLeftSubPerm_spec`, `extendRightSubPerm_spec`, `subPermBoxdotCore_correct_and_space` | `SubunitMongeOps.lean`, `MPCToolsExt.lean`, `ApplicationsExt.lean` |
| Section 4.2, Divide-and-conquer LIS & semi-local LIS (`main.tex:676-681`) | `semilocal_lis_identity`, `global_lis_eq_sub_card`, `lisTreeCore_correct_and_space` | `LISCombinatorics.lean`, `ApplicationsLIS.lean` |
| Hunt–Szymanski LCS & semi-local LCS reduction (`main.tex:185, 236-255`) | `semilocal_lcs_eq_lis`, `lcs_eq_lis`, `hsBuild_correct_and_space` | `LCSReduction.lean`, `HSBuildMPC.lean` |

## Module Overview

- **Subunit-Monge Algebra & Combinatorics**: `SubunitMonge.lean`, `SubunitMongeOps.lean`,
  `BlockDecomp.lean`, `BlockCharacterization.lean`, `SubgridGeometry.lean`, `SubgridSolver.lean`,
  `SubgridCounterexample.lean`, `LISCombinatorics.lean`, `LCSReduction.lean`.
- **MPC Model, Word Packing, Sorting & Scaling**: `MPCModel.lean`, `MPCRoute.lean`,
  `MPCTreeScan.lean`, `MPCToolsBasic.lean`, `ColumnSortMath.lean`, `MPCColumnSort.lean`,
  `MPCSearch.lean`, `MPCFixedWidth.lean`, `MPCFixedScan.lean`, `MPCReplicate.lean`,
  `MPCScaling.lean`.
- **Section 3 — `O(1)`-Round Unit-Monge Matrix Multiplication (`thm_main`)**:
  `UnitMongeStage1.lean`, `UnitMongeCuts.lean`, `UnitMongeGridBase.lean`, `UnitMongeGridMPC.lean`,
  `UnitMongeStepPrep.lean`, `UnitMongeStepEnum.lean`, `UnitMongeStepEnumCols.lean`,
  `UnitMongeStepAssign.lean`, `UnitMongeStepAssignSpec.lean`, `UnitMongeStepDeliver.lean`,
  `UnitMongeStepDeliverPts.lean`, `UnitMongeStepSolve.lean`, `UnitMongeStepSolveLocal.lean`,
  `UnitMongeStep.lean`, `UnitMongeTree.lean`, `UnitMongeMPC.lean`.
- **Section 4.1 — Rectangular Sub-Permutation Multiplication (`thm_main_ext`)**:
  `MPCToolsExt.lean`, `SubPermExtBuild.lean`, `SubPermExtRight.lean`, `SubPermRecover.lean`,
  `ApplicationsExt.lean`.
- **Section 4.2 — Batched Block-Diagonal Multiplication, LIS & LCS (`thm_main_lis`,
  `cor_main_semilocal_lis`, `cor_main_lcs`, `cor_main_semilocal_lcs`)**:
  `BatchedSubPermMath.lean`, `BatchedSubPermScan.lean`, `BatchedSubPermRank.lean`,
  `BatchedSubPermLeft.lean`, `BatchedSubPermRight.lean`, `BatchedSubPermMPC.lean`,
  `LISTreeAlgebra.lean`, `LISTreePrep.lean`, `LISTreeBlockBounds.lean`, `LISTreeStep.lean`,
  `ApplicationsLIS.lean`, `HSGridMPC.lean`, `HSBuildMPC.lean`, `ApplicationsLCS.lean`.
- **Witnesses & Entrypoint**: `HeadlineWitnesses.lean`, `../arxiv-2404.13486.lean`.

## Verification

All 57 modules build cleanly under Lean `v4.36.0` with `module`, passing:

- `lake build`
- `lake exe module-system Papers.arxiv_2404_13486`
- `lake exe axioms --module Papers.arxiv_2404_13486`
- `lake exe runLinter --no-build`
