# Coding for Composite DNA to Correct Substitutions, Strand Losses, and Deletions (`arXiv:2404.12868v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sections 2–6 and the Appendix of *"Coding for Composite DNA to Correct Substitutions, Strand Losses, and Deletions"* (`arXiv:2404.12868v1`) inside `namespace Papers.arxiv_2404_12868`.

## Source & Attribution

- **Title**: *Coding for Composite DNA to Correct Substitutions, Strand Losses, and Deletions*
- **Author(s)**: Frederik Walter, Omer Sabary, Antonia Wachter-Zeh, Eitan Yaakobi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.12868 (`arXiv:2404.12868v1`); DOI: `10.1109/ISIT57864.2024.10619202`; 2024 IEEE International Symposium on Information Theory (ISIT)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Claim 13 (`\label{cla:indel}`, `isit-composite-dna.tex:542`, `arXiv:2404.12868v1`)**: The compiled statement asserts $B_t^{\mathbb{ID}}(\mathbf{c}) \cap B_t^{\mathbb{ID}}(\mathbf{c}') = \emptyset \iff B_t^{\mathbb{D}}(\mathbf{c}) \cap B_t^{\mathbb{D}}(\mathbf{c}') = \emptyset$ for all $\mathbf{c}, \mathbf{c}' \in [0, M]^n$ without an upper bound on $t$ (the restriction $t \le n$ is only introduced later in Section 5.2, line 579, and Definition 4 places no upper bound on $t$). Whenever $M \ge 1$ and $t > M n$, no $t$ deletions can be performed on an $M \times n$ binary matrix, so $B_t^{\mathbb{D}}(\mathbf{c}) = \emptyset$ and the deletion balls are trivially disjoint, whereas $t$ insertions or indels can always reach a common $M$-row binary array, so $B_t^{\mathbb{ID}}(\mathbf{c}) \cap B_t^{\mathbb{ID}}(\mathbf{c}') \neq \emptyset$. The formalization commits both the standard-Lean-axioms refutation (`Papers.arxiv_2404_12868.claimThirteen_unguarded_false`, `Papers.arxiv_2404_12868.disjoint_delBall_and_not_disjoint_indelBall_of_lt`, and the explicit $M = 2, n = 2, t = 5$ counterexample `Papers.arxiv_2404_12868.claimThirteen_counterexample_two_two_five` at $\mathbf{c} = (0, 0) \neq (0, 1) = \mathbf{c}'$) and the sharp repaired equivalence under `t ≤ M * n` (`Papers.arxiv_2404_12868.disjoint_indelBall_iff_disjoint_delBall`, `Papers.arxiv_2404_12868.isIndelCode_iff_isDelCode`, and `Papers.arxiv_2404_12868.maxIndelCodeCard_eq_maxDelCodeCard`).
- **Example 5 (`\label{exa:errors}`, `isit-composite-dna.tex:330`)**: In the displayed matrix $R^{\mathbb{L}}$ (row 2, column 3 in 1-based indexing), the printed entry is `1` while the displayed matrix $X$ has `0` in that position; $R^{\mathbb{L}} \in B_1^{\mathbb{L}}(\mathbf{x})$ nevertheless holds via a column-permuted representation $X' \in \mathcal{X}(\mathbf{x})$ (`Papers.arxiv_2404_12868.exampleOneStrandLossMatrix_mem_strandLossBall`).
- **Construction A (`\label{con:strandloss}`, `isit-composite-dna.tex:514`)**: The coordinate quantifier printed as $\forall j \in [0, n]$ is formalized over all $n$ coordinates (`j : Fin n`) in `Papers.arxiv_2404_12868.strandLossCode`.

## Scope & Statement Notes

- **Formalized source version**: `arXiv:2404.12868v1` (`isit-composite-dna.tex`).
- **Scope and statement notes**:
  - All formalizable definitions, propositions, claims, theorems, corollaries, constructions, and examples from Sections 2–6 and the Appendix are formalized.
  - Claim 9, Theorem 11, Construction A, and Theorem 12 assume `t ≤ M` matching Definition 3 (`\label{def:strandloss}`, $t \in [1, M]$).
  - Claim 13 in Section 5 is formalized under the tight boundary hypothesis `t ≤ M * n`, together with formal refutation theorems and an explicit counterexample at $M = 2, n = 2, t = 5$ for $t > M n$ (see `## Formalization Notes` above).
  - Construction C and Theorem 20 in Section 6 assume `1 ≤ t` and `t < M` matching the paper's positive-integer parameters $M > 1$ and $t < M$.

## Canonical Shared Foundations

The formalization builds on shared coding-theory foundations:
- `PaperLib.InformationTheory.Coding.Insdel`: pure insertion–deletion sequences `List.HasInsdelSeq`, LCS distance identity, and `Set.IsInsdelCorrecting`.
- `PaperLib.InformationTheory.Coding.VarshamovTenengolts`: `TauCeti.deleteAt`, `TauCeti.delSubBall`, `TauCeti.vtSyndrome`, and `TauCeti.vtCode`.
- `PaperLib.InformationTheory.Coding.RunCount`: `List.numRuns`, `List.IsRunBlockDecomp`, `Coding.numRuns`, and Levenshtein's single-deletion ball size theorem `Coding.ncard_delSubBall_one_zero_eq_numRuns`.
- `PaperLib.InformationTheory.Coding.DeletionCode`: `Coding.IsDeletionCode`, `Coding.binaryMaxDeletionCodeCard`, `Coding.vtCode_isDeletionCode`, `Coding.finL1Dist`, `Coding.finLInfDist`, `Coding.IsL1Code`, `Coding.maxL1CodeCard`, `Coding.IsLInfCode`, and `Coding.maxLInfCodeCard`.
- `PaperLib.InformationTheory.Coding.BinaryHamming` and `TauCeti.InformationTheory.Coding.*`: `TauCeti.binaryHammingCode`, `TauCeti.hammingMinDist_binaryHammingCode`, `TauCeti.natCard_binaryHammingCode`, `Set.hammingMinDist`, and `TauCeti.repetitionCode`.

## Module & Source Correspondence

| Module | Paper Sections & Items | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2404_12868/Defs.lean) | Sec 2, Defs 1–4, 21–22 (App.), Prop 10, Ex 5 | `matrixSet`, `ncard_matrixSet_eq_prod_choose`, `sum_ncard_matrixSet_eq_pow`, `avg_ncard_matrixSet_eq`, `IsErrorCode`, `maxErrorCodeCard`, `maxErrorCodeCard_le_sum_maxErrorCodeCardOn`, `subBall`, `strandLossBall`, `delBall`, `insBall`, `indelBall`, `exampleOne*` |
| [SubstitutionAndStrandLoss.lean](Papers/arxiv_2404_12868/SubstitutionAndStrandLoss.lean) | Sec 3 (`\label{sec:substitution}`, Def 6, Claim 7) & Sec 4 (`\label{sec:strandloss}`, Def 8, Claim 9, Thm 11, Constr A, Thm 12) | `finL1Dist_ge_iff_disjoint_subBall`, `isSubCode_iff_isL1Code`, `maxSubCodeCard_eq_maxL1CodeCard`, `finLInfDist_ge_iff_disjoint_strandLossBall`, `isStrandLossCode_iff_isLInfCode`, `maxStrandLossCodeCard_eq_and_le`, `strandLossCode`, `strandLossCode_isStrandLossCode`, `maxStrandLossCodeCard_eq_ceil_div_pow`, `strandLossCode_five_three_one_witness` |
| [SingleDeletion.lean](Papers/arxiv_2404_12868/SingleDeletion.lean) | Sec 5 intro (`\label{sec:deletion}`, Claim 13) & Sec 5.1 (Thm 14) | `delBall_subset_indelBall`, `disjoint_indelBall_iff_disjoint_delBall`, `isIndelCode_iff_isDelCode`, `maxIndelCodeCard_eq_maxDelCodeCard`, `disjoint_delBall_and_not_disjoint_indelBall_of_lt`, `claimThirteen_counterexample_two_two_five`, `rowSupportSet`, `mem_rowSupportSet_iff`, `ncard_delBall_one_eq`, `ncard_delBall_one_two_two_witness` |
| [DeletionCodes.lean](Papers/arxiv_2404_12868/DeletionCodes.lean) | Sec 5.2 (Def 15, Thm 16) & Sec 5.3 (Constr B, Thm 17, Cor 18, Kulkarni–Kiyavash odd-$M$ comparison, Ex 19) | `maxDelCodeCard_le_ceil_div_pow_mul_of_le`, `maxDelCodeCard_le_ceil_div_pow_mul`, `compositeVTSyndrome`, `compositeVTCode`, `compositeVTCode_isDelCode`, `exists_compositeVTCode_ncard_ge`, `binaryMaxDeletionCodeCard_one_le`, `maxDelCodeCard_one_le_of_odd`, `exampleTwo*` |
| [CombinedCodes.lean](Papers/arxiv_2404_12868/CombinedCodes.lean) | Sec 6 (Constr C, Thm 20, decoder & binary Hamming / repetition instantiations) | `strandLossSubBall`, `mem_strandLossSubBall_iff_sub_then_loss`, `IsStrandLossSubCode`, `isSingleSubCode_iff_three_le_hammingDist`, `strandLossSubCode`, `ncard_le_ncard_strandLossSubCode`, `decodeStrandLossSub`, `decodeStrandLossSub_eq_of_mem_strandLossSubBall`, `strandLossSubCode_isStrandLossSubCode`, `strandLossSubCode_binaryHammingFinCode_isStrandLossSubCode`, `strandLossSubCode_four_three_one_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
```
