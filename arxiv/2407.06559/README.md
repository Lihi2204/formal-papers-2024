# Subspaces, Subsets, and Motzkin Paths (`arXiv:2407.06559`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Jonathan D. Farley and Murali K. Srinivasan, *"Subspaces, subsets, and Motzkin paths"* (`arXiv:2407.06559`, *European Journal of Combinatorics*, 2025, DOI `10.1016/j.ejc.2025.104173`).

## Scope

Every definition, example, lemma, proposition, theorem, remark, and algorithm in the paper (`bp.tex`) is formalized inside `namespace Papers.arxiv_2407_06559` on canonical `Mathlib` and `PaperLib` carriers (`Combinatorics.MotzkinPath`, `Order.IsSymmetricChain`, `Order.IsSymmetricChainDecomp`, `Matrix.IsReducedRowEchelon`, `qBinom`, and `Submodule F (Fin n → F)`).

- **Section 1 (Introduction)**: Motzkin path weights `w(P, q)`, graded poset rank functions, symmetric Boolean subsets and decompositions (SBD), induced symmetric chain decompositions (SCD), Example `UHDHUUHDD`, **Theorem 1.1** (`qBinom_eq_sum_motzkinPath` and `qBinom_eq_sum_motzkinPath_poset`), and **Theorem 1.2** (`main_psiPath_fiber_sbd`).
- **Section 2 (Involutions and Motzkin Paths)**: Galois numbers, the Goldman–Rota recurrence (`galoisNumber_succ_succ`), involutions, arc spans, crossing numbers, weights, Example 2.1 (`invWeight_exampleInv9`), **Theorem 2.2** (`qBinom_eq_sum_involution`, `galoisNumber_eq_sum_involution`, and `qBinom_five_eq`), Biane's map (`bianePath`), Example 2.3 (`bianePath_exampleInv6`), **Lemma 2.4** (`card_bianePath_eq_prod_down_height`), and **Lemma 2.5** (`sum_bianePath_pow_invWeight`).
- **Section 3 (Subspaces and Motzkin Paths)**: Left/right pivotal columns (`leftPivots`, `rightPivots`), unique RREF (`rrefOfSubspace`), sections `S_j`, essential/inessential columns (`IsEssential`), primary subspaces (`IsPrimary`), **Theorem 3.4** (`psiStep_eq_level_iff_not_isEssential`, `psiStep_eq_up_iff_isEssential_pivotal`, `psiStep_eq_down_iff_isEssential_nonpivotal`), **Theorem 3.1** (`psiPath`), Example 3.2 (`psiStep_exMap`), Example 3.3 (`isEssential_exMapMatrix_iff`, `not_isEssential_zero_of_not_isPivotCol`, `not_isEssential_zero_iff_row_eq_single`, `not_isEssential_last_of_isPivotCol`, `not_isEssential_last_iff_col_eq_zero`), Example 3.6 (`psiStep_primaryEx`, `psiPath_eq_uudhudhdPath_iff`), **Theorem 3.5** (`card_primary_psiPath_eq`, `fintypeCard_primary_psiPath_eq`, `natCard_primary_psiPath_eq`), Sherman–Morrison–Woodbury, **Lemma 3.7** (`vvPhi`, `dotProduct_vvPhi_ne_neg_one`), lexically first bases, single- and multi-column deletion/insertion (`delMatrix`, `insMatrix`, `delSet`, `insSet`), **Lemmas 3.8–3.12** (including explicit `LinearIndependent` row-index-set preservation `linearIndependent_rows_delMatrix_iff`, `linearIndependent_rows_insMatrix_iff`, `linearIndependent_rows_sectionMatrix_insMatrix_of_lt_iff`, and `linearIndependent_rows_sectionMatrix_delMatrix_of_lt_iff`), **Theorem 3.13** (`isSymmetricBooleanSubset_booleanBlock`, `isSymmetricBooleanDecomp_subspace`) valid over an arbitrary field `F` (covering the Arbitrary-Field Remark), Example 3.14 (`Examples.lean`), and the **SCD Algorithm** (`scdCoverStep`, `scdCoverStep_eq_some_covBy`, `scdCoverStep_eq_none_iff_isTop`, `isSymmetricChainDecomp_subspace`, and the Example 3.14 algorithm trace `scdCoverStep_primaryEx`, `scdCoverStep_insSet_primaryEx_three`, `scdCoverStep_insSet_primaryEx_three_six`, `scdCoverStep_insSet_primaryEx_six`).
- **Section 4 (A Problem)**: Complex vector space `ℂ[P]`, up operator (`upOp`), homogeneous elements, symmetric Jordan chains and bases (`IsSymmetricJordanChain`, `IsSymmetricJordanBasis`, linear independence `IsSymmetricJordanChain.linearIndependent`), standard orthogonality (`IsOrthogonalJordanBasis`), support relations (`ChainSupportedBy`, `SjbSupportsScd`), and the open problem statements (`ChainProdSjbSupportsScdQuestion`, `ExplicitSubspaceSjbSupportsScdQuestion`, `SubspaceSjbSupportsScdQuestion`). Note that Section 4 poses open questions rather than proving theorems, and the external canonical SJB constructions from `[S2]` (binary Hamming / chain product, without unweighted standard orthogonality) and `[S3]` (subspace lattice via Goldman–Rota, orthogonal under the standard inner product) are existentially quantified (`∃ 𝒥`) in these `Prop` statements rather than explicitly constructed in Lean (`ExplicitSubspaceSjbSupportsScdQuestion` fixes the canonical SCD `explicitSCD K n` and `subspaceRank`, while `SubspaceSjbSupportsScdQuestion` existentially quantifies over any SCD `𝒞` and rank function `r`).

## Formalization Notes

None.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2407_06559.lean` | Umbrella re-exporting all 12 paper modules |
| `Papers/arxiv_2407_06559/MotzkinWeight.lean` | Sections 1 & 4: Motzkin weights, SBD/SCD theory, `upOp`, SJB, and open questions |
| `Papers/arxiv_2407_06559/Involutions.lean` | Section 2.1: Galois numbers, Goldman–Rota recurrence, involutions, Example 2.1, Theorem 2.2 |
| `Papers/arxiv_2407_06559/BianeMap.lean` | Section 2.2: Biane's map, Example 2.3, Lemma 2.4, Lemma 2.5, algebraic proof of Theorem 1.1 |
| `Papers/arxiv_2407_06559/PivotMap.lean` | Section 3.1: RREF, `leftPivots`/`rightPivots`, sections, `IsEssential`, `IsPrimary`, Theorems 3.1 & 3.4, Examples 3.2, 3.3(iii) & 3.6 matrix |
| `Papers/arxiv_2407_06559/VogtVoigt.lean` | Section 3.2: `Γ(b, c)`, Sherman–Morrison–Woodbury, Lemma 3.7 (`vvPhi`), lexically first basis & row-independence invariance |
| `Papers/arxiv_2407_06559/PrimaryCount.lean` | Section 3.2a: normalized vectors, path step reductions, horizontal-step case of Theorem 3.5 |
| `Papers/arxiv_2407_06559/PrimaryCountDown.lean` | Section 3.2b: down-step case and complete proof of Theorem 3.5 |
| `Papers/arxiv_2407_06559/ColumnOps.lean` | Section 3.3a: `delMatrix` and Lemma 3.8 over an arbitrary field |
| `Papers/arxiv_2407_06559/ColumnInsert.lean` | Section 3.3b: `insMatrix`, Lemma 3.9, and Lemma 3.10 over an arbitrary field |
| `Papers/arxiv_2407_06559/MultiColumnOps.lean` | Section 3.3c: `delSet`/`insSet`, Lemma 3.11, and Lemma 3.12 over an arbitrary field |
| `Papers/arxiv_2407_06559/SymmetricBooleanDecomp.lean` | Section 3.4 & 4: Theorem 3.13 (arbitrary field), Theorem 1.2, poset-theoretic proof of Theorem 1.1, explicit SCD algorithm, and `ExplicitSubspaceSjbSupportsScdQuestion` |
| `Papers/arxiv_2407_06559/Examples.lean` | Section 3: Examples 3.3(i)–(ii), Example 3.6 `iff` characterization, 3.14 matrices & Boolean block, and SCD algorithm trace |

## Source & Attribution

- **Title**: *Subspaces, subsets, and Motzkin paths*
- **Author(s)**: Jonathan D. Farley, Murali K. Srinivasan
- **Copyright**: Copyright © 2025 Jonathan D. Farley, Murali K. Srinivasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06559 (`arXiv:2407.06559v1`); DOI: https://doi.org/10.1016/j.ejc.2025.104173; European Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
