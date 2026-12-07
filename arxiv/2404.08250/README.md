# Formalization of `arXiv:2404.08250`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Systematic Construction Approach for All $4\times 4$ Involutory MDS Matrices* by Yogesh Kumar, P. R. Mishra, Susanta Samanta, and Atul Gaur (`arXiv:2404.08250`).

## Source & Attribution

- **Title**: *A Systematic Construction Approach for All $4\times 4$ Involutory MDS Matrices*
- **Author(s)**: Yogesh Kumar, P. R. Mishra, Susanta Samanta, Atul Gaur
- **Copyright**: Copyright © 2024 Yogesh Kumar, P. R. Mishra, Susanta Samanta, Atul Gaur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.08250 (`arXiv:2404.08250v2`); DOI: https://doi.org/10.1007/s12190-024-02142-z
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, facts, lemmas, propositions, theorems, corollaries, remarks, worked examples (Examples 1 and 2 over $\mathbb{F}_{2^4}$), literature-form equivalences (Section 3.1), and Algorithm 1 correctness from `main.tex` are formalized and proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2404_08250`.

- **Scope note on Table 1 (`main.tex:1163-1177`):** Section 5 includes Table 1, which reports experimental exhaustive search counts of $4 \times 4$ involutory MDS matrices over $\mathbb{F}_{2^m}$ for $m = 3, \ldots, 8$ (up to $255^5$ representative tuples). Those empirical benchmark counts are not formalized as theorems; the underlying theoretical counting formula $|\mathcal{M}_4| = (|F| - 1)^3 |\mathcal{R}_4 \cap \mathcal{M}_4|$ (`card_mdsInvolutorySet`) and the soundness, completeness, and duplicate-freeness of Algorithm 1 (`algorithm1_correct`) are proved in full generality over every finite field of characteristic 2.
- **Terminology note on Proposition 1:** The paper uses "nilpotent of index 2" for any matrix satisfying $N^2 = 0$ (including $N = 0$ when $M = I_n$). `proposition_1` formalizes `(M + 1) ^ 2 = 0 ∧ IsNilpotent (M + 1) ∧ (M + 1).rank ≤ n / 2` over any field of characteristic 2.

## Upstream Carriers Reused

- `PaperLib.InformationTheory.Coding.SingletonBound`: `TauCeti.IsMDS` (MDS linear codes).
- `TauCeti.InformationTheory.Coding.Systematic.Basic`: systematic generator matrices `generatedBy` and `Matrix.fromCols`.
- `CslibFrontier.Foundations.Data.Matrix.TotallyRegular`: `Matrix.IsTotallyRegular` (nonsingularity of all square submatrices).
- `Mathlib`: `GaloisField`, `AdjoinRoot`, `PerfectField` / `frobeniusEquiv`, `CharP F 2` / `CharTwo`, `Matrix.rank`, `Matrix.adjugate`, `Matrix.fromBlocks`, `Matrix.IsDiag`.

## Module Structure

- `Papers/arxiv_2404_08250.lean`: root export module importing all submodules.
- `Papers/arxiv_2404_08250/Preliminaries.lean`: MDS matrices, involutory matrices, Theorem 1, Fact 1, Lemma 1, and $2n \times 2n$ block-matrix API (`InBlockNonsing` for $\mathcal{L}_{2n}$).
- `Papers/arxiv_2404_08250/EvenOrder.lean`: Proposition 1, Theorem 2, Theorem 3, Section 3.1 equivalences (`yang2021Form`, `samanta2023Form`), and Theorem 6.
- `Papers/arxiv_2404_08250/OrderFour.lean`: $\mathcal{M}_4$, $\mathcal{D}_4$, $\mathcal{R}_4$, Proposition 2, Remark 1, Theorem 4, Corollary 1, Theorem 5, unique factorization of $\mathcal{M}_4$, Remark 2, and Algorithm 1 correctness.
- `Papers/arxiv_2404_08250/Examples.lean`: existence of a root of $x^4 + x + 1$ in `GaloisField 2 4`, worked Examples 1 and 2, and intended-domain non-vacuity witness `nonvacuity_gf16`.

## Statement-to-Declaration Map

All declarations live in `namespace Papers.arxiv_2404_08250`.

| Paper item (`main.tex`) | Lean declaration | Module |
| --- | --- | --- |
| Theorem 1 (`\label{thm:1}`, L111–113) | `theorem_1` | `Preliminaries` |
| Definition 1 (MDS matrix, L115–117) | `IsMDSMatrix` | `Preliminaries` |
| Fact 1 (L121–123) | `fact_1`, `isMDSMatrix_iff_isTotallyRegular` | `Preliminaries` |
| Definition 2 (Involutory matrix, L127–129) | `IsInvolutory` | `Preliminaries` |
| Lemma 1 (`\label{lem:1}`, L137–139) | `lemma_1`, `lemma_1_diagonal` | `Preliminaries` |
| Class $\mathcal{L}_{2n}$ (L102–107) | `InBlockNonsing` | `Preliminaries` |
| Bijection $M \mapsto M + I$ (L149–151) | `involutoryEquivSquareZero` | `EvenOrder` |
| Proposition 1 (`\label{prp:1}`, L153–174) | `proposition_1`, `proposition_1_two_mul` | `EvenOrder` |
| Theorem 2 (`\label{thm:2}`, L182–199) | `theorem_2`, `rank_add_one_eq_of_inBlockNonsing` | `EvenOrder` |
| Theorem 3 (`\label{thm:3}`, L203–334) | `involutoryBlockForm`, `theorem_3` | `EvenOrder` |
| Section 3.1 literature forms (L338–390) | `yang2021Form_eq_involutoryBlockForm`, `samanta2023Form_eq_involutoryBlockForm` | `EvenOrder` |
| Spaces $\mathcal{M}_4, \mathcal{D}_4, \mathcal{R}_4, [R]$ (L401–431) | `mdsInvolutorySet`, `normDiagSet`, `repSet`, `repMDSSet`, `diagConjClass` | `OrderFour` |
| Proposition (unnumbered, L436–471) | `proposition_2`, `proposition_2_pow_two` | `OrderFour` |
| Example 1 (L475–535) | `ex1Matrix`, `example_1` | `Examples` |
| Remark 1 (L538–540) | `remark_1` | `OrderFour` |
| Theorem 4 (`\label{thm:4}`, L546–619) | `theorem_4` | `OrderFour` |
| Corollary 1 (`\label{cor:1}`, L623–641) | `corollary_1` | `OrderFour` |
| Theorem 5 (`\label{thm:5}`, L646–845) | `theorem_5`, `existsUnique_rep_diag_of_mem_mdsInvolutorySet`, `mdsInvolutorySet_eq_biUnion`, `repProdDiagEquiv`, `card_mdsInvolutorySet` | `OrderFour` |
| Example 2 (L851–954) | `ex2Matrix`, `ex2RepMatrix`, `example_2` | `Examples` |
| Theorem 6 (`\label{thm:6}`, L958–1111) | `theorem_6` | `EvenOrder` |
| Remark 2 (L1126–1128) | `det_submatrix_three_ne_zero_of_isInvolutory`, `remark_2`, `isMDSMatrix_four_iff_ordered_minors` | `OrderFour` |
| Algorithm 1 (L1130–1157) | `algSearchSpace`, `algRepOfTuple`, `algValidTuples`, `algOutput`, `algorithm1_correct` | `OrderFour` |
| Intended-domain witness ($\mathbb{F}_{2^4}$) | `exists_root_gf16`, `nonvacuity_gf16` | `Examples` |
