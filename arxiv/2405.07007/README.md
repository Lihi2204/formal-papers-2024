# Formalization of arXiv:2405.07007

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of P. R. Mishra, Yogesh Kumar, Susanta Samanta, and Atul Gaur,
*"A New Algorithm for Computing Branch Number of Non-Singular Matrices over Finite Fields"*
(`arXiv:2405.07007`, DOI `10.1007/978-3-031-71073-5_9`).

All compiled definitions, lemmas, propositions, theorems, remarks, Algorithm 1, and worked
examples in `main.tex` are formalized unconditionally under
standard Lean axioms inside `namespace Papers.arxiv_2405_07007`, with sharp `q > 2` repairs
(paired with compiling `q = 2` counterexamples and asymptotic disproofs) for Theorem 3 and the
Subsection 4.1 complexity theorem.

## Source & Attribution

- **Title**: *A New Algorithm for Computing Branch Number of Non-Singular Matrices over Finite Fields*
- **Author(s)**: P. R. Mishra, Yogesh Kumar, Susanta Samanta, Atul Gaur
- **Copyright**: Copyright © 2024 P. R. Mishra, Yogesh Kumar, Susanta Samanta, Atul Gaur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07007 (`arXiv:2405.07007v2`); DOI: https://doi.org/10.1007/978-3-031-71073-5_9
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2405_07007.Defs` | Differential/linear branch numbers, linear-code minimum-distance bridges, MDS equivalence, and `3 × 3` separation witness |
| `Papers.arxiv_2405_07007.BranchNumber` | Theorem 1 (half-weight reduction), Lemma 1 (scalar classes `S_k` and counts), Theorem 2, Remark 3, Remark 4, and Algorithm 1 correctness |
| `Papers.arxiv_2405_07007.SpecialMatrices` | Involutory matrices, recursive characteristic-2 block Hadamard matrices (Footnote 2), and single-multiplication Algorithm 1 variant |
| `Papers.arxiv_2405_07007.Complexity` | Proposition 1, Lemma 2, Theorem 3 (`q > 2` repair + `q = 2` disproofs), Theorem 4 (`n, q \ge 4`), and Subsection 4.1 Theorem |
| `Papers.arxiv_2405_07007.Examples` | Computable `GF256 ≃+* AdjoinRoot (X^8 + X^4 + X^3 + X^2 + 1)`, Example 1 structure, full Example 2 proof, and non-involutory Hadamard witness |
| `Papers.arxiv_2405_07007.KhazadMDS` | Full kernel-verified MDS proof for Example 1 (`\mathcal{B}_d = \mathcal{B}_l = 9`, Algorithm 1 output, and minima on `S_1`–`S_4`) |

## Source-to-Lean Correspondence

All Lean declarations below live in `namespace Papers.arxiv_2405_07007`.

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1 (`Def_diff_branch`, L132–140) | `weightSum`, `diffBranchNumber` | Faithful |
| Definition 2 (`Def_lin_branch`, L142–149) | `linBranchNumber`, `linBranchNumber_eq_diffBranchNumber_transpose` | Faithful |
| Remark 1 (`Remark_min_dis_is_branch_number`, L151–153) | `diffBranchNumber_eq_hammingMinDist_generatedBy_fromCols_transpose`, `linBranchNumber_eq_hammingMinDist_euclideanDual_fromCols_transpose`, `linBranchNumber_eq_hammingMinDist_generatedBy_fromCols`, `diffBranchNumber_eq_hammingMinDist_euclideanDual_fromCols` | Faithful (see Note 2) |
| Remark 2 (`Remark_max_branch`, L155–157) | `diffBranchNumber_le_card_add_one`, `linBranchNumber_le_card_add_one`, `diffBranchNumber_eq_card_add_one_iff_isMDS`, `diffBranchNumber_eq_card_add_one_iff_linBranchNumber_eq_card_add_one`, `exists_invertible_diffBranchNumber_ne_linBranchNumber` | Faithful |
| Theorem 1 (`Thm_The_Branch_Number_nonsingular_matrix`, L164–170) | `diffBranchNumber_eq_sInf_half_weight`, `linBranchNumber_eq_sInf_half_weight` | Faithful |
| Lemma 1 (`lem_representative_elements`, L284–290) & `|S_k|` (L319) | `scalarRel`, `equivalence_scalarRel`, `scalarClass`, `weightSet`, `repSet`, `repSet_class_inj`, `weightSet_eq_biUnion_repSet`, `weightFinset`, `repFinset`, `card_weightFinset`, `card_repFinset` | Faithful |
| Theorem 2 (`thm_branch_no`, L322–327) | `diffBranchNumber_eq_sInf_repSet`, `linBranchNumber_eq_sInf_repSet` | Faithful |
| Remark 3 (L350–352) | `repSetWith`, `repSetWith_class_inj`, `weightSet_eq_biUnion_repSetWith`, `diffBranchNumber_eq_sInf_repSetWith` | Faithful |
| Algorithm 1 (`Algorithm1`, L357–382) | `algStep`, `getBranchNumberLoop`, `getBranchNumberWith`, `getBranchNumber`, `getBranchNumberWith_eq_diffBranchNumber`, `getBranchNumber_eq_diffBranchNumber`, `getBranchNumber_transpose_eq_linBranchNumber` | Faithful |
| Example 1 (`branch_no_exm`, L387–415) | `khazadPoly`, `irreducible_khazadPoly`, `GF256`, `gf256RingEquivAdjoinRoot`, `khazadMatrix`, `isBlockHadamard_khazadMatrix`, `isInvolutory_khazadMatrix`, `khazad_repFinset_cards`, `diffBranchNumber_khazadMatrix`, `linBranchNumber_khazadMatrix`, `getBranchNumber_khazadMatrix`, `getBranchNumberSpecial_khazadMatrix`, `khazad_min_S1`, `khazad_min_S2`, `khazad_min_S3`, `khazad_min_S4` | Faithful |
| Remark 4 (`Remark_Filtering_classes`, L418–420) | `filtering_step_sound` | Faithful |
| Example 2 (L424–459) | `ex2Matrix`, `ex2MatrixInv`, `ex2Matrix_mul_ex2MatrixInv`, `isUnit_ex2Matrix`, `ex2Matrix_inv_eq`, `ex2_min_S1`, `ex2_min_S2`, `diffBranchNumber_ex2Matrix`, `getBranchNumber_ex2Matrix` | Faithful |
| Eq. `complexity_eqn` (L468) | `algMultCount`, `algMultCount_eq_sum_card_repFinset` | Faithful |
| Proposition 1 (`prp_complexity_naive`, L473–475) | `naiveMultCount`, `naiveMultCount_le`, `naiveMultCount_isBigO`, `naiveMultCount_isBigO_prod` | Faithful |
| Lemma 2 (`Lemma_combinatorial`, L488–493) | `combinatorial_sum_le`, `combinatorial_sum_counterexample_q2` | Faithful (see Note 3) |
| Eq. `complexity_thm_eqn_2` (L569) | `centralBinom_lt_four_pow_div_sqrt`, `choose_half_lt_two_pow_div_sqrt` | Faithful |
| Theorem 3 (`complexity_thm`, L541–544) | `algComplexityBound`, `algMultCount_lt_algComplexityBound`, `algMultCount_isBigO`, `algMultCount_isBigO_prod`, `algComplexityBound_lt_algMultCount_29_2`, `not_algMultCount_isBigO_q2`, `algMultCount_q2_le` | Sharp repair for `q > 2` + `q = 2` disproofs (see Note 1) |
| Theorem 4 (`thm:4.3`, L592–594) | `complexityGap`, `complexityGap_eq`, `complexityGap_strictMono_n`, `complexityGap_strictMono_q`, `hasDerivAt_complexityGap_q`, `complexityGap_four_four_eq`, `complexityGap_pos`, `algComplexityBound_lt_naiveBound`, `algMultCount_lt_naiveMultCount_of_four_le`, `algComplexityBound_isLittleO_naive` | Faithful (see Note 3) |
| Subsection 4.1 & Footnote 2 (L623–636) | `IsInvolutory`, `IsBlockHadamard`, `firstRowSum`, `IsBlockHadamard.mul_self_eq_rowSum_sq_smul_one`, `IsBlockHadamard.inv_eq_rowSum_sq_inv_smul`, `IsBlockHadamard.hammingNorm_inv_mulVec`, `diffBranchNumber_eq_sInf_repSet_one_side`, `getBranchNumberSpecial`, `getBranchNumberSpecial_eq_diffBranchNumber_of_isInvolutory`, `getBranchNumberSpecial_eq_diffBranchNumber_of_isBlockHadamard`, `hadamardNonInvolWitness` | Faithful |
| Subsection 4.1 Theorem (L637–640) | `specialAlgMultCount`, `specialAlgComplexityBound`, `specialAlgMultCount_lt_bound`, `specialAlgMultCount_isBigO`, `specialAlgMultCount_isBigO_prod`, `specialAlgComplexityBound_lt_specialAlgMultCount_29_2`, `not_specialAlgMultCount_isBigO_q2` | Sharp repair for `q > 2` + `q = 2` disproofs (see Note 1) |
| Remark 6 (L646–648) | `linBranchNumber_eq_diffBranchNumber_transpose`, `linBranchNumber_eq_sInf_half_weight`, `linBranchNumber_eq_sInf_repSet`, `getBranchNumber_transpose_eq_linBranchNumber` | Faithful |

## Formalization Notes

1. **Missing `q > 2` hypothesis in Theorem 3 (`complexity_thm`, `main.tex:541–544`) and Subsection 4.1 Theorem (`main.tex:637–640`, `arXiv:2405.07007`)**:
   Both proofs invoke Lemma 2 (`Lemma_combinatorial`, `main.tex:488–493`), whose hypothesis requires `q > 2` (at `q = 2`, Lemma 2 already fails at `n = 9`, proved in `combinatorial_sum_counterexample_q2`). When `q = 2`, the statement of Theorem 3 and the Subsection 4.1 theorem does not hold either pointwise or asymptotically:
   - Pointwise strict inequality fails at `n = 29, q = 2`, where `algMultCount 29 2 = 239424614626 > 2^{29 + 3/2} \cdot 29^{3/2}` (`algComplexityBound_lt_algMultCount_29_2`) and `specialAlgMultCount 29 2 > 2^{29 + 1/2} \cdot 29^{3/2}` (`specialAlgComplexityBound_lt_specialAlgMultCount_29_2`).
   - Asymptotically as `n → ∞` at fixed `q = 2`, `algMultCount (2m) 2 = \Theta(m^2 2^{2m})` outgrows `algComplexityBound (2m) 2 = O(m^{3/2} 2^{2m})` by a factor `\sqrt{n}`, disproved unconditionally under standard Lean axioms in `not_algMultCount_isBigO_q2` and `not_specialAlgMultCount_isBigO_q2`. The true binary-field bound is `algMultCount n 2 \le n^2 2^n` (`algMultCount_q2_le`).
   - Under the sharp hypothesis `1 \le n` and `2 < q` (which is automatically satisfied in Theorem 4 where `n, q \ge 4`), both the strict inequalities and the asymptotic `O(\cdot)` bounds hold (`algMultCount_lt_algComplexityBound`, `algMultCount_isBigO`, `algMultCount_isBigO_prod`, `specialAlgMultCount_lt_bound`, `specialAlgMultCount_isBigO`, `specialAlgMultCount_isBigO_prod`).

2. **Row-space vs. column-space convention in Remark 1 (`Remark_min_dis_is_branch_number`, `main.tex:151–153`, `arXiv:2405.07007`)**:
   Definitions 1 and 2 (`main.tex:132–149`) define `\mathcal{B}_d(M)` via column action `x \mapsto M x` and `\mathcal{B}_l(M)` via `x \mapsto Mᵀ x`. Under the standard row-space generator-matrix convention (`x \mapsto x ᵥ* G`), the linear code generated by `[I | Mᵀ]` has codewords `(x, M x)` and minimum distance `\mathcal{B}_d(M)` with Euclidean dual minimum distance `\mathcal{B}_l(M)` (`diffBranchNumber_eq_hammingMinDist_generatedBy_fromCols_transpose`, `linBranchNumber_eq_hammingMinDist_euclideanDual_fromCols_transpose`), whereas the row-space code generated by `[I | M]` has minimum distance `\mathcal{B}_l(M)` and Euclidean dual minimum distance `\mathcal{B}_d(M)` (`linBranchNumber_eq_hammingMinDist_generatedBy_fromCols`, `diffBranchNumber_eq_hammingMinDist_euclideanDual_fromCols`). As witnessed by the invertible `3 × 3` matrix `diffNeLinWitness` over `\mathbb{F}_3` (`exists_invertible_diffBranchNumber_ne_linBranchNumber`), `\mathcal{B}_d(M) = 2 \neq 3 = \mathcal{B}_l(M)`, so the row-space code generated by `[I | M]` does not in general have minimum distance `\mathcal{B}_d(M)`.

3. **Proof-step completions in Lemma 2 and Theorem 4 (`arXiv:2405.07007`)**:
   - The induction proof of Lemma 2 (`main.tex:496–538`) steps from `n - 1` to `n + 1`; in Lean we supply both base cases `n = 1` and `n = 2` (both hold as `0 \le 0`).
   - In the proof of Theorem 4 (`main.tex:610`), differentiating `\log_2(q / \sqrt{q - 1})` with respect to `q` includes the positive factor `1 / \ln 2`; `hasDerivAt_complexityGap_q` proves the exact derivative formula while preserving the strict monotonicity and sign conclusions.

## Upstream Libraries Reused

- **Mathlib**: `Mathlib.InformationTheory.Hamming` (`hammingNorm`), `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, `Mathlib.RingTheory.AdjoinRoot`, `Mathlib.Algebra.Field.ZMod`, `Mathlib.Analysis.Asymptotics.Defs`, `Mathlib.Analysis.SpecialFunctions.Log.Base`, `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.Analysis.Calculus.Deriv.Basic`.
- **TauCeti**: `TauCeti.InformationTheory.Coding.{Basic, Matrix, EuclideanDual, MinimumDistance.Basic, GeneratorParityCheck}`, `TauCeti.InformationTheory.Hamming`.
- **PaperLib**: `PaperLib.InformationTheory.Coding.SingletonBound` (`TauCeti.IsMDS`, `TauCeti.isMDS_iff_isMDS_euclideanDual`).
