# Construction of All MDS and Involutory MDS Matrices (`arXiv:2403.10372`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *"Construction of all MDS and involutory MDS matrices"* by Yogesh Kumar, P. R. Mishra, Susanta Samanta, Kishan Chand Gupta, and Atul Gaur (`arXiv:2403.10372`, DOI `10.3934/amc.2024033`).

All definitions, lemmas, theorems, corollaries, algorithms, worked examples, Appendix A conditions, and exact Table 1 and Table 2 numerical counts ($\mathbb{F}_{2^2}$, $\mathbb{F}_{2^3}$, and $\mathbb{F}_{2^4}$) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `native_decide`, and zero megatheorems.

## Source & Attribution

- **Title**: *Construction of all MDS and involutory MDS matrices*
- **Author(s)**: Yogesh Kumar, P. R. Mishra, Susanta Samanta, Kishan Chand Gupta, Atul Gaur
- **Copyright**: Copyright © 2024 Yogesh Kumar, P. R. Mishra, Susanta Samanta, Kishan Chand Gupta, Atul Gaur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10372 (`arXiv:2403.10372v2`); DOI: https://doi.org/10.3934/amc.2024033
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2403_10372.lean` | Public root umbrella re-exporting all mathematical modules. |
| `Papers/arxiv_2403_10372/Defs.lean` | MDS matrices (`IsMDSMatrix`, reusing `CslibFrontier.Foundations.Data.Matrix.TotallyRegular`, `PaperLib.InformationTheory.Coding.SingletonBound`, `TauCeti.InformationTheory.Coding.Systematic.Basic`), Theorem 1, Definition 1, Fact 1, Lemma 1, Definition 2 (`IsInvolutory`), quadratic residues, representative matrices (`repMatrix`, `IsRepMatrix`), `RepTriple`, `phiMap`, and `SatisfiesRepConditions`. |
| `Papers/arxiv_2403_10372/Characterization.lean` | Unique `Φ`-factorization (Theorem 2), positive cases of Remark 2, involutory liftability characterization (Theorem 3, Corollary 1), `|M₁| = (-1)^n |R - U|`, Theorems 4–5, Corollary 2 (`n ≤ 4`), Algorithms 1–2 correctness, and the `5 × 5` counterexample to sufficiency (Remark 3). |
| `Papers/arxiv_2403_10372/Counting3.lean` | Exact `3 × 3` counting over $\mathbb{F}_{2^m}$: Lemma 2, Theorem 6, Corollary 3 (plus `6554730` over $\mathbb{F}_{2^3}$ and `18381431250` over $\mathbb{F}_{2^4}$), unconditional proof of Lemma 3, and Corollary 4. |
| `Papers/arxiv_2403_10372/Examples.lean` | Jacobi complementary-minor criterion for involutory MDS matrices, `RingEquiv` cardinality transfer, explicit `GF8` ($\mathbb{F}_2[\alpha]/(\alpha^3+\alpha+1)$) and `GF16` ($\mathbb{F}_2[\beta]/(\beta^4+\beta+1)$), Examples 1–2, `5 × 5` disproof of Remark 2 over $\mathbb{F}_{2^4}$, and joint non-vacuity witnesses. |
| `Papers/arxiv_2403_10372/Section5Cond.lean` | Section 5 parameterization `paramR4`, all 15 Appendix A non-vanishing polynomials (`AppendixACond`), equivalence `isMDSMatrix_repMatrix_paramR4_iff`, and Table 1 & Table 2 zero counts over $\mathbb{F}_{2^2}$. |
| `Papers/arxiv_2403_10372/Counting4Inv.lean` | Normalized `4 × 4` involutory MDS parameterization (`normInvMat`, `IsNormInvMDS4`), swap/Frobenius orbit invariance, and Table 2 counts over $\mathbb{F}_{2^3}$ (`48` and `7^3 × 48`). |
| `Papers/arxiv_2403_10372/Counting4Inv16.lean` | Table 2 counts over $\mathbb{F}_{2^4}$ (`71856` and `15^3 × 71856`) via `(a₁ ↔ a₄) × Frobenius` orbit reduction and unscaled single-variable pre-filtering. |
| `Papers/arxiv_2403_10372/Counting4MDS.lean` | Projective and Frobenius symmetries (`rowGen`, `pairGen`, `repMDS4Count23_inv`), pairwise row characterization `isMDSMatrix_repMatrix_rows3_iff`, and Table 1 counts over $\mathbb{F}_{2^3}$ (`720` and `7^7 × 720`). |
| `Papers/arxiv_2403_10372/Counting4MDS16.lean` | Table 1 counts over $\mathbb{F}_{2^4}$ (`464227344` and `15^7 × 464227344`) via three-stage kernel-verified orbit certificates (`Mask16`, `125` pair roots, `3802` checked pair words, `364` sorted row words). |
| `Papers/arxiv_2403_10372/FiniteFieldTables.lean` | Internal O(1)-dispatch enumerated lookup tables `E8 ≃ GF8` and `E16 ≃ GF16` (privately imported by the counting modules). |
| `Papers/arxiv_2403_10372/Counting4MDS16Data.lean` | Internal precomputed generator-word tables kernel-verified by `Counting4MDS16`. |

## Paper-to-Lean Result Mapping

All declarations live in `namespace Papers.arxiv_2403_10372`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Theorem 1 (`main.tex:126-129`) | `systematic_code_isMDS_iff`, `isMDS_generatedBy_one_fromCols_iff_isTotallyRegular` |
| Definition 1 & Fact 1 (`main.tex:130-141`) | `IsMDSMatrix`, `isMDSMatrix_iff_systematic_code`, `isMDSMatrix_iff_forall_submatrix_det_ne_zero` |
| Lemma 1 (`main.tex:142-146`) | `isMDSMatrix_diagonal_mul_mul_diagonal_iff` |
| Definition 2 (`main.tex:148-152`) | `IsInvolutory`, `isInvolutory_iff_mul_self`, `isInvolutory_iff_eq_inv` |
| Representative matrix `M₁` & map `Φ` (`main.tex:156-215`) | `repMatrix`, `IsRepMatrix`, `RepTriple`, `phiMap`, `phiEquiv` |
| Theorem 2 (`main.tex:170-215`) | `existsUnique_repTriple`, `mdsMatrixEquiv`, `card_mdsMatrix_eq_pow_mul_card_repMDS` |
| Remark 2 (`main.tex:221-223`) | Positive cases: `not_isInvolutory_of_isRepMatrix_two`, `not_isInvolutory_of_isRepMatrix_three`, `not_isInvolutory_of_isRepMatrix_even_char_two`; `5 × 5` counterexample: `remark2CounterexampleM₁`, `exists_isRepMatrix_and_isInvolutory_and_isMDSMatrix_five` (see Formalization Notes) |
| Theorem 3 (`main.tex:227-313`) | `IsRepInvolutoryLiftable`, `isInvolutory_phiMap_iff`, `exists_involutory_phiMap_iff`, `involutoryMDSEquivCharTwo`, `card_involutoryMDS_eq_pow_mul_card_repInvolutoryMDS_char_two` |
| Corollary 1 (`main.tex:315-322`) | `IsInvolutory.rep_diag_div_isQuadraticResidue`, `IsInvolutory.rep_inv_zero_zero_isQuadraticResidue`, `IsInvolutory.rep_inv_div_symm`, `IsInvolutory.rep_inv_zero_symm` |
| Determinant identity (`main.tex:351`) | `det_repMatrix_eq_det_sub_allOnes` |
| Theorem 4 (`main.tex:328-364`) | `SatisfiesRepConditions`, `IsMDSMatrix.satisfiesRepConditions` |
| Theorem 5 (`main.tex:366-391`) | `SatisfiesRepConditions.det_submatrix_ne_zero_of_mem` |
| Corollary 2 (`main.tex:393-398`) | `isMDSMatrix_repMatrix_iff_of_le_four`, `isMDSMatrix_repMatrix_iff_two`, `isMDSMatrix_repMatrix_iff_three`, `isMDSMatrix_repMatrix_iff_four` |
| Remark 3 (`main.tex:400-425`) | `exists_satisfiesRepConditions_not_isMDSMatrix_five` |
| Algorithm 1 (`main.tex:427-458`) | `algorithm1Set`, `algorithm1Set_eq_mdsSet` |
| Example 1 (`main.tex:465-489`) | `ex1M_eq_phiMap`, `ex1M_isMDSMatrix`, `ex12M₁_isRepMatrix`, `ex12M₁_isMDSMatrix` |
| Algorithm 2 (`main.tex:491-536`) | `algorithm2Set`, `algorithm2Set_eq_involutoryMDSSet`, `IsRepInvolutoryLiftable.unique_alpha_char_two` |
| Example 2 (`main.tex:544-579`) | `ex2M_isInvolutory`, `ex2M_isMDSMatrix`, `ex2M_eq_phiMap`, `ex2Theta_eq_alpha_div_lambda`, `ex12M₁_mul_ex2M₁Inv`, `ex2M₁Inv_entry_eq`, `ex12M₁_isRepInvolutoryLiftable` |
| Lemma 2 (`main.tex:584-613`) | `RepMDS3Cond`, `isMDSMatrix_repMatrix_mat2_iff` |
| Theorem 6 (`main.tex:615-748`) | `card_repMDS_three_char_two` |
| Corollary 3 & Section 5 `3 × 3` counts (`main.tex:750-754, 818`) | `card_mds_three_char_two`, `card_mds_three_card_eight`, `card_mds_three_card_sixteen` |
| Lemma 3 (`main.tex:756-760`) | `card_repInvolutoryMDS_three_char_two`, `card_involutoryMDS_three_char_two` |
| Corollary 4 (`main.tex:762-764`) | `card_nonInvolutoryMDS_three_char_two` |
| Section 5 conditions & Appendix A (`main.tex:766-816, 1055-1086`) | `paramR4`, `AppendixACond`, `Sec5Cond3`, `Sec5Cond4`, `isMDSMatrix_repMatrix_paramR4_iff` |
| Table 1 ($\mathbb{F}_{2^2}, \mathbb{F}_{2^3}, \mathbb{F}_{2^4}$, `main.tex:818, 822-829`) | `card_repMDS_four_card_four`, `card_mds_four_card_four`, `card_repMDS_four_card_eight`, `card_mds_four_card_eight`, `card_repMDS_four_card_sixteen`, `card_mds_four_card_sixteen` |
| Table 2 ($\mathbb{F}_{2^2}, \mathbb{F}_{2^3}, \mathbb{F}_{2^4}$, `main.tex:820, 832-840`) | `card_repInvolutoryMDS_four_card_four`, `card_involutoryMDS_four_card_four`, `card_repInvolutoryMDS_four_card_eight`, `card_involutoryMDS_four_card_eight`, `card_repInvolutoryMDS_four_card_sixteen`, `card_involutoryMDS_four_card_sixteen` |

## Formalization Notes

1. **Remark 2 (`Remark:M1_not_involutory`, `main.tex:221-223`, `arXiv:2403.10372`)**: Remark 2 states (citing Gupta et al., Remark 3) that matrices of the representative form $M_1$ can never be involutory. This statement holds for orders $n = 2$ and $n = 3$ over arbitrary fields (`Papers.arxiv_2403_10372.not_isInvolutory_of_isRepMatrix_two`, `Papers.arxiv_2403_10372.not_isInvolutory_of_isRepMatrix_three`), as well as for every even order $n = 2k$ in characteristic $2$ (`Papers.arxiv_2403_10372.not_isInvolutory_of_isRepMatrix_even_char_two`, where the $(0,0)$-entry of $M_1^2$ equals $n \cdot 1 = 0 \ne 1$). However, for odd orders $n \ge 5$ in characteristic $2$, representative MDS matrices can be involutory: in `Papers/arxiv_2403_10372/Examples.lean`, we construct an explicit $5 \times 5$ involutory representative MDS matrix `Papers.arxiv_2403_10372.remark2CounterexampleM₁` over $\mathbb{F}_{2^4} = \mathbb{F}_2[\beta]/(\beta^4 + \beta + 1)$ (whose $4 \times 4$ core `remark2CounterexampleR` has all entries outside $\{0, 1\}$), proving `Papers.arxiv_2403_10372.remark2Counterexample_isRepMatrix`, `Papers.arxiv_2403_10372.remark2Counterexample_isInvolutory`, `Papers.arxiv_2403_10372.remark2Counterexample_isMDSMatrix`, and the field-independent existence theorem `Papers.arxiv_2403_10372.exists_isRepMatrix_and_isInvolutory_and_isMDSMatrix_five` for every finite field of cardinality $16$. None of the main results of the paper (Theorems 2–6, Lemmas 1–3, Corollaries 1–4, Algorithms 1–2, Tables 1–2) depend on Remark 2, as Theorem 3 applies uniformly including the case $\alpha_1 = \dots = \alpha_n = 1$.

## Verification

Build and check all gates from the repository root:

```bash
lake build
lake exe module-system Papers.arxiv_2403_10372
lake exe axioms --module Papers.arxiv_2403_10372
lake exe runLinter --no-build
```
