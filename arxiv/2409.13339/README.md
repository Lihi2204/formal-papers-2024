# On Commutators of Unipotent Matrices of Index 2

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Kennett L. Dela Rosa and Juan Paolo C. Santos, *On commutators of unipotent matrices of index 2* (`main_v6.tex`, cross-checked against `LAA__On_commutators_of_unipotent_matrices_of_index_2-9.pdf`, `arXiv:2409.13339`, DOI `10.1016/j.laa.2025.02.003`).

**Verification Scope**: Every compiled mathematical definition, lemma, proposition, theorem, and corollary in `main_v6.tex` (Sections 2–5) is formalized inside `namespace Papers.arxiv_2409_13339`, backed by a complete proof of Sourour's 1986 matrix factorization theorem in `PaperLib.LinearAlgebra.Matrix.SourourFactorization`. All declarations across both the paper modules and the supporting library module compile with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or formalization notes (`## Formalization Notes`).

## Source & Attribution

- **Title**: *On commutators of unipotent matrices of index 2*
- **Author(s)**: Kennett L. Dela Rosa, Juan Paolo C. Santos
- **Copyright**: Copyright © 2025 Kennett L. Dela Rosa, Juan Paolo C. Santos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.13339 (`arXiv:2409.13339v1`); DOI: https://doi.org/10.1016/j.laa.2025.02.003; Linear Algebra and its Applications (Rank #116)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- Supporting prerequisite (`PaperLib`):
  - `PaperLib/LinearAlgebra/Matrix/SourourFactorization.lean` (`Matrix.sourour_factorization`, `Matrix.isSimilar_diagonal_of_isSimilar_upperTriangular_injective`, `Matrix.sub_one_pow_card_eq_zero_of_isSimilar_upperTriangular_diag_one`, rational non-vacuity and sharpness witnesses).
- Paper entrypoint (`Papers`):
  - `Papers/arxiv_2409_13339.lean` — exports all eight paper modules.
  - `Papers/arxiv_2409_13339/Defs.lean` — `IsUnipotentOfIndex`, `IsUnipotentCommutator`, `IsProdOfCommutators`, `IsProdAtMostCommutators`, `IsProdAtMostUnipotents`, `blockDirectSum`, `blockDiagConst`, conjugation/inverse invariance, determinant `1`.
  - `Papers/arxiv_2409_13339/UnipotentPrelims.lean` — Section 2 Jordan canonical form and invariants of unipotent matrices, conjugation/inverse equivalences, scalar commutators, and block direct sums (`prop:evalue`–`prop:I_2+prod`).
  - `Papers/arxiv_2409_13339/SL2Commutators.lean` — Section 3.0 `2 × 2` unipotent characterization, trace criterion, `J_2(1)`, `J_2(-1)`, `-I_2`, and `diag(a, a⁻¹)` (`rmk:uniform`–`lem:hou`).
  - `Papers/arxiv_2409_13339/SL2SmallFields.lean` — Section 3.1 `|SL_n(F)|`, commutator subgroups and sharp bounds over `|F| ≤ 3` via Sylow arguments (`prop:|SL_n|`, `lem:normalF2`, `quatmat`, `lem:normalF3`, `thm:Z2Z3`).
  - `Papers/arxiv_2409_13339/SL2LargeFields.lean` — Section 3.2 `SL_2(F)` commutator bounds over `|F| ≥ 4` (`prop:perfsq`, `-1perfectsquare`, `thm:SL2`, `thm:-I_2`, `cor:SL2`).
  - `Papers/arxiv_2409_13339/SLnJordanBlocks.lean` — Section 4.1 `I_n ⊕ J_2(1)`, strictly block upper triangular nilpotency, and `J_n(1)` for `n > 2` (`lem:I+J2(1)`, `lem:zero`, `lem:Jn(1)`).
  - `Papers/arxiv_2409_13339/SLnScalarAndMain.lean` — Section 4 (`mainnonscalar`) and Section 4.2 (`F5`, `prop:finperf`, `mainscalar`, `mainthm`, `cor:wangwu`).
  - `Papers/arxiv_2409_13339/Reduction.lean` — Section 5 square pairings, reduced commutator factor bounds, characteristic-2 theorem, and large-field / algebraically closed bounds (`prop:pairsfin`, `mainlem2`, `lem:scalars`, `mainthm:char2`, `mainthm6`).

## Source-to-Lean Correspondence

All paper declarations below live in `namespace Papers.arxiv_2409_13339`.

| Compiled Source Item | Label (`main_v6.tex`) | Lean Declaration(s) |
|:--- |:--- |:--- |
| Proposition 2.1 | `prop:evalue` | `isUnipotentOfIndex_jordanNormalForm_and_invariants` |
| Proposition 2.2 | `prop:papinv` | `isUnipotentOfIndex_tfae` |
| Proposition 2.3 | `rmk:houtowang` | `isProdAtMostUnipotents_two_of_isUnipotentCommutator`, `isProdAtMostUnipotents_mul_two_of_isProdAtMostCommutators` |
| Proposition 2.4 | `id` | `eq_one_of_mem_range_scalar_of_isUnipotentCommutator`, `one_isUnipotentCommutator_of_le`, `mem_range_scalar_isUnipotentCommutator_iff` |
| Proposition 2.5 | `prop:rmk2.1` | `isProdOfCommutators_tfae`, `isProdAtMostCommutators_tfae` |
| Proposition 2.6 | `prop:I_2+prod` | `isProdOfCommutators_blockDirectSum`, `isProdAtMostCommutators_blockDirectSum`, `isProdAtMostCommutators_blockDirectSum_one_right`, `isProdAtMostCommutators_blockDirectSum_one_left` |
| Proposition 3.1 | `rmk:uniform` | `isUnipotentOfIndex_two_sl2_iff` |
| Theorem 3.2 | `prop:trace` | `isUnipotentCommutator_two_sl2_iff_trace_eq` |
| Corollary 3.3 | `thm:J2(1)` | `not_isUnipotentCommutator_two_of_trace_eq_two`, `not_isUnipotentCommutator_two_upperJordanBlock_two_one` |
| Corollary 3.4 | `thm:J2(-1)` | `isUnipotentCommutator_two_upperJordanBlock_two_neg_one_iff` |
| Corollary 3.5 | `cor:-I_2` | `isProdOfCommutators_neg_one_fin_two_iff`, `isProdAtMostCommutators_neg_one_fin_two_iff` |
| Corollary 3.6 | `lem:hou` | `isUnipotentCommutator_two_diagonal_fin_two_iff` |
| Equation (1) | `prop:\|SL_n\|` | `card_sl_field`, `card_sl_two_of_card_eq_two`, `card_sl_two_of_card_eq_three` |
| Lemma 3.7 | `lem:normalF2` | `matF2`, `commutator_sl2_le_zpowers_matF2` |
| Equation (2), Lemma 3.8 | `quatmat`, `lem:normalF3` | `quatI`, `quatJ`, `quatK`, `quatSubgroup`, `commutator_sl2_le_quatSubgroup` |
| Theorem 3.9 | `thm:Z2Z3` | `commutator_sl2_of_card_le_three`, `upperJordanBlock_two_one_notMem_commutator_sl2`, `upperJordanBlock_two_one_transpose_notMem_commutator_sl2` |
| Lemma 3.10 | `prop:perfsq` | `exists_sq_ne_sq_inv` |
| Proposition 3.11 | `-1perfectsquare` | `isProdAtMostCommutators_two_neg_one_of_isSquare` |
| Proposition 3.12 | `thm:SL2` | `isProdAtMostCommutators_two_of_not_scalar` |
| Proposition 3.13 | `thm:-I_2` | `isProdAtMostCommutators_three_neg_one` |
| Theorem 3.14 | `cor:SL2` | `sl2_isProdAtMostCommutators_classification`, `isProdAtMostCommutators_three_of_sl2`, `isProdAtMostCommutators_two_of_sl2_of_char_two`, `forall_sl2_isProdAtMostCommutators_two_iff` |
| Proposition 4.1 | `lem:I+J2(1)` | `isUnipotentCommutator_two_blockDirectSum_one_upperJordanBlock_two_one` |
| Lemma 4.2 | `lem:zero` | `evenBlockTri_pow_eq_zero`, `evenBlockTri_pow_sub_one`, `oddBlockTri_pow_succ`, `oddBlockTri_pow_self` |
| Proposition 4.3 | `lem:Jn(1)` | `isProdAtMostCommutators_two_upperJordanBlock_one` |
| Proposition 4.4 | `mainnonscalar` | `isProdAtMostCommutators_four_of_not_scalar` |
| Lemma 4.5 | `F5` | `isProdAtMostCommutators_four_of_scalar_of_card_eq_five` |
| Lemma 4.6 | `prop:finperf` | `nonzeroSquares`, `natCard_nonzeroSquares` |
| Proposition 4.7 | `mainscalar` | `sl_scalar_isProdAtMostCommutators` |
| Theorem 4.8 | `mainthm` | `isProdAtMostCommutators_four_of_sl` |
| Corollary 4.9 | `cor:wangwu` | `isProdAtMostUnipotents_six_of_sl2`, `isProdAtMostUnipotents_eight_of_sl` |
| Lemma 5.1 | `prop:pairsfin` | `squarePairExcSet`, `nonzeroSquares_sdiff_squarePairExcSet_decomposition`, `exists_distinct_squarePairs_of_finite` |
| Proposition 5.2 | `mainlem2` | `isProdAtMostCommutators_two_of_not_scalar_of_card_cond`, `isProdAtMostCommutators_two_of_not_scalar_of_four_mul_card` |
| Proposition 5.3 | `lem:scalars` | `sl_scalar_even_isProdAtMostCommutators_of_lt_card`, `isProdAtMostCommutators_three_of_scalar_of_even_of_lt_card`, `isProdAtMostCommutators_two_of_scalar_of_even_of_isAlgClosed` |
| Theorem 5.4 | `mainthm:char2` | `isProdAtMostCommutators_two_of_sl_of_char_two` |
| Theorem 5.5 | `mainthm6` | `isProdAtMostCommutators_three_of_sl_of_four_mul_card`, `isProdAtMostCommutators_two_of_sl_of_isAlgClosed` |
