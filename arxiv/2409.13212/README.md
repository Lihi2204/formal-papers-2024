# The multiplicity-one theorem for the superspeciality of curves of genus two

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by Shushi Harashita and Yuya Yamamoto (`arXiv:2409.13212v2`).

## Formalization Notes

- **0-based `Fin 2` indexing**: In the paper, the entries of the genus-2 Cartier–Manin matrix $M = (c_{ip-j})_{1 \le i,j \le 2}$ and the truncated Lauricella parameters $a' = \frac{5}{2} - j$, $c' = 3 - j$, $d' = \frac{p-1}{2}\cdot 5 - ip + j$ are indexed by $i, j \in \{1, 2\}$. In Lean, these indices are represented by `i j : Fin 2` (taking values `0` and `1`), with `i.val + 1` and `j.val + 1` in the corresponding formulas (e.g., `truncParamA 0 = 3/2`, `truncParamA 1 = 1/2`, `truncParamC 0 = 2`, `truncParamC 1 = 1`, and `cartierManinCoeff R p 2 ((i.val + 1) * p - (j.val + 1))`).
- **Uncompiled draft material**: In `Proof_ver.tex`, two draft blocks are commented out inside `\if0 ... \fi` and are excluded from the compiled paper: a higher-derivative lemma under a subsection marked `(Omit??)` (draft Lemma 2.4) and an unnumbered uniqueness theorem marked `[To be checked]` at the end of Section 4. Neither is used in the compiled proofs; the formalization instead proves the uniqueness step needed for Lemma 5.6 directly via `lauricella_taylor_uniqueness`.
- **Unproved expectation (Expectation 5.5)**: The paper's unproven Expectation 5.5 in Section 5.2 is formalized as a named proposition `determinantLikeExpectation` (`Prop`) rather than an axiom or `sorry`, and is verified on the concrete characteristic-$5$ superspecial curve $y^2 = x(x - 1)(x - 2)(x - 3)(x - 4)$ in `determinantLikeExpectation_witness_char5`.
- **Self-contained background proofs**: Background results cited in the paper—Ohashi–Harashita's truncated Lauricella formula for Cartier–Manin entries (Fact 2.7), Igusa's separability of the Legendre Hasse polynomial, affine coordinate-change invariance of the vanishing Cartier–Manin matrix, and the Jacobian criterion for multiplicity-one Artinian quotients (Lemma 5.2)—are proved from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The multiplicity-one theorem for the superspeciality of curves of genus two*
- **Author(s)**: Shushi Harashita, Yuya Yamamoto
- **Copyright**: Copyright © 2025 Shushi Harashita, Yuya Yamamoto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.13212 (`arXiv:2409.13212v2`, revised 2025-10-11, updated 2025-10-14); arXiv math.AG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves all compiled theorems, propositions, lemmas, facts, and remarks of
`Proof_ver.tex` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s. In addition to
the paper's own arguments, the cited background results used in the proofs (Ohashi–Harashita's
truncated Lauricella formula for Cartier–Manin entries, Igusa's separability of the Legendre Hasse
polynomial, affine coordinate-change invariance of the vanishing Cartier–Manin matrix, and the
Jacobian criterion for multiplicity-one Artinian quotients) are proved from first principles under
standard Lean axioms.

The paper's unproven Expectation 5.5 (Section 5.2) is formalized as a
named proposition `determinantLikeExpectation` rather than an axiom, and verified on the concrete
characteristic-$5$ superspecial curve $y^2 = x(x - 1)(x - 2)(x - 3)(x - 4)$.

## Module & Section Map

All declarations live in `namespace Papers.arxiv_2409_13212` and are re-exported by
`Papers/arxiv_2409_13212.lean`.

| Paper section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| §2.1 Def. 2.1, §1/§2.1 Operators (1-4)–(1-5), §2.2 Defs. 2.4 & 2.6, §5.3 Jacobian | `Papers/arxiv_2409_13212/Defs.lean` | `lauricellaCoeff`, `lauricellaSeries`, `lauricellaOpPS`, `lauricellaAuxOpPS`, `lauricellaOp`, `lauricellaAuxOp`, `lauricellaOpCharP`, `lauricellaAuxOpHalf`, `rosenhainPoly`, `cartierManinCoeff`, `cartierManinMatrix`, `cartierManinIdeal`, `truncSupport`, `truncCoeffQ`, `truncLauricella`, `jacobianMatrix`, `cartierManinJacobian` |
| §2.1 Thm. 2.2, Rem. 2.3, §2.2 Lem. 2.9 | `Papers/arxiv_2409_13212/LauricellaSeries.lean` | `coeff_lauricellaOpPS`, `coeff_lauricellaAuxOpPS`, `lauricellaSeries_annihilated_by_op`, `lauricellaSeries_annihilated_by_auxOp`, `lauricellaSeries_complex_op`, `lauricellaSeries_complex_auxOp`, `lauricellaOpPS_eq_zero_recurrence`, `lauricellaOpPS_eq_zero_unique`, `truncCoeffQ_add_single`, `truncCoeffQ_j0_eq`, `truncCoeffQ_j1_add_single` |
| §2.2 Fact 2.7 (Ohashi–Harashita), Lem. 2.8, degree & support properties | `Papers/arxiv_2409_13212/CartierManin.lean` | `coeff_cartierManinCoeff_of_mem`, `not_dvd_den_truncPrefactorQ`, `not_dvd_den_truncCoeffQ`, `truncPrefactorQ_eq_doubleFactorial`, `ratToZMod_truncPrefactorQ`, `cartierManinCoeff_eq_truncPrefactor_mul`, `cartierManinCoeff_eq_smul_truncLauricella`, `degreeOf_cartierManinCoeff_le`, `cartierManinCoeff_linearIndependent_same_j` |
| §1 Hasse polynomial & Igusa separability, §2.3 Prop. 2.10 | `Papers/arxiv_2409_13212/Nonsingularity.lean` | `hassePoly`, `hassePoly_ode`, `hassePoly_separable`, `coeff_legendreCubic_pow_p_sub_two_eq`, `coeff_legendreCubic_pow_p_ne_zero`, `cartierManin_vanish_comp_linear`, `superspecial_implies_nonsingular`, `superspecial_implies_nonsingular_of_mem_zeroLocus` |
| §1/§3/§4 Theorem A | `Papers/arxiv_2409_13212/PositiveCharPDE.lean` | `truncLauricella_annihilated_by_op`, `truncLauricella_annihilated_by_auxOp`, `cartierManinCoeff_annihilated_by_op`, `cartierManinCoeff_annihilated_by_auxOp`, `cartierManinCoeff_annihilated_by_op_field`, `cartierManinCoeff_annihilated_by_auxOp_field` |
| §5.2 Thm. 5.3, Rem. 5.4, Expect. 5.5 | `Papers/arxiv_2409_13212/Contiguity.lean` | `contiguityRelation_one`, `contiguityRelation_two`, `contiguityRelation_one_field`, `contiguityRelation_two_field`, `contiguityRelation_one_eval`, `contiguityRelation_two_eval`, `originalContiguityRelation_one`, `originalContiguityRelation_two`, `determinantLikeExpectation` |
| §5.1 Def. 5.1, Lem. 5.2 (Jacobian criterion) & scheme descent | `Papers/arxiv_2409_13212/JacobianCriterion.lean` | `IsMultiplicityOne`, `finrank_localization_eq_one_iff_jacobian_rank`, `jacobian_criterion_multiplicityOne`, `isArtinianRing_of_jacobianRank_eq`, `isMultiplicityOne_of_jacobianRank_eq`, `isReduced_of_jacobianRank_eq`, `isReduced_quotient_of_map`, `isArtinianRing_quotient_of_map`, `isReduced_spec_of_isReduced`, `isArtinianScheme_spec_of_isArtinianRing` |
| §5.3 Lem. 5.6, Thm. 5.7 (rank $J = 3$), §1/§3 Theorem B, & char. $5$ witness | `Papers/arxiv_2409_13212/MultiplicityOne.lean` | `lauricella_taylor_uniqueness`, `linearIndependent_gradVec_same_j`, `cartierManinJacobian_rank_eq_three`, `isArtinianRing_cartierManinQuotient_algClosed`, `isMultiplicityOne_cartierManinIdeal`, `isReduced_cartierManinQuotient_algClosed`, `isReduced_cartierManinQuotient`, `isArtinianRing_cartierManinQuotient`, `isReduced_cartierManinScheme`, `isArtinianScheme_cartierManinScheme`, `superspecial_witness_char5`, `cartierManinJacobian_rank_witness_char5`, `determinantLikeExpectation_witness_char5` |
