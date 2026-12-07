# Mutations of $\mathfrak{perm}$ algebras (`arXiv:2410.10823v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Mutations of $\mathfrak{perm}$ algebras* by Ivan Kaygorodov and
Farukh Mashurov (`arXiv:2410.10823v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Typeset coefficient matrix in the proof of Theorem 10** (`main.tex`, `arXiv:2410.10823v1`, Section 3, proof of Theorem 10, lines 684–699):
   - **Note**: In the proof of Theorem 10 (`main.tex`, lines 671–702), the text introduces the set of $12$ permuted identities $\{\mathcal{WA}(\sigma), f(\sigma)\}_{\sigma \in S_3}$ ordered with the six $\mathcal{WA}$ permutations first and the six $f$ permutations second (lines 671–674), and states that the rows of the $12 \times 12$ coefficient matrix (lines 684–699) represent each polynomial in that order relative to the degree-$3$ monomial basis (15) (lines 677–680). In the typeset matrix on lines 684–699 (`typesetDeg3Matrix` in `Papers/arxiv_2410_10823/DegreeThree.lean`), the two $6$-row blocks are swapped and the $\mathcal{WA}$ block is reordered: rows $1$–$6$ list the coefficients of $\{f(\sigma)\}_{\sigma \in S_3}$ (`typesetDeg3Matrix_row0_ne`, `evalMultilinearDeg3_typesetDeg3Matrix_row0_ne_wa`), and rows $7$–$12$ list the coefficients of $\mathcal{WA}(b,c,a)$, $\mathcal{WA}(c,b,a)$, $\mathcal{WA}(a,c,b)$, $\mathcal{WA}(c,a,b)$, $\mathcal{WA}(a,b,c)$, and $\mathcal{WA}(b,a,c)$ (whose row space and rank $5$ coincide with those of $\{\mathcal{WA}(\sigma), f(\sigma)\}_{\sigma \in S_3}$, proved in `span_typesetDeg3Matrix_eq`).
   - **Resolution**: Using the exact coefficient matrix of $\{\mathcal{WA}(\sigma), f(\sigma)\}_{\sigma \in S_3}$ in the monomial basis (15) (`deg3ConsequenceVec` in `Papers/arxiv_2410_10823/DegreeThree.lean`), the rank over any field $K$ is $5$ (`finrank_deg3ConsequenceSpan`), so the multilinear dimension is $12 - 5 = 7$ and Theorem 10 (`multilinearDeg3_identity_mem_consequenceSpan`, `multilinearDeg3_freePoly_mem_ideal`) holds as stated.

## Source & Attribution

- **Title**: *Mutations of $\mathfrak{perm}$ algebras*
- **Author(s)**: Ivan Kaygorodov, Farukh Mashurov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2410.10823 (`arXiv:2410.10823v1`); arXiv math.RA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, and corollary in Sections 1–5 of
  `arXiv:2410.10823v1` (`main.tex`, lines 1–1008) is formalized
  under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Theorem 10 (`multilinearDeg3_identity_mem_consequenceSpan`, `multilinearDeg3_freePoly_mem_ideal`),
  the sufficiency direction of Theorem 11 (`lieAdmissibleRing_mutation_of_boers`), and Corollary 12
  (`IsBicommutativeRing.lieAdmissible_mutation`) hold over arbitrary fields or commutative rings
  (generalizing the characteristic-zero standing assumption in `main.tex`), and Theorem 14 holds over
  every nontrivial commutative ring.
- The open conjecture posed in Section 5 ("Open question") is formalized as an
  explicit `Prop` definition `PermMutationIdentitiesConjecture` alongside the unconditional
  multilinear dimension lower bound `finrank_multilinearPermMutation_le_quotient` and dimension
  formula `multilinearPermMutation_dim_formula`.
- Discrepancies in the typeset $12 \times 12$ coefficient matrix in the proof of Theorem 10 are
  recorded in `## Formalization Notes` and verified in `DegreeThree.lean`.

## Module Map

| Source Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Sec. 1–2.1, Eq. (1)–(3), Prop. 1 | `Papers.arxiv_2410_10823.Defs` | `MutationAlg`, `IsPermRing`, `PermThreeDim`, `mutation_associator_alt_sum_eq_zero`, `mutation_left_nested_deg3`, `mutation_right_nested_deg3`, `mutation_deg4_pair` |
| Sec. 2.1, Lemmas 2–3 | `Papers.arxiv_2410_10823.FreePerm` | `PermWord`, `FreePermAlgebra`, `freeSpecialPermMutation`, `mem_freeSpecialPermMutation_sub_pow_mul_list`, `mem_freeSpecialPermMutation_pq_pow_mul_commutator` |
| Sec. 2.2, Lemma 4 | `Papers.arxiv_2410_10823.Basis` | `commCore`, `PermBasisIdx`, `permBasisElem`, `mutationBasisElem`, `freeSpecialPermMutation_eq_span_basis` |
| Sec. 2.2, Theorem 5 | `Papers.arxiv_2410_10823.Dimension` | `linearIndependent_mutationBasisElem`, `mutationBasis`, `multilinearPermMutation`, `multilinearPermMutation_eq_span`, `finrank_multilinearPermMutation` |
| Sec. 3, Lemmas 6–7, Cor. 8, Prop. 9 & Sec. 5 degree-4 identities | `Papers.arxiv_2410_10823.Identities` | `stdId3Left_mutation_eq_zero`, `stdId3Right_mutation_eq_zero`, `weaklyAssociativePoly_mutation_eq_zero`, `instIsFlexibleMutationAlg`, `instIsJordanMutationAlg`, `instIsPowerAssociativeMutationAlg`, `polyHBar_mutation_eq_zero`, `polyIBar_mutation_eq_zero`, `IndepExampleAlg`, `stdId3Left_indepExampleAlg_eq_zero`, `weaklyAssociativePoly_indepExampleAlg_ne_zero`, `stdId3Left_matrix_ne_zero`, `stdId3Right_eq_sub_weaklyAssociative`, `deg4PermPoly1_mutation_eq_zero`, `deg4PermPoly2_mutation_eq_zero` |
| Sec. 3, Commutator Lie structure, Theorem 11, Eq. (16) & Corollary 12 | `Papers.arxiv_2410_10823.LieAdmissible` | `mutBracket`, `mutBracket_mul_mutBracket_eq_zero`, `isLieAlg_commutatorRing_mutation`, `isMetabelianAlg_commutatorRing_mutation`, `boersLieAdmPoly`, `boersLieAdm_iff`, `IsBicommutativeRing`, `IsBicommutativeRing.lieAdmissible_mutation`, `BicomTwoDim` |
| Sec. 4, Lemma 13, Eq. (17), Theorem 14 | `Papers.arxiv_2410_10823.Exceptional` | `algIdealSpan`, `AlgQuot`, `IsSpecialPermMutation`, `isSpecialPermMutation_of_inj`, `IsExceptionalPermMutation`, `isSpecialPermMutation_quotient_iff`, `exWitness_eq_tilde_comb`, `exWitness_not_mem_exIdeal`, `isExceptionalPermMutation_exQuotient` |
| Sec. 3, Theorem 10 | `Papers.arxiv_2410_10823.DegreeThree` | `deg3ConsequenceVec`, `finrank_deg3ConsequenceSpan`, `multilinearDeg3_identity_mem_consequenceSpan`, `permDeg3Ideal`, `multilinearDeg3_freePoly_mem_ideal`, `typesetDeg3Matrix`, `typesetDeg3Matrix_row0_ne`, `span_typesetDeg3Matrix_eq` |
| Sec. 5, Open Question & Multilinear Lower Bound | `Papers.arxiv_2410_10823.OpenQuestion` | `permMutationIdentitiesIdeal`, `permMutationIdentitiesIdeal_map_mem`, `PermMutationIdentitiesConjecture`, `multilinearQuotientPermIdentities`, `finrank_multilinearPermMutation_le_quotient`, `multilinearPermMutation_dim_formula` |
| Root export | `Papers.arxiv_2410_10823` | Re-exports all nine submodules |
