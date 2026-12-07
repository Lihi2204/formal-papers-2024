# A Note on Equivalent Conditions for Majorization (`arXiv:2405.07787v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Roberto Bruno and Ugo Vaccaro**, *"A Note on Equivalent Conditions for Majorization"*, `arXiv:2405.07787v1`.

## Source & Attribution

- **Title**: *A Note on Equivalent Conditions for Majorization*
- **Author(s)**: Roberto Bruno, Ugo Vaccaro
- **Copyright**: Copyright © 2024 Roberto Bruno, Ugo Vaccaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07787 (`arXiv:2405.07787v1`); DOI: https://doi.org/10.3934/math.2024419; AIMS Mathematics 2024, 9(4), 8641-8660
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all sections, definitions, lemmas, theorems, corollaries, and worked examples of `arXiv:2405.07787v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture assumptions:

1. **Preliminaries (Section 2)**:
   - Componentwise nonnegativity (`IsNonnegVec`) and nonincreasing order (`IsOrderedNonnegVec`) on $\mathbb{R}_+^n$, prefix-sum majorization (`PrefixMajorizedBy`), and its equivalence with general rearrangement majorization (`TauCeti.MajorizedBy`) on nonincreasingly ordered vectors (`prefixMajorizedBy_iff_majorizedBy_of_antitone`).
   - Doubly stochastic matrices (`doublyStochastic`), swap permutation matrices (`swapPermMatrix`), elementary $T$-transforms $\mathbf{T} = \lambda \mathbf{I} + (1 - \lambda)\mathbf{Q}$ (`tTransformMatrix`, `IsTTransformMatrix`), their action on row vectors (`vecMul_tTransformMatrix_apply_left`, `vecMul_tTransformMatrix_apply_right`, `vecMul_tTransformMatrix_apply_of_ne`), and Theorem 2.1 (`theorem_equivalence_T`, `theorem_equivalence_T_majorizedBy`) establishing the equivalence of $\mathbf{x} \prec \mathbf{y}$, $\mathbf{x} = \mathbf{y}\mathbf{P}$ for a doubly stochastic matrix $\mathbf{P}$, and derivation of $\mathbf{x}$ from $\mathbf{y}$ by at most $n - 1$ $T$-transforms (`DerivedByTTransforms`).

2. **Majorization by Lower Triangular Row-Stochastic Matrices (Section 3)**:
   - Elementary lower triangular $A$-transforms $\mathbf{A} = \mathbf{I} + \mathbf{X}$ (`aAuxMatrix`, `aTransformMatrix`, `IsATransformMatrix`), their row-vector action (`vecMul_aTransformMatrix`), and their lower triangular row-stochastic structure (`IsLowerTriangularRowStochastic`).
   - Theorem 3.1 (`theorem_l_transforms`, `theorem_l_transforms_majorizedBy`) characterizing $\mathbf{x} \prec \mathbf{y}$ by finite sequences of $A$-transforms deriving $\mathbf{y}$ from $\mathbf{x}$ (`DerivedByATransforms`), and Corollary 3.2 (`corollary_n_minus_1`, `corollary_n_minus_1_majorizedBy`) bounding the number of $A$-transforms by $n - 1$ (`DerivedByATransformsBound`).
   - Lemma 3.3 (`lemma_matrix_mul`) proving closure of lower triangular row-stochastic matrices under matrix multiplication, together with closure of column-stochastic matrices (`colStochastic_mul_mem`).
   - Theorem 3.4 (`theorem_lower_triangular`, `theorem_lower_triangular_majorizedBy`) characterizing $\mathbf{x} \prec \mathbf{y}$ by the existence of a lower triangular row-stochastic matrix $\mathbf{L}$ with $\mathbf{y} = \mathbf{x}\mathbf{L}$, Corollary 3.5 (`corollary_lower_triangular_sparse`, `corollary_lower_triangular_sparse_majorizedBy`) proving that $\mathbf{L}$ can be chosen with at most $2n - 1$ nonzero entries, and Theorem 3.6 (`theorem_equivalence_A`, `theorem_equivalence_A_majorizedBy`) combining all three equivalent conditions.
   - Example 3.7 (`exampleX`, `exampleY`, `exampleA1`, `exampleA2`, `exampleL`, `exampleLInv`, `exampleX_vecMul_exampleL`, `exampleL_mul_exampleLInv`, `exampleLInv_not_mem_doublyStochastic`) verifying the four-dimensional construction and showing that $\mathbf{L}^{-1}$ is not doubly stochastic.

3. **Majorization by Upper Triangular Row-Stochastic Matrices (Section 4)**:
   - Elementary upper triangular $B$-transforms $\mathbf{B} = \mathbf{I} + \mathbf{Y}$ (`bAuxMatrix`, `bTransformMatrix`, `IsBTransformMatrix`), their row-vector action (`vecMul_bTransformMatrix`), and their upper triangular row-stochastic structure (`IsUpperTriangularRowStochastic`).
   - The explicit greedy $B$-transform algorithm (`greedyBTransforms`, `greedyUpperMatrix`) together with the strict step and prefix-product invariants (`IsStrictBStepOn`, `IsStrictBProductOn`) tracking diagonal positivity and column-sum updates under right multiplication.
   - Theorem 4.1 (`theorem_u_transforms`, `theorem_u_transforms_majorizedBy`), Corollary 4.2 (`corollary_u_transforms`, `corollary_u_transforms_majorizedBy`), Lemma 4.3 (`lemma_matrix_mul_2`), Theorem 4.4 (`theorem_upper_triangular`, `theorem_upper_triangular_majorizedBy`), Corollary 4.5 (`corollary_upper_triangular_sparse`, `corollary_upper_triangular_sparse_majorizedBy`), and Theorem 4.6 (`theorem_equivalence_B`, `theorem_equivalence_B_majorizedBy`).
   - Example 4.7 (`exampleB1`, `exampleB2`, `exampleU`, `vecMul_exampleU`, `exampleU_ne_exampleLInv`) verifying the four-dimensional upper triangular construction and proving $\mathbf{U} \ne \mathbf{L}^{-1}$.

4. **Applications to Information Theory and Shannon Entropy Inequalities (Section 5)**:
   - The ordered positive probability simplex $\mathcal{P}_n$ (`orderedPosProbSimplex`), the positive probability simplex (`posProbSimplex`), the uniform distribution $\mathbf{u} = (1/n, \dots, 1/n)$ (`uniformProbVec`), base-$2$ Shannon entropy $H(\mathbf{x})$ (`shannonEntropyLog2`, bridged to `Real.negMulLog`), base-$2$ relative entropy $D(\mathbf{x} \Vert \mathbf{y})$ (`relativeEntropyLog2`, bridged to `InformationTheory.discreteKLDiv`), Dobrushin's coefficient of ergodicity $\alpha(\mathbf{P})$ (`dobrushinErgodicity`, bridged to `Matrix.dobrushinCoeff`), and column-allowable matrices (`IsColumnAllowable`).
   - Schur-concavity (`IsSchurConcaveOn`, bridged to canonical `TauCeti.IsSchurConcaveOn` via `isSchurConcaveOn_orderedPosProbSimplex_iff`), Ho–Verdú's relative-entropy inequality $H(\mathbf{x}) \ge H(\mathbf{y}) + D(\mathbf{y} \Vert \mathbf{x})$ (`shannonEntropyLog2_ge_add_relativeEntropyLog2`), Schur-concavity of Shannon entropy $H(\mathbf{x}) \ge H(\mathbf{y})$ (`shannonEntropyLog2_ge_of_prefixMajorizedBy`, `isSchurConcaveOn_shannonEntropyLog2`, `tauCeti_isSchurConcaveOn_shannonEntropyLog2`), and the doubly stochastic Dobrushin ergodicity bound $H(\mathbf{x}) \ge \alpha(\mathbf{P})\log_2 n + (1 - \alpha(\mathbf{P}))H(\mathbf{y}) \ge H(\mathbf{y})$ (`shannonEntropyLog2_ge_dobrushin_doublyStochastic`).
   - Lemma 5.2 (`lemma_relative_entropy`, `lemma_relative_entropy_posProbSimplex`) proving the relative-entropy contraction inequality $D(\mathbf{x}\mathbf{C} \Vert \mathbf{y}\mathbf{C}) \le (1 - \alpha(\mathbf{C}))D(\mathbf{x} \Vert \mathbf{y})$ for row-stochastic, column-allowable matrices $\mathbf{C}$.
   - Lemma 5.3 (`lemma_gt_log_n_first_step`, `lemma_gt_log_n_inductive_step`, `lemma_gt_log_n`, `lemma_gt_log_n_majorizedBy`) proving the strict cross-entropy lower bound $\sum_{i=1}^n x_i \log_2(1 / (\mathbf{u}\mathbf{U})_i) > \log_2 n$ for distinct $\mathbf{x}, \mathbf{y} \in \mathcal{P}_n$ with $\mathbf{x} \prec \mathbf{y}$ and $\mathbf{U} = \mathrm{greedyUpperMatrix}\ \mathbf{x}\ \mathbf{y}$.
   - Theorem 5.1 (`theorem_application`, `theorem_application_majorizedBy`, `theorem_application_full_chain`, `theorem_application_full_chain_majorizedBy`) establishing the improved Shannon entropy lower bound
     $$H(\mathbf{x}) \ge (1 - \alpha(\mathbf{U})) H(\mathbf{y}) + \sum_{i=1}^n x_i \log_2 \frac{1}{(\mathbf{u}\mathbf{U})_i} - (1 - \alpha(\mathbf{U})) \log_2 n > \alpha(\mathbf{U}) \log_2 n + (1 - \alpha(\mathbf{U})) H(\mathbf{y}) \ge H(\mathbf{y}),$$
     together with concrete verification on the paper's four-dimensional example (`example_theorem_application_witness`) and a three-dimensional witness with strictly positive Dobrushin ergodicity $\alpha(\mathbf{U}_3) = 1/5 > 0$ (`example3_theorem_application_witness`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Preliminaries | `Papers/arxiv_2405_07787/Preliminaries.lean` | `IsNonnegVec`, `IsOrderedNonnegVec`, `PrefixMajorizedBy`, `swapPermMatrix`, `tTransformMatrix`, `IsTTransformMatrix`, `DerivedByTTransforms`, `theorem_equivalence_T`, `theorem_equivalence_T_majorizedBy` |
| Section 3: Lower triangular stochastic matrices | `Papers/arxiv_2405_07787/LowerTriangular.lean` | `aAuxMatrix`, `aTransformMatrix`, `IsATransformMatrix`, `IsLowerTriangularRowStochastic`, `DerivedByATransforms`, `DerivedByATransformsBound`, `theorem_l_transforms`, `corollary_n_minus_1`, `lemma_matrix_mul`, `theorem_lower_triangular`, `corollary_lower_triangular_sparse`, `theorem_equivalence_A`, `exampleL`, `exampleLInv` |
| Section 4: Upper triangular stochastic matrices | `Papers/arxiv_2405_07787/UpperTriangular.lean` | `bAuxMatrix`, `bTransformMatrix`, `IsBTransformMatrix`, `IsUpperTriangularRowStochastic`, `DerivedByBTransforms`, `DerivedByBTransformsBound`, `greedyBTransforms`, `greedyUpperMatrix`, `IsStrictBStepOn`, `IsStrictBProductOn`, `theorem_u_transforms`, `corollary_u_transforms`, `lemma_matrix_mul_2`, `theorem_upper_triangular`, `corollary_upper_triangular_sparse`, `theorem_equivalence_B`, `exampleU` |
| Section 5: Entropy & contraction inequalities | `Papers/arxiv_2405_07787/InformationInequalities.lean` | `orderedPosProbSimplex`, `posProbSimplex`, `uniformProbVec`, `shannonEntropyLog2`, `relativeEntropyLog2`, `dobrushinErgodicity`, `IsColumnAllowable`, `lemma_relative_entropy`, `lemma_relative_entropy_posProbSimplex` |
| Section 5: Schur-concavity & Theorem 5.1 | `Papers/arxiv_2405_07787/Applications.lean` | `IsSchurConcaveOn`, `isSchurConcaveOn_orderedPosProbSimplex_iff`, `shannonEntropyLog2_ge_add_relativeEntropyLog2`, `shannonEntropyLog2_ge_of_prefixMajorizedBy`, `isSchurConcaveOn_shannonEntropyLog2`, `tauCeti_isSchurConcaveOn_shannonEntropyLog2`, `shannonEntropyLog2_ge_dobrushin_doublyStochastic`, `lemma_gt_log_n_first_step`, `lemma_gt_log_n_inductive_step`, `lemma_gt_log_n`, `theorem_application`, `theorem_application_full_chain`, `example_theorem_application_witness`, `example3_theorem_application_witness` |
| Umbrella module | `Papers/arxiv_2405_07787.lean` | Re-exports all five modules |
