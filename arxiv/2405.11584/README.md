# On the Treewidth of Generalized $q$-Kneser Graphs (`arXiv:2405.11584v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the treewidth of generalized q-Kneser graphs*
- **Author(s)**: Klaus Metsch
- **Copyright**: Copyright © 2024 Klaus Metsch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11584 (`arXiv:2405.11584v1`, submitted 2024-05-19); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries in the
compiled LaTeX source `main.tex` (lines 1–529, stopping at
`\end{document}`), built on `Mathlib`, `TauCeti`, and `PaperLib`:

- **Section 1 & Section 2 (`Basic.lean`, `TreewidthSeparators.lean`, `UpperBound.lean`)**:
  - Generalized $q$-Kneser graphs `qKneserGraph F V k t` on `Grassmann.Slice F V k` with
    orthocomplement duality isomorphism `qKneserGraphIsoDual`
    ($K_q(n, k, t) \cong K_q(n, n - k, n - 2k + t)$) and correction functions `betaQ` and `epsQ`.
  - Harvey–Wood degree/independence upper bound (`treewidth_le_max_maxDegree_card_sub_indepNum_sub_one`,
    Result 2.1), Frankl–Wilson $q$-Erdős–Ko–Rado independence number via
    `PaperLib.Combinatorics.SetFamily.FranklWilson` (`natCard_le_qBinom_of_finrank_inf_ge`,
    `indepNum_qKneserGraph_eq_of_two_mul_le`, `indepNum_qKneserGraph_eq`, Result 2.2),
    maximum-degree bound (`maxDegree_qKneserGraph_le`, Lemma 2.3),
    treewidth upper bound (`treewidth_qKneserGraph_le`, Corollary 2.4), and
    non-redundant minimal tree decompositions with half-balanced separators
    (`exists_treeDecomposition_minimal_and_balanced_separator`,
    `exists_treeDecomposition_exact_width_minimal_and_balanced_separator`, Lemma 2.5).
- **Section 3 & Section 1 (`GaussianEstimates.lean`, `SubspacePairEstimates.lean`,
  `ParabolicEstimates.lean`, `SeparatorCounting.lean`, `ThresholdDichotomy.lean`,
  `MainTheorem.lean`)**:
  - Gaussian $q$-binomial lower and upper bounds (`qBinom_ge_mul_pow`, `qBinom_le_add_betaQ_mul_pow`,
    Lemma 3.1), subspace-pair intersection counting bound
    (`natCard_subspace_pairs_finrank_inf_eq_le`, Lemma 3.2), and
    parabolic $q$-exponential infinite and finite sum bounds (`tsum_pow_quad_lt_of_vertex_le`,
    `tsum_pow_quad_lt_of_le_vertex`, `tsum_int_pow_quad_lt_of_two_mul_vertex_eq_int`,
    `sum_Icc_pow_quad_lt_of_vertex_le`, `sum_Icc_pow_quad_lt_of_le_vertex`,
    `sum_Icc_pow_quad_lt_of_two_mul_vertex_eq_int`, Lemma 3.3).
  - Quadratic-threshold treewidth theorem for $n \ge 2t(k - t + 1) + k + 1$ (Eq. (1) in
    Theorem 1.1; `treewidth_qKneserGraph_eq_of_two_mul_mul_add_le`),
    main lower-bound threshold dichotomy (`exists_le_epsQ_or_le_sqrt_of_treewidth_ne`, Theorem 3.4,
    reformulating Theorem 1.2), main exact treewidth theorem (`treewidth_qKneserGraph_eq`, Theorem 1.2),
    uniform linear corollary $n \ge 3k - t + 9$
    (`treewidth_qKneserGraph_eq_of_three_mul_sub_add_nine_le`, Corollary 1.3),
    all-$n \ge 2k$ corollary for $q \ge 9$
    (`treewidth_qKneserGraph_eq_of_nine_le_of_lt_sqrt`, Corollary 1.4),
    prime-power formulations (`GaloisField` and `IsPrimePow`), and concrete witnesses over
    `ZMod 2` and `GaloisField 3 2`.
- **Section 4 & Section 1 (`KleinPlucker.lean`, `PluckerCorrespondence.lean`, `HyperbolicGrid.lean`,
  `HyperbolicSection.lean`, `TreeProperties.lean`, `KleinQuadric.lean`, `SecantPlanePair.lean`,
  `SecantPlaneExistence.lean`, `KleinQuadricHelpers.lean`, `KleinQuadricTreewidthCases.lean`,
  `KneserFourTwoOne.lean`)**:
  - Plücker–Klein correspondence (`pluckerQuadricEquiv`, `arePolarOrthogonal_pluckerQuadricEquiv_iff`,
    `card_projectiveQuadric_kleinSixForm`) realizing $K_q(4, 2, 1)$ as the non-orthogonality graph
    `kleinQuadricGraph F` on $Q^+(5, q)$ (`qKneserGraphFourTwoOneIsoKleinQuadric`).
  - $Q^+(3, q)$ $(q + 1) \times (q + 1)$ grid bound (`ncard_kleinQuadric_three_le_of_no_three_pairwise_adj`,
    `ncard_kleinQuadric_three_eq_iff_of_no_three_pairwise_adj`,
    `isHyperbolicQuadric_ncard_le_of_no_three_noncollinear`,
    `isHyperbolicQuadric_ncard_eq_iff_of_no_three_noncollinear`, `secantPerpSegreEquiv`, Lemma 4.1)
    and tree-decomposition branch component properties
    (`treeBranchSet`, `graphBranchSet`, `exists_adj_subset_bag_of_subset_graphBranchSet`,
    `mem_bag_of_adj_of_mem_treeBranchSet`, `mem_treeBranchSet_of_mem_bag_of_notMem_adj`, Lemma 4.2).
  - Exact treewidth of $K_q(4, 2, 1)$ via the Case 1, Case 2.1, and Case 2.2 ($q = 2$ paired
    $4$-cycles) geometric analysis (`treewidth_kleinQuadricGraph_eq`,
    `treewidth_qKneserGraph_four_two_one_eq`, `treewidth_qKneserGraph_four_two_one_eq_natCard`,
    `exists_field_treewidth_qKneserGraph_four_two_one_eq`, and concrete witness
    `treewidth_qKneserGraph_zmod_two_four_two_one` proving $\mathrm{tw}(K_2(4, 2, 1)) = 27$;
    Theorem 1.6 & Theorem 4.3).

## Formalization Notes

None.
