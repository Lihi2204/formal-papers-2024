# Conditional Park–Pham Bounds under Positive Correlation (`arXiv:2402.17872v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bryce Alan Christopherson and Darian Colgrove,
*Conditional Park--Pham Bounds under Positive Correlation* (`arXiv:2402.17872v3`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Conditional Park--Pham Bounds under Positive Correlation*
- **Author(s)**: Bryce Alan Christopherson, Darian Colgrove
- **Copyright**: Copyright © 2026 Bryce Alan Christopherson, Darian Colgrove (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.17872 (`arXiv:2402.17872v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every compiled definition, lemma, proposition, theorem, corollary,
remark, and worked example in the `v3` LaTeX source (`_arxiv_version__main__1_.tex`) of
`arXiv:2402.17872v3`. Every result—including Bell's optimal $\varepsilon$-dependent Park–Pham
theorem, Harris's inequality, independent-coordinate factorization, finite-poset Boolean lifts, and
the $\mathrm{Av}(231)$ Catalan enumeration—is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no megatheorem axioms or open-conjecture assumptions.

All results are stated on canonical `Mathlib` and `PaperLib` carriers:
- `Finset X`, `UpperSet`, `upperClosure`, `OrderEmbedding`, `PMF`, `MeasureTheory.Measure`,
  `ProbabilityTheory.cond`, `ProbabilityTheory.IndepSet`, and `Nat.catalan` from `Mathlib`.
- `BooleanFunction.pBiasedMeasure`, `BooleanFunction.expectationThreshold`,
  `BooleanFunction.maxMinimalCard`, `BooleanFunction.hittingFamily`, and Bell's optimal
  $\varepsilon$-bound `BooleanFunction.bell_park_pham_eps_bound` in
  `PaperLib.Combinatorics.BooleanFunction.BellThreshold`.
- `Order.principalIdealEmbedding` in `PaperLib.Combinatorics.Ramsey.PosetRamsey` and
  `Order.minimalElements` in `PaperLib.Order.OrthomodularPoset.Basic`.
- `PatternPerm`, `PatternPerm.Avoids`, `PatternPerm.perm231`, `PatternPerm.avoidsClass`,
  `PatternPerm.classSlice` in `PaperLib.Combinatorics.Permutation.WilfCollapse`, and
  `Equiv.Perm.card_avoidsPattern_perm231_eq_catalan` in
  `PaperLib.Combinatorics.PermutationPattern.CatalanAvoidance`.

## Section-to-Module Mapping

### Supporting Library Modules

- `PaperLib.Combinatorics.BooleanFunction.BellThreshold`:
  - `BooleanFunction.bell_park_pham_eps_bound` (Bell 2023, optimal $\varepsilon$-bound
    $p > 48\,q(\mathcal{F})\,\log_2(\ell(\mathcal{F})/\varepsilon) \implies \mu_p(\mathcal{F}) > 1 - \varepsilon$)
- `PaperLib.Combinatorics.Ramsey.PosetRamsey`:
  - `Order.principalIdealEmbedding` (principal down-set order embedding $P \hookrightarrow_o 2^P$)
- `PaperLib.Order.OrthomodularPoset.Basic`:
  - `Order.minimalElements` (minimal elements of a subset in a poset)
- `PaperLib.Combinatorics.Permutation.WilfCollapse`:
  - `PatternPerm.avoidsClass`, `PatternPerm.classSlice` (pattern-avoidance classes and length slices)
- `PaperLib.Combinatorics.PermutationPattern.CatalanAvoidance`:
  - `Equiv.Perm.card_avoidsPattern_perm231_eq_catalan` ($|\mathrm{Av}_n(231)| = \mathrm{Cat}_n$)

### Paper Modules (`namespace Papers.arxiv_2402_17872`)

- `Papers/arxiv_2402_17872/Background.lean` (Section 1):
  - `pBiasedPMF`, `pBiasedProbMeasure`, `pBiasedProbMeasure_apply_toReal`,
    `pBiasedProbMeasure_cond_apply_toReal`, `pBiasedMeasure_pos_of_nonempty`,
    `pBiasedProbMeasure_ne_zero_of_nonempty`: $p$-biased product probability measure and
    conditional probabilities on `Finset X`
  - **Theorem 1.1**: `bell_optimal_eps_bound`,
    `bell_optimal_eps_bound_measure`

- `Papers/arxiv_2402_17872/ConditionalBounds.lean` (Sections 2–4):
  - **Definition 2.1** (positive correlation at $p$): `PositivelyCorrelated`,
    `positivelyCorrelated_def`, `positivelyCorrelated_iff_probMeasure`
  - **Theorem 2.2**:
    `condProb_ge_pBiasedMeasure_of_positivelyCorrelated`, `conditional_park_pham_transfer`,
    `conditional_park_pham_transfer_nonempty`
  - **Theorem 3.1**: `pBiasedWeight_mul_eq_inter_mul_union`,
    `harris_inequality`
  - **Remark 3.2**: `condProb_ge_pBiasedMeasure_of_upper`, `upper_set_conditional_park_pham`
  - **Proposition 3.3**: `liftLeft`, `liftRight`,
    `isNontrivialUpperSet_liftLeft`, `independent_coordinate_measure_eq_mul`,
    `independent_coordinate_indepSet`, `positivelyCorrelated_independent_coordinate`,
    `independent_coordinate_conditioning`
  - **Theorem 4.1**: `boolean_lift_theorem`, `boolean_lift_theorem_rv`
  - **Lemma 4.2**: `poset_intersection_lemma`
  - **Induced poset distribution $\nu_p$**: `inducedPosetPMF`, `inducedPosetMeasure`,
    `isProbabilityMeasure_inducedPosetMeasure`, `rv_conversion`, `rv_conversion_law`
  - **Corollary 4.3**:
    `embedded_poset_positive_correlation`, `embedded_poset_positive_correlation_rv`
  - **Corollary 4.4**: `upper_image_poset_corollary`,
    `upper_image_poset_corollary_rv`

- `Papers/arxiv_2402_17872/PermutationClass.lean` (Permutation-Class & Catalan Infrastructure for Examples 5.2 and 5.4):
  - `posetMinimalElements`, `hittingFamily_posetMinimal_inter_range_principalIdeal`,
    `isNontrivialUpperSet_hittingFamily_posetMinimal`, `maxMinimalCard_hittingFamily_posetMinimal`,
    `expectationThreshold_hittingFamily_posetMinimal`
  - `permLength`, `truncPermClass`, `truncPermClass_isLowerSet`
  - `av231Class`, `card_classSlice_av231Class`, `card_truncPermClass_av231`, `av231UpperSet`,
    `posetMinimalElements_av231UpperSet`, `card_posetMinimalElements_av231UpperSet`,
    `card_av231UpperSet`

- `Papers/arxiv_2402_17872/Examples.lean` (Section 5 & Joint Non-Vacuity Witnesses):
  - **Remark 3.4 & Example 5.1**: `evenParitySet`, `liftRight_evenParitySet_not_isUpperSet`,
    `liftRight_evenParitySet_not_isLowerSet`, `example51_nonmonotone_cond_bound`,
    `example51_witness`
  - **Example 5.2**: `example52_poset_perm_bound`,
    `example52_permClass_bound`
  - **Example 5.4** (stack-sortable permutations $\mathrm{Av}(231)$): `example54_prob_half_eq`,
    `example54_hittingFamily_half_eq`, `example54_posCorr_half_iff`,
    `example54_posCorr_eventually`, `example54_stack_sortable_bound`, `example54_witness_k2_n3`
  - **Non-vacuity witness for Corollary 4.4**: `upper_image_poset_corollary_witness`

- `Papers/arxiv_2402_17872.lean`: Root re-export module for all paper modules.
