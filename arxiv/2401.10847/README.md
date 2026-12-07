# The Asymptotic Behaviour of $\mathrm{sat}(n, \mathcal{F})$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Asier Calbet** and **Andrea Freschi**, *The Asymptotic Behaviour of
$sat(n,\mathcal{F})$* (`arXiv:2401.10847`), published in *The Electronic Journal of Combinatorics*
(2026, `https://doi.org/10.37236/13055`).

## Source & Attribution

- **Title**: *The Asymptotic Behaviour of $sat(n,\mathcal{F})$*
- **Author(s)**: Asier Calbet, Andrea Freschi
- **Copyright**: Copyright © 2026 Asier Calbet, Andrea Freschi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10847 (`arXiv:2401.10847v1`); DOI: https://doi.org/10.37236/13055; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every theorem, lemma, corollary, example, and mathematical remark in the compiled source
`main.tex` (`arXiv:2401.10847`) is formalized in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
megatheorem axioms. Tuza's 1986 saturation conjecture, which is stated in
Section 1 as an open problem motivating the paper's results, is formalized as the canonical `Prop`
definition `SimpleGraph.TuzaSaturationConjecture` in
`PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation`.

Shared graph-saturation definitions and background results are imported from:
- `PaperLib.Combinatorics.MinDegreeThreshold.NeighborhoodVC` (`SimpleGraph.FamilyFree`,
  `SimpleGraph.IsMaximalFree`)
- `PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation`
  (`SimpleGraph.IsFamilySaturated`, `SimpleGraph.IsGraphSaturated`, `SimpleGraph.familySat`,
  `SimpleGraph.graphSat`, the Kászonyi–Tuza linear upper bound `SimpleGraph.isBigO_familySat`,
  and `SimpleGraph.TuzaSaturationConjecture`)

All paper-specific declarations are isolated in `namespace Papers.arxiv_2401_10847` and exported
through `Papers/arxiv_2401_10847.lean`.

## Section-to-Module Mapping

| Source Section & Results (`arXiv:2401.10847`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Kászonyi–Tuza bound | `PaperLib/Combinatorics/ExtremalGraphTheory/GraphSaturation.lean` | `SimpleGraph.familySat`, `SimpleGraph.graphSat`, `SimpleGraph.isBigO_familySat`, `SimpleGraph.TuzaSaturationConjecture` |
| Section 2, Lemma 1 | `Papers/arxiv_2401_10847/Intervals.lean` | `IsUnionOfAtMostIntervals`, `isUnionOfAtMostIntervals_sdiff_of_ordConnected`, `isUnionOfAtMostIntervals_sdiff` |
| Section 2, Lemma 2 | `Papers/arxiv_2401_10847/Antichain.lean` | `IsGraphAntichain`, `edgeSlice`, `exists_dense_antichain`, `exists_antichain_asymptotic` |
| Section 2, Theorem 1, Parts 1 & 3 | `Papers/arxiv_2401_10847/ArbitraryUpperBound.lean` | `upperIntervalBound`, `isUnionOfAtMostIntervals_familySat_eq`, `familySat_tendsto_atTop_or_eventually_const`, `exists_finite_family_eventually_const_familySat` |
| Section 2, Theorem 1, Part 2 & full dichotomy | `Papers/arxiv_2401_10847/ArbitraryFamilies.lean` | `exists_family_eventually_eq_of_antichain`, `arbitrary_family_saturation_dichotomy` |
| Section 1 & 2, Corollaries 1–3 | `Papers/arxiv_2401_10847/ArbitraryCorollaries.lean` | `exists_family_eventually_eq_of_eventually_mono`, `exists_family_eventually_eq_of_log_lower_bound`, `seqAccumulationPoints`, `exists_family_accumulationPoints_eq`, `exists_family_accumulationPoints_eq_iff`, `tuzaSaturationConjecture_iff_existsUnique_accumulationPoint` |
| Section 3, Lemma 3 | `Papers/arxiv_2401_10847/SmallTrees.lean` | `replicateGraph`, `attachCopies`, `exists_coprime_subtree_attachCopies` |
| Section 3, Theorem 2, Part 1 | `Papers/arxiv_2401_10847/QuasiFiniteBlueprints.lean`, `Papers/arxiv_2401_10847/QuasiFinitePart1.lean` | `IsQuasiFiniteFamily`, `IsFamilySaturatedBlueprint`, `blueprintResidues`, `exists_threshold_isFamilySaturatedBlueprint`, `le_card_edgeSet_of_not_blueprint`, `mem_blueprintResidues_add_subtree`, `quasi_finite_family_blueprint_residues_asymptotics`, `quasi_finite_family_asymptotics_part_one` |
| Section 3, Theorem 2, Part 2 & full classification | `Papers/arxiv_2401_10847/QuasiFiniteTrees.lean`, `Papers/arxiv_2401_10847/QuasiFiniteCycleFamily.lean`, `Papers/arxiv_2401_10847/QuasiFinitePart2.lean` | `qfTree`, `InQfPrime`, `qfFamily`, `qfCycleLen`, `qfConstructedFamily`, `classify_blueprint_qfConstructedFamily`, `quasi_finite_family_asymptotics_part_two`, `quasi_finite_family_saturation_asymptotics` |
| Section 4, Lemma 4 | `Papers/arxiv_2401_10847/SingletonBlueprints.lean`, `Papers/arxiv_2401_10847/SingletonLemma.lean` | `TreeExtCreatesNewComponent`, `IsGraphSaturatedBlueprint`, `exists_isGraphSaturatedBlueprint_modEq`, `exists_isGraphSaturatedBlueprint_mod` |
| Section 4, Example 1 & Remark | `Papers/arxiv_2401_10847/SingletonExample.lean` | `starEight`, `counterexampleF`, `counterexampleF_satisfies_sinfam_hyp`, `card_mod_eight_ne_seven_of_isDisjointUnionOfCliques_saturated`, `truszczynskiTuzaGraph`, `free_counterexampleF_truszczynskiTuzaGraph`, `not_isGraphSaturated_truszczynskiTuzaGraph`, `eight_le_card_of_treeExtCreatesNewComponent_counterexampleF`, `iso_starEight_of_card_eight_treeExtCreatesNewComponent_counterexampleF` |
| Section 4, Theorem 3 & Remarks | `Papers/arxiv_2401_10847/SingletonTheorem.lean` | `treeExtCreatesNewComponent_of_isGraphSaturatedBlueprint`, `singleton_family_saturation_dichotomy`, `exists_limit_graphSat_div_of_upper_sublinear`, `exists_graph_graphSat_eq_one_sub_inv_mul_add_bigO`, `exists_finite_component_collection_determining_singleton_asymptotics` |
