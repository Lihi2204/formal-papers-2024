# Is Peirce's Reduction Thesis Gerrymandered? (`arXiv:2406.14058v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Sergiy Koshkin
- **Title**: *Is Peirce's reduction thesis gerrymandered?*
- **arXiv**: [`arXiv:2406.14058v1`](https://arxiv.org/abs/2406.14058)
- **Publication**: *Transactions of the Charles S. Peirce Society* 58 (2022), no. 4, 271–300, DOI [`10.2979/csp.2022.a886447`](https://doi.org/10.2979/csp.2022.a886447)
- **Root module**: [`Papers/arxiv_2406_14058.lean`](Papers/arxiv_2406_14058/) (`namespace Papers.arxiv_2406_14058`)

## Formalization Notes

### 1. Section 9, Endnote 25 — Sign of $P(x)$ in Koshkin's Reducible Triad Formula

- **Location**: `arXiv:2406.14058v1`, Section 9 (*Which triads are genuine?*), endnote 25 (`\pagenote` at `main.tex:384`, discussing Figure `\ref{Delta}` b).
- **Note**: Endnote 25 writes the explicated first-order formula
  $$\exists t\,[\neg(P(x) \land Q(y, t)) \land R(t, z)]$$
  with $Q := \neg I_2$ and $R(t, z) := (t^2 + z^2 \le 1)$, and states that taking $P(x) := (x \ge 0)$ expresses the triadic relation
  $$(x \ge 0 \land z^2 \le 1) \lor (y^2 + z^2 \le 1).$$
  Because $\neg(P(x) \land \neg(y = t))$ is logically equivalent to $\neg P(x) \lor (y = t)$, eliminating $\exists t$ yields
  $$(\neg P(x) \land z^2 \le 1) \lor (y^2 + z^2 \le 1).$$
  With $P(x) := (x \ge 0)$, this evaluates to $(x < 0 \land z^2 \le 1) \lor (y^2 + z^2 \le 1)$, which differs from $(x \ge 0 \land z^2 \le 1) \lor (y^2 + z^2 \le 1)$ at points such as $(-1, 2, 0)$ and $(1, 2, 0)$.
- **Formalized Counterexample & Repair** ([`GenuinenessAndMeasures.lean`](Papers/arxiv_2406_14058/GenuinenessAndMeasures.lean)):
  - `koshkin_endnote25_erratum_counterexample` proves that with $P(x) := (x \ge 0)$, the formula $\exists t\,[\neg(P(x) \land \neg I_2(y, t)) \land (t^2 + z^2 \le 1)]$ holds at $(-1, 2, 0)$ where `koshkinReducibleTriad` fails, and fails at $(1, 2, 0)$ where `koshkinReducibleTriad` holds.
  - `koshkin_endnote25_erratum_repair` proves that replacing $P(x) := (x \ge 0)$ with $P(x) := (x < 0)$ makes $\exists t\,[\neg(P(x) \land \neg I_2(y, t)) \land (t^2 + z^2 \le 1)]$ equivalent to `koshkinReducibleTriad` on all triples $(x, y, z) \in \mathbb{R}^3$, establishing `isGenerallyReducibleTo_two_koshkinReducibleTriad`.

## Source & Attribution

- **Title**: *Is Peirce's reduction thesis gerrymandered?*
- **Author(s)**: Sergiy Koshkin
- **Copyright**: Copyright © 2024 Sergiy Koshkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14058 (`arXiv:2406.14058v1`); DOI: https://doi.org/10.2979/csp.2022.a886447; Transactions of the Charles S. Peirce Society, 58 (2022) no. 4, 271–300
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, constructions, lemmas, propositions, theorems, and examples across Sections 1–9 of `arXiv:2406.14058v1` in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). One sign discrepancy in Section 9, endnote 25 (`P(x) := (x ≥ 0)` vs. `P(x) := (x < 0)`) is formally witnessed by a counterexample and proved in amended form; see `## Formalization Notes`.

## Source-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Declarations |
| --- | --- | --- |
| Sections 1–4, 6–8 (relations, pluridentities, valency rule, hypostatic abstraction, Kempe & pairing reductions, degeneracy, negated pluridentities) | [`Relations.lean`](Papers/arxiv_2406_14058/Relations.lean) | `Relation`, `pluridentity`, `deltaMonad`, `bondRel`, `valency_rule_bound`, `valency_rule_triad_step`, `teridentity_iff_binidentity`, `pluridentity_succ_eq_bond_teridentity`, `multiid_eq`, `IsSmallRelation`, `hypostatic_abstraction_exists`, `hypostatic_abstraction_domain_extension`, `tetrad_hypostatic_reduction`, `kempe_triple_junction`, `pairing_reduction`, `IsDegenerate`, `IsAdditivelyDegenerate`, `not_isDegenerate_pluridentity`, `exists_or_distrib`, `isAdditivelyDegenerate_not_and_monads`, `not_isDegenerate_neg_pluridentity` |
| Section 5 (Definition 1 & Figure 5 branch-point-faithful explication of first-order operations) | [`Explication.lean`](Papers/arxiv_2406_14058/Explication.lean) | `explication_figure5_equiv`, `UnexplicatedFOL`, `UnexplicatedFOL.IsBranchPointFree`, `UnexplicatedFOL.explicate`, `UnexplicatedFOL.triadCount_explicate_of_isBranchPointFree`, `UnexplicatedFOL.maxArity_explicate_le_two_of_isBranchPointFree`, `UnexplicatedFOL.exists_explicated`, `ExplicatedFOL.AllPredsSatisfy` |
| Sections 5–6 (positive explicated existential graphs, positive irreducibility, positive ternarity `ter⁺`) | [`PositiveReduction.lean`](Papers/arxiv_2406_14058/PositiveReduction.lean) | `PositiveExplicatedEG`, `PositiveExplicatedEG.IsSubtrivalent`, `PositiveExplicatedEG.ternarity`, `PositiveExplicatedEG.graph`, `connected_component_degree_bound`, `IsPositivelyReducibleTo`, `positive_irreducibility`, `triad_positively_reducible_iff_isDegenerate`, `positiveTernarity`, `exists_subtrivalent_eg_of_isSmallRelation`, `positiveTernarity_eq_sub_two`, `positiveTernarity_pluridentity`, `positiveTernarity_le_two_eq_zero`, `consolidate_triple_junction_monad`, `single_place_quantification_triad` |
| Section 6 (Shannon mutual information, canonical `InformationTheory.mutualInfo` bridge, and the "cruelest cut") | [`MutualInformation.lean`](Papers/arxiv_2406_14058/MutualInformation.lean) | `empiricalJointProb`, `empiricalLeftProb`, `empiricalRightProb`, `empiricalMutualInformation`, `cruelestCut`, `empiricalMutualInformation_nonneg`, `empiricalMutualInformation_eq_zero_iff`, `cruelestCut_eq_zero_of_isDegenerate`, `cruelestCut_eq_zero_iff_isDegenerate`, `cruelestCut_pluridentity_pos`, `empiricalJointMeasure`, `mutualInfo_empiricalJointMeasure_eq` |
| Sections 7–9 (explicated first-order formulas, `∃, ∧, ∨` fragment, general ternarity `ter`, `PCF`, `PDF`, disconnected relations) | [`GeneralReduction.lean`](Papers/arxiv_2406_14058/GeneralReduction.lean) | `ExplicatedFOL`, `ExplicatedFOL.IsBoundExplicated`, `ExplicatedFOL.IsExplicated`, `ExplicatedFOL.IsExistentialAndOr`, `ExplicatedFOL.maxArity`, `ExplicatedFOL.triadCount`, `IsGenerallyReducibleTo`, `generalTernarity`, `PartitionedFOL`, `PartitionedFOL.exists_pdf`, `PartitionedFOL.exists_pcf`, `IsInPDF`, `IsInPCF`, `isInPDF_iff_isInPCF`, `IsDisconnectedRelation`, `IsDisconnectedRelation.exists_isInPDF`, `IsDegenerate.isDisconnectedRelation`, `IsAdditivelyDegenerate.isDisconnectedRelation` |
| Sections 8–9 (place-incidence graphs, connected triad lower bound, general irreducibility of connected polyads and infinite pluridentities, delta decomposition, disconnectedness of finite relations) | [`GeneralIrreducibility.lean`](Papers/arxiv_2406_14058/GeneralIrreducibility.lean) | `ExplicatedFOL.incGraph`, `ExplicatedFOL.exists_isolated_port_partitioned`, `ExplicatedFOL.le_triadCount_of_not_isDisconnectedRelation`, `general_irreducibility_triad`, `not_isInPDF_pluridentity_of_infinite`, `not_isDisconnectedRelation_pluridentity_of_infinite`, `pluridentity_generally_irreducible_of_infinite`, `delta_decomposition`, `isDisconnectedRelation_of_finset`, `isDisconnectedRelation_of_finite`, `isDisconnectedRelation_pluridentity_of_finite` |
| Section 8 (negation-free `∃, ∧, ∨` general reducibility of finite relations to triads) | [`DeltaReduction.lean`](Papers/arxiv_2406_14058/DeltaReduction.lean) | `exists_existentialAndOr_of_finset`, `finite_relation_generally_reducible_to_triads` |
| Sections 8–9 (nested-monad PDFs and general irreducibility of teridentity and pluridentities on all nontrivial domains) | [`TeridentityGenuineness.lean`](Papers/arxiv_2406_14058/TeridentityGenuineness.lean) | `PartitionedFOL.exists_nested_monad_pdf`, `not_isGenerallyReducibleTo_two_teridentity`, `not_isGenerallyReducibleTo_two_pluridentity` |
| Sections 8–9 (EG-to-FOL translation, unconditional general reducibility to triads, `ter ≤ ter⁺`, `ter = ter⁺ = n - 2` on connected relations, `1 ≤ ter(I_n) ≤ n - 2`, strict separation on Cartesian sums) | [`TernarityComparison.lean`](Papers/arxiv_2406_14058/TernarityComparison.lean) | `PositiveExplicatedEG.toExplicatedFOL`, `PositiveExplicatedEG.toExplicatedFOL_spec`, `PositiveExplicatedEG.toExplicatedFOL_isExistentialAndOr`, `general_reducibility_to_triads`, `isGenerallyReducibleTo_three`, `generalTernarity_le_positiveTernarity`, `le_generalTernarity_of_not_isDisconnectedRelation`, `generalTernarity_eq_positiveTernarity_of_not_isDisconnectedRelation`, `generalTernarity_teridentity`, `one_le_generalTernarity_pluridentity`, `generalTernarity_pluridentity_le`, `generalTernarity_pluridentity_of_infinite`, `generalTernarity_lt_positiveTernarity_cartesian_sum`, `genuineness_semantic_bounds` |
| Section 9 (Koshkin's reducible triad on `ℝ`, endnote 25 sign correction, keys, Herzberger's large tetrad on `Fin 3`) | [`GenuinenessAndMeasures.lean`](Papers/arxiv_2406_14058/GenuinenessAndMeasures.lean) | `koshkinReducibleTriad`, `not_isDegenerate_koshkinReducibleTriad`, `not_isAdditivelyDegenerate_koshkinReducibleTriad`, `isGenerallyReducibleTo_two_koshkinReducibleTriad`, `koshkin_endnote25_erratum_counterexample`, `koshkin_endnote25_erratum_repair`, `IsKey`, `isKey_pluridentity`, `herzbergerTetrad`, `not_isSmallRelation_herzbergerTetrad`, `not_isDegenerate_herzbergerTetrad`, `not_two_triad_bond_herzbergerTetrad`, `four_triad_bond_herzbergerTetrad` |
