# Mutations of Ordinary Torsion Theories and Generalized Torsion Theories Connected by a Serre Subcategory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Takeshi Yoshizawa, *Mutations of ordinary torsion theories and generalized torsion theories connected by a Serre subcategory* (`arXiv:2405.14152`, `main.tex`).

## Source & Attribution

- **Title**: *Mutations of ordinary torsion theories and generalized torsion theories connected by a Serre subcategory*
- **Author(s)**: Takeshi Yoshizawa
- **Copyright**: Copyright © 2025 Takeshi Yoshizawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.14152 (`arXiv:2405.14152v1`); DOI: https://doi.org/10.1080/00927872.2025.2580536; Communications in Algebra (Rank #239)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions, remarks, lemmas, theorems, corollaries, and examples from `main.tex` are formalized inside `namespace Papers.arxiv_2405_14152` **entirely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Abelian category generality**: Sections 2–4 work uniformly over general abelian categories via `Abelian.IsDicksonTorsionPair`, specialize to well-powered abelian categories with coproducts (`[LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C]`), and instantiate directly on `ModuleCat R` (showing equivalence between Dickson torsion pairs and `Abelian.TorsionTheory`).
- **Cited preliminaries**: Supporting results from `[Y-2012]` (Lemmas 2.1 and 2.2(1) on associated primes and extension closure of support-torsion subcategories $\mathcal{T}_W$) are proved directly under standard Lean axioms in `SupportTorsion.lean`.
- **Non-vacuity**: Concrete witnesses over $\mathbb{Z}_{(2)} = \mathrm{Localization.AtPrime}\,(2)$ in `Example.lean` establish joint satisfiability of the Section 5 hypotheses, non-triviality of stable hearts, and pairwise distinctness of left, right, and middle mutations.
- **Formalization notes**: See `## Formalization Notes` (`None.`).

## Module Map

Root import: `Papers/arxiv_2405_14152.lean` (`Papers.arxiv_2405_14152`).

| Module | Coverage |
|:--- |:--- |
| `Papers/arxiv_2405_14152/Defs.lean` | Extension subcategories $\mathcal{P} * \mathcal{Q}$, ordinary torsion theories, $\mathcal{S}$-torsion theories (`IsSerreTorsionTheory`), `\label{basic-lemma}` |
| `Papers/arxiv_2405_14152/Mutations.lean` | Canonical pairs and canonical hearts, $\Phi_{\mathcal{S}}$, separations $\Psi^L_{\mathcal{S}}, \Psi^R_{\mathcal{S}}, \Psi^M_{(\mathcal{S},\mathcal{U},\mathcal{V})}$, connected separations $\Psi^{CL}, \Psi^{CR}, \Psi^{CM}$, `\label{remark-mutations}` |
| `Papers/arxiv_2405_14152/LeftRightMutation.lean` | Section 3: `\label{left-mutation}`, `\label{corollary-right-mutation}` |
| `Papers/arxiv_2405_14152/MiddleMutation.lean` | Section 4: `\label{canonical-pair-lemma}`, `\label{corollary-middle-mutation}` |
| `Papers/arxiv_2405_14152/MainResults.lean` | Unlabelled Section 4 corollary (`(U, V) = (0, S), (S, 0)`) and Section 1 `\label{main-theorem}`, `\label{main-corollary}` |
| `Papers/arxiv_2405_14152/SupportTorsion.lean` | Section 5 prerequisites: `IsStableSerreClass`, support-torsion pair $(\mathcal{T}_W, \mathcal{F}_W)$, `[Y-2012, Lemmas 2.1 & 2.2(1)]` |
| `Papers/arxiv_2405_14152/StableHeart.lean` | Section 5: `\label{orthogonal-vanish-lemma}`, `\label{stable-heart}` |
| `Papers/arxiv_2405_14152/Example.lean` | Section 5: `\label{example-mutations}` (parts (1)–(6)) and concrete $\mathbb{Z}_{(2)}$ separation and non-triviality witnesses |

## Paper-to-Lean Inventory

| Source label | Primary Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, `\label{main-theorem}` | `main_theorem_of_wellPowered`, `main_theorem` | `MainResults.lean` |
| Section 1, `\label{main-corollary}` | `main_corollary_of_wellPowered`, `main_corollary` | `MainResults.lean` |
| Section 2, unlabelled Definition (torsion theory, Serre class, extension) | `Abelian.TorsionTheory`, `torsionTheory_iff_hom_eq_zero`, `ObjectProperty.IsSerreClass`, `extensionSubcategory` | `Defs.lean` |
| Section 2, `\label{basic-remark-ordinal}` | `isDicksonTorsionPair_iff_torsionTheory_moduleCat`, `extensionSubcategory_eq_top_of_torsionTheory`, `torsionTheory_iff_inf_eq_isZero_and_extensionSubcategory_eq_top` | `Defs.lean` |
| Section 2, `\label{Heart-torsion-theory}` | `IsSerreTorsionTheory`, `isSerreTorsionTheory_moduleCat_iff_range` | `Defs.lean` |
| Section 2, `\label{basic-lemma}` | `IsSerreTorsionTheory.extensionSubcategory_heart_right`, `.extensionSubcategory_heart_left`, `.inf_eq_heart`, `.left_inf_heart`, `.heart_inf_right`, `.left_canonical_le`, `.right_canonical_le` | `Defs.lean` |
| Section 2, unlabelled Definition (canonical pair / canonical heart) | `IsCanonicalPair`, `IsLeftCanonicalHeart`, `IsRightCanonicalHeart` | `Mutations.lean` |
| Section 2, `\label{definition-mutations}` | `serreConnection`, `leftSeparation`, `rightSeparation`, `middleSeparation`, `leftConnectedSeparation`, `rightConnectedSeparation`, `middleConnectedSeparation`, `IsLeftHeartMutation`, `IsRightHeartMutation`, `IsMiddleHeartMutation`, `IsLeftSerreMutation`, `IsRightSerreMutation`, `IsMiddleSerreMutation`, `isSerreTorsionTheory_serreConnection` | `Mutations.lean` |
| Section 2, `\label{remark-mutations}` | `leftOrthogonal_isZero_eq_top`, `rightOrthogonal_isZero_eq_top`, `isSerreTorsionTheory_isZero_iff_torsionTheory`, `serreConnection_isZero`, `middleSeparation_isZero` | `Mutations.lean` |
| Section 3, `\label{left-mutation}` | `isDicksonTorsionPair_leftSeparation_iff`, `isLeftHeartMutation_iff_of_wellPowered`, `isLeftHeartMutation_moduleCat_iff` | `LeftRightMutation.lean` |
| Section 3, `\label{corollary-left-mutation}` | `isDicksonTorsionPair_leftConnectedSeparation_iff`, `isLeftSerreMutation_iff_of_wellPowered`, `isLeftSerreMutation_moduleCat_iff` | `LeftRightMutation.lean` |
| Section 3, `\label{right-mutation}` | `isDicksonTorsionPair_rightSeparation_iff`, `isRightHeartMutation_iff_of_wellPowered`, `isRightHeartMutation_moduleCat_iff` | `LeftRightMutation.lean` |
| Section 3, `\label{corollary-right-mutation}` | `isDicksonTorsionPair_rightConnectedSeparation_iff`, `isRightSerreMutation_iff_of_wellPowered`, `isRightSerreMutation_moduleCat_iff` | `LeftRightMutation.lean` |
| Section 4, `\label{canonical-pair-lemma}` | `isCanonicalPair_of_isDicksonTorsionPair_middleSeparation`, `isCanonicalPair_of_isMiddleHeartMutation_of_wellPowered`, `isCanonicalPair_of_isMiddleHeartMutation` | `MiddleMutation.lean` |
| Section 4, `\label{canonical-heart-lemma}` | `isLeftCanonicalHeart_of_isDicksonTorsionPair_middleSeparation`, `isRightCanonicalHeart_of_isDicksonTorsionPair_middleSeparation`, `isLeftCanonicalHeart_and_isRightCanonicalHeart_of_isMiddleHeartMutation` | `MiddleMutation.lean` |
| Section 4, `\label{torsion-pair-heart-lemma}` | `hom_eq_zero_and_extensionSubcategory_eq_heart_of_isDicksonTorsionPair`, `hom_eq_zero_and_extensionSubcategory_eq_heart_of_isMiddleHeartMutation` | `MiddleMutation.lean` |
| Section 4, `\label{middle-mutation}` | `isDicksonTorsionPair_middleSeparation_iff`, `isMiddleHeartMutation_iff_of_wellPowered`, `isMiddleHeartMutation_moduleCat_iff` | `MiddleMutation.lean` |
| Section 4, unlabelled Corollary | `middleSeparation_isZero_left_eq`, `middleSeparation_isZero_right_eq`, `isDicksonTorsionPair_middleSeparation_zero_tfae`, `isMiddleHeartMutation_zero_tfae_of_wellPowered`, `isMiddleHeartMutation_zero_tfae`, `middleSeparation_zero_eq_of_isMiddleHeartMutation_zero_left`, `middleSeparation_zero_eq_of_isMiddleHeartMutation_zero_right` | `MainResults.lean` |
| Section 4, `\label{corollary-middle-mutation}` | `isDicksonTorsionPair_middleConnectedSeparation_iff`, `isMiddleSerreMutation_iff_of_wellPowered`, `isMiddleSerreMutation_moduleCat_iff` | `MiddleMutation.lean` |
| Section 5, stable Serre & $\mathcal{T}_W, \mathcal{F}_W$ (`[Y-2012]`) | `IsStableSerreClass`, `supportTorsionClass`, `supportTorsionFreeClass`, `torsionTheory_supportTorsion`, `isStableSerreClass_supportTorsionClass`, `associatedPrimeSpectrum_eq_union_supportTorsion`, `extensionSubcategory_supportTorsionClass` | `SupportTorsion.lean` |
| Section 5, `\label{orthogonal-vanish-lemma}` | `leftOrthogonal_eq_isZero_of_mem_injectiveEnvelope`, `leftOrthogonal_eq_isZero_of_mem_injectiveEnvelope_residueField`, `leftOrthogonal_eq_isZero_of_isStableSerreClass` | `StableHeart.lean` |
| Section 5, `\label{stable-heart}` | `inf_leftOrthogonal_eq_isZero`, `isLeftCanonicalHeart_iff_eq_of_mem_injectiveEnvelope`, `isLeftCanonicalHeart_iff_eq_of_isStableSerreClass` | `StableHeart.lean` |
| Section 5, `\label{example-mutations}` (1)–(6) | `example_isSerreTorsionTheory_and_isCanonicalPair`, `example_isRightCanonicalHeart_and_rightMutation`, `example_leftMutation_tfae`, `example_leftSeparation_eq_isZero_top`, `example_middle_heart_pair`, `example_middleMutation_iff`, `example_middleSeparation_eq_of_isLeftCanonicalHeart`, `example_mutations_subset` | `Example.lean` |
| Concrete $\mathbb{Z}_{(2)}$ witnesses | `int_span_two_isPrime`, `IntLocTwo`, `intLocTwo_mutations_pairwise_ne`, `intLocTwo_proper_stable_serre_witness` | `Example.lean` |
