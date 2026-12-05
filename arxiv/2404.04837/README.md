# GATlab: Modeling and Programming with Generalized Algebraic Theories

Lean 4 (`v4.36.0`) formalization of Owen Lynch, Kris Brown, James Fairbanks, and Evan Patterson,
*GATlab: Modeling and Programming with Generalized Algebraic Theories* (`arXiv:2404.04837`,
MFPS 2024 / ENTICS). All declarations live in `namespace Papers.arxiv_2404_04837`, are exported
via `Papers/arxiv_2404_04837.lean`, and are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *GATlab: Modeling and Programming with Generalized Algebraic Theories*
- **Author(s)**: Owen Lynch, Kris Brown, James Fairbanks, Evan Patterson
- **Copyright**: Copyright © 2024 Owen Lynch, Kris Brown, James Fairbanks, Evan Patterson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.04837 (`arXiv:2404.04837`); DOI: https://doi.org/10.46298/entics.14666
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Overview

| Module | Paper Section(s) | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2404_04837/Syntax.lean` | §2 (`main.tex:370-465`) | Type-equality-free GAT syntax (`TermExpr`, `TypeExpr`, `Context`, `GAT`), well-formedness, dependent typing & equational derivability (`HasType`, `DerivesEq`), computable sort-inference (`inferSort`) with soundness/completeness/uniqueness, and substitution admissibility. |
| `Papers/arxiv_2404_04837/Models.lean` | §2.1 & §3.1–3.3 (`main.tex:480-768`) | General set-theoretic `GATModel` + soundness (`GATModel.sound`); ML-module `MonoidModel`s (`intPlusMonoid`, `intTimesMonoid`, `stringMonoid`, `modularPlusMonoid`); fibered vs. indexed category models (`smallCategoryEquivFiberedCat`, `indexedCatEquivFiberedCat`, `fiberedCatEquivIndexedCat`, strict cardinality-jump witness); Grothendieck equivalence `Family B ≌ Over B`; parametric `sliceC` equivalence with `Over`. |
| `Papers/arxiv_2404_04837/FreeModels.lean` | §3.4 (`main.tex:769-785`) | Initial/free category model via associativity/unitality normalization (`associateUnit`), equivalence with Mathlib's `Quiver.Path` / `Paths`, universal property via `Paths.lift`, and the two-symbol graph example. |
| `Papers/arxiv_2404_04837/Scopes.lean` | §5.1 (`main.tex:1089-1115`) | Lexical scope tags (`ScopeBinding`, `Scope`, `ScopedIdent`, `ScopeContext`), capture-avoiding substitution (`Cslib.HasSubstitution` instance), hygiene invariance theorems, and concrete dynamic-capture vs. scope-tag separation witness. |
| `Papers/arxiv_2404_04837/Morphisms.lean` | §4.1–4.3 (`main.tex:788-1059`) | Four-class morphism hierarchy (`IdTheoryMap`, `InclTheoryMap`, `SimpleTheoryMap`, `TheoryMap`), pushforward and Kleisli composition, decidable checkers (`InclTheoryMap.checkValid`, `SimpleTheoryMap.checkWellTyped`, `SimpleTheoryMap.checkValid`) with soundness, and Mathlib's `SmallCategory WellFormedGAT`. |
| `Papers/arxiv_2404_04837/Migration.lean` | §4.3 (`main.tex:1010-1031`) | Declarative model migration (`migrateModel`), evaluation pullback lemmas (`migrateModel_evalTerm`, `migrateModel_evalType`), and contravariant functoriality (`migrateModel_id`, `migrateModel_comp`). |
| `Papers/arxiv_2404_04837/Pushouts.lean` | §4.3 (`main.tex:1064-1086`) | Syntactic constructor renaming (`GAT.rename`), compatible inclusion spans (`CompatibleSpan`), union pushout (`unionPushout`), well-formedness, inclusion validity, and the full categorical pushout universal property (`unionPushout_universal`) in `WellFormedGAT`. |
| `Papers/arxiv_2404_04837/Theories.lean` | §2 & §4 (`main.tex:385-460`, `805-1084`) | Concrete well-formed GATs (`thEmpty`, `thSet`, `thMonoid`, `thCategory` following Figure 1(b), `thPreorder`, `thArith`, `thRing`, `thAdditiveAbelianGroup`, `thModule` via `unionPushout`), valid/invalid context proofs, sort-inference witness, and standard arithmetic models on `ℕ` and `ℤ`. |
| `Papers/arxiv_2404_04837/Examples.lean` | §4.1–4.3 (`main.tex:834-1059`) | Concrete morphisms (`plusM`, `timesM`, `catToPreorder`, `opMonoid`, `opCat`), pushforward evaluations, strict hierarchy separations (`Incl ⊊ Simple ⊊ TheoryMap`), refutations (`bad1`, `bad2`), involutivity, and declarative migrations recovering `(ℤ, 0, +)`, `(ℤ, 1, *)`, `MulOpposite`, `Preorder.smallCategory`, and `Cᵒᵖ`. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2404_04837.*`) |
| :--- | :--- |
| §2, Fig. 1(b) (`main.tex:385-403`): `ThCategory` | `thCategory`, `thCategory_wellFormed` |
| §2 (`main.tex:414-423`): Valid & invalid contexts | `Context.WellFormed`, `thCategory_valid_contexts`, `thCategory_invalid_context` |
| §2 (`main.tex:446-460`): Type-equality-free sort inference | `inferSort`, `inferSort_eq_some_iff`, `wellSortedTerm_unique`, `HasType.inferSort_eq`, `derivesEq_preserves_inferSort`, `inferSort_compose_hom` |
| §2.1 (`main.tex:487-493`): Set-theoretic GAT models & soundness | `GATModel`, `GATModel.sound`, `GATModel.sound_eq` |
| §3.1 (`main.tex:546-651`): ML-module monoid models (`IntPlus`, `IntTimes`, `String`, `Mod n`) | `MonoidModel`, `intPlusMonoid`, `intTimesMonoid`, `stringMonoid`, `modularPlusMonoid`, `intPlusMonoid_and_intTimesMonoid_eval`, `stringMonoid_eval`, `modularPlusMonoid_seven_eval` |
| §3.2 (`main.tex:656-755`): Fibered vs. indexed category models & cardinality jump | `FiberedCategoryModel`, `smallCategoryEquivFiberedCat`, `finSetFiberedModel`, `IndexedCategoryModel`, `indexedCatEquivFiberedCat`, `fiberedCatEquivIndexedCat`, `overlappingIndexedModel_card_lt_toFibered`, `IndexedCategoryModel.toGATModel` |
| §3.3 (`main.tex:756-768`): Grothendieck equivalence & parametric `SliceC` | `Family`, `grothendieckFamilyEquiv`, `SliceOb`, `sliceC`, `sliceCEquivOver`, `finSetSliceOverTwo_nonvacuous` |
| §3.4 (`main.tex:769-785`): Free/initial category models & 2-symbol example | `FreeCatExpr`, `FreeCatEq`, `associateUnit`, `freeCatEq_iff_associateUnit_eq`, `freeCatQuotEquivPaths`, `freeCategory_universal`, `TwoSymOb`, `TwoSymEdge` |
| §4.1 (`main.tex:805-905`): `ThMonoid`, `ThArith`, `PlusM`, `TimesM`, `Bad₁`, `Bad₂`, pushforward | `thMonoid`, `thArith`, `plusMSimple`, `plusM`, `plusM_isValid`, `plusM_pushforward_example`, `timesM`, `timesM_isValid`, `bad1_isWellTyped`, `bad1_not_preservesEq`, `bad2_not_isWellTyped` |
| §4.2 (`main.tex:916-996`): Four morphism classes, `ThPreorder`, `F`, `OpMonoid`, strict hierarchy | `IdTheoryMap`, `InclTheoryMap`, `SimpleTheoryMap`, `TheoryMap`, `catToPreorder_isValid`, `catToPreorder_not_incl`, `opMonoid_isValid`, `opMonoid_pushforward_example`, `opMonoid_not_simple`, `opMonoid_involutive` |
| §4.3 (`main.tex:999-1059`): Category `GAT`, Kleisli composition, validity checkers, `migrate_model`, `OpCat` | `instCategoryWellFormedGAT`, `TheoryMap.IsValid.comp`, `InclTheoryMap.checkValid_sound`, `SimpleTheoryMap.checkWellTyped_sound`, `SimpleTheoryMap.checkValid_sound`, `migrateModel`, `migrateModel_id`, `migrateModel_comp`, `opCat_isValid`, `opCat_involutive`, `migrate_plusM_recovers_intPlusMonoid`, `migrate_timesM_recovers_intTimesMonoid`, `migrate_opMonoid_recovers_mulOpposite`, `migrate_catToPreorder_recovers_preorderCat`, `migrate_opCat_recovers_opposite` |
| §4.3 (`main.tex:1064-1086`): Pushouts of inclusion spans & `ThModule` | `GAT.rename`, `CompatibleSpan`, `unionPushout`, `unionPushout_wellFormed`, `unionPushout_universal`, `moduleSpan_compatible`, `thModuleBase_wellFormed`, `thModule_wellFormed`, `thModule_includes_components` |
| §5.1 (`main.tex:1089-1115`): Lexical scope tags & hygienic substitution | `ScopeBinding`, `Scope`, `ScopedIdent`, `ScopeContext`, `ScopedExpr`, `instHasSubstitutionScopedExpr`, `lookupIdent_renameDisplay`, `lookupIdent_resolveName`, `hygienicSubst_preserves_lookup`, `dynamicLookup_captured_vs_scopeTag_hygienic` |

## Upstream Declarations Reused

- **Mathlib**: `CategoryTheory.SmallCategory`, `CategoryTheory.Equivalence`, `CategoryTheory.Over`,
  `CategoryTheory.Paths`, `CategoryTheory.Paths.lift`, `Quiver.Path`, `Preorder.smallCategory`,
  `CategoryTheory.Opposite`, `MulOpposite`, `ZMod`, `Fintype.card`.
- **Cslib**: `Cslib.HasSubstitution` (`Cslib.Foundations.Syntax.HasSubstitution`) instantiated for
  capture-avoiding substitution on scope-tagged expressions (`ScopedExpr`).
