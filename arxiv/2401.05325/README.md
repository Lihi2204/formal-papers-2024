# Categorical Aspects of Congruence Distributivity (`arXiv:2401.05325v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Hoefnagel and Diana Rodelo, *Categorical aspects of congruence distributivity* (`arXiv:2401.05325v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Source version: `arXiv:2401.05325v1` (*Categorical aspects of congruence distributivity*, Michael Hoefnagel and Diana Rodelo).

None.

## Source & Attribution

- **Title**: *Categorical aspects of congruence distributivity*
- **Author(s)**: Michael Hoefnagel, Diana Rodelo
- **Copyright**: Copyright © 2024 Michael Hoefnagel, Diana Rodelo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05325 (`arXiv:2401.05325v1`); *Theory and Applications of Categories*, DOI `10.70930/tac/ugrides5` (https://doi.org/10.70930/tac/ugrides5)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All paper-specific declarations live in `namespace Papers.arxiv_2401_05325` and are re-exported by `Papers/arxiv_2401_05325.lean`.

### Shared Internal-Relation Prerequisites (`PaperLib`)
- `PaperLib/CategoryTheory/RegularCategory/InternalRelation/Basic.lean` — internal binary relations (`Relates`, `diagRel`, `opRel`, `pullbackRel`, `kerPairRel`), internal equivalence relations (`EqRel`), and Barr-exact equivalence-relation/quotient order isomorphisms.
- `PaperLib/CategoryTheory/RegularCategory/InternalRelation/Composition.lean` — regular-epimorphism permanence, relational composition (`relComp`) with the Carboni–Kelly–Pedicchio generalized-element formula, Freyd's modular laws (`relComp_inf_le`, `inf_relComp_le`), functor-category regularity, regular functor transport (`Functor.mapRel`, `EqRel.map`), and jointly conservative order reflection.
- `PaperLib/CategoryTheory/RegularCategory/InternalRelation/Permutability.lean` — alternating relational compositions (`altRelComp`), $n$-permutable / Mal'tsev / Goursat categories, equivalence-relation join lattices, Gumm categories, the Goursat-to-Gumm theorem, `GrpCat` permutability, and finite-set counterexamples in `Type u`.

### Paper Modules (`Papers/arxiv_2401_05325/`)
- `Papers/arxiv_2401_05325/TrapezoidAndFactorPermutable.lean` — binary joins of internal equivalence relations (`HasEqRelJoins`), equivalence-distributive categories (`IsEquivDistributive`), the categorical trapezoid lemma (`IsTrapezoidCategory`, `isTrapezoidCategory_iff_rel`), implication from equivalence distributivity to the trapezoid property (`IsEquivDistributive.isTrapezoidCategory`), relational permutation consequences via Freyd's modular law (`IsTrapezoidCategory.relComp_le_comm_of_le`, `IsTrapezoidCategory.relComp_comm_of_le`), product projections (`IsProductProjection`), factor permutability (`IsFactorPermutable`, `IsTrapezoidCategory.isFactorPermutable`), and non-degenerate witnesses on `(Type u)ᵒᵖ` and `ModuleCat ℤ`.
- `Papers/arxiv_2401_05325/JonssonCharacterization.lean` — Jónsson regular categories of order $n$ (`IsJonssonCategory`), order monotonicity (`IsJonssonCategory.mono`), the auxiliary quaternary and ternary relations $W$ and $D$ (`jonssonQuaternaryRel`, `jonssonTernaryRel`), the reflexive-relation characterization for all $n \ge 1$ (`IsJonssonCategory.inf_relComp_le_of_isReflRel`, `isJonssonCategory_iff_reflRel`), order-$0$ collapse, unconditional failure in `Type u`, and order-$1$ inhabitation on `(Type u)ᵒᵖ`.
- `Papers/arxiv_2401_05325/PermutabilityAndGumm.lean` — equivalence-relation joins and iterated distributivity in $n$-permutable Jónsson categories (`inf_altRelComp_le_eqRelJoin_of_isPermutable_of_exists_isJonsson`), equivalence between equivalence distributivity and Jónsson order $n - 1$ for $n$-permutable categories with Mal'tsev ($n = 2$) and Goursat ($n = 3$) specializations (`isEquivDistributive_iff_isJonssonCategory_of_isPermutable`), implication from Jónsson categories to the trapezoid property, Gumm's shifting lemma, and factor permutability (`IsJonssonCategory.isTrapezoidCategory`, `IsJonssonCategory.isGummCategory`, `IsJonssonCategory.isFactorPermutable`), and non-Jónsson Gumm counterexamples (`ModuleCat ℤ` and `GrpCat`).
- `Papers/arxiv_2401_05325/FactorRelations.lean` — factor relations and complementary factor relations (`IsFactorRel`, `AreComplementaryFactorRels`), the Jónsson factor-relation intersection formula (`factorRel_relComp_inf_of_exists_isJonssonCategory`), uniqueness of complements, Barr-exact recognition of complementary factor relations, the Boolean algebra of factor relations (`FactorRel.booleanAlgebra`) in Barr-exact Jónsson categories, and a 4-element Boolean algebra witness on `Opposite.op (ULift Bool)` in `(Type u)ᵒᵖ`.
- `Papers/arxiv_2401_05325/JonssonStability.lean` — reflection of the Jónsson property along jointly conservative families of regular functors (`IsJonssonCategory.of_forall_regular_functor`), equivalence invariance (`isJonssonCategory_iff_of_equivalence`), stability of order-$n$ Jónsson categories under functor categories `D ⥤ C` (`IsJonssonCategory.functorCategory`), coslice categories `Under X` (`IsJonssonCategory.under`), slice categories `Over X` (`IsJonssonCategory.over`), and categories of points `PtCat X` (`ptCat_regular`, `IsJonssonCategory.ptCat`), together with joint non-degenerate witnesses on `(Type u)ᵒᵖ`.

## Scope

- Every definition, lemma, proposition, theorem, corollary, and stability claim in the compiled paper `main.tex` is formalized directly on canonical `CategoryTheory` regular-category and subobject carriers.
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no external axioms or additional hypotheses are introduced.
- Subsection 3.2's literature survey bullet lists of varietal and non-varietal examples (e.g., lattices, Heyting algebras, topological von Neumann regular rings, implication algebras) are descriptive citations to external papers rather than proved theorems in this paper; concrete categorical models (`(Type u)ᵒᵖ`, `Type u`, `ModuleCat ℤ`, `GrpCat`) and all stability constructions ($\mathbb{C}^{\mathbb{D}}$, $X/\mathbb{C}$, $\mathbb{C}/X$, $\mathsf{Pt}_X(\mathbb{C})$) are formally proved and instantiated.
