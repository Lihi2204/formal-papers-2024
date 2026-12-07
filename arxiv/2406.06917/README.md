# Monadic Ortholattices: Completions and Duality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of John Harding, Joseph McDonald, and Miguel Peinado, *Monadic ortholattices: completions and duality* (`arXiv:2406.06917v1`, `AUsample.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Monadic ortholattices: completions and duality*
- **Author(s)**: John Harding, Joseph McDonald, Miguel Peinado
- **Copyright**: Copyright © 2024 John Harding, Joseph McDonald, Miguel Peinado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06917 (`arXiv:2406.06917v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proposition, lemma, theorem, corollary, and counterexample in Sections 2–5 of `arXiv:2406.06917v1` is formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2406_06917`:

- **Entrypoint**: [Papers/arxiv_2406_06917.lean](Papers/arxiv_2406_06917/)
- **Formalization notes**: `## Formalization Notes` (none found)

## Section-to-Module Mapping

| Source Section | Module | Formalized Content |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | [Preliminaries.lean](Papers/arxiv_2406_06917/Preliminaries.lean) | Complete ortholattices & generalized De Morgan laws, `OrtholatticeHom`/`OrtholatticeIso`, `MonadicOrtholattice` (Def. 2.1), `MonadicBooleanAlgebra` bridge, `BenzeneBoolMOL`, `Orthoframe`, `MacLarenFrame`, `ProperFilter` / `GoldblattFrame` (Defs. 2.2–2.3), `BiorthClosed` (Def. 2.4), `macLarenEmb` & `goldblattEmb` (Prop. 2.5), `MonadicOrthoframe` (Def. 2.6), `BiorthClosed.instMonadicOrtholattice` (Prop. 2.7), `macLarenMonadicEmb` (Prop. 2.8) |
| Section 3, part 1 (MacNeille & OL Canonical Completions) | [Completions.lean](Papers/arxiv_2406_06917/Completions.lean) | `IsOrderPresOrRev`, `IsCoordMonotone`, `IsMacNeilleCompletion` & uniqueness, `macNeilleCompl`/`macNeilleQuant`, closure of monadic ortholattices under MacNeille completions via `MacLarenFrame` (Prop. 3.1), `IsCanonicalCompletion` & uniqueness (Def. 3.2), `closedElements`, `sigmaCompl`/`sigmaQuant`, canonical extension of an ortholattice via `ProperFilter` (Prop. 3.3), `not_surjective_goldblattEmb_set_nat` (Rem. 3.4) |
| Section 3, part 2 (Monadic Canonical Completions) | [MonadicCompletions.lean](Papers/arxiv_2406_06917/MonadicCompletions.lean) | `ProperFilter.instMonadicOrthoframe`, `goldblattMonadicEmb`, canonical extension & variety closure for monadic ortholattices (Prop. 3.5), equivalence-relation Goldblatt frame `GoldblattEquivFrame` (Def. 3.6), $R = {\uparrow}S$ (`goldblattRel_eq_upsetCompEquivRel`, Lem. 3.7), `goldblattEquivBiorthClosedIso` & `goldblattEquivMonadicEmb` (Prop. 3.8) |
| Section 4 (Orthospaces) | [Orthospaces.lean](Papers/arxiv_2406_06917/Orthospaces.lean) | `Orthospace` & Stone-space properties (Def. 4.1), `ClopenBiorthClosed`, order recovery (Lem. 4.2), `OrthospacePrime` equivalence (Prop. 4.3), `OSMap`/`OSIso` (Def. 4.4), `ProperFilter.instOrthospace`, `goldblattClopenIso`, `osEvalMap`, `OLCat`, `OSCat`, `olUnitIso`, `osCounitNatTrans` (Prop. 4.5), `TwoPointDiscreteOS` counterexample (Ex. 4.6), `IsOrthoSober` (Def. 4.7), dual adjunction `olOSAdjunction` (Thm. 4.8), dual equivalence with `OSOSCat` |
| Section 5 (Monadic Orthospaces) | [MonadicOrthospaces.lean](Papers/arxiv_2406_06917/MonadicOrthospaces.lean) | `MonadicOrthospace` & `ClopenBiorthClosed.instMonadicOrtholattice` (Def. 5.1), `ProperFilter.instMonadicOrthospace` (Def. 5.2), `goldblattClopenMonadicIso` (Prop. 5.3), `MonadicOSMap`/`MonadicOSIso` (Def. 5.4), `osEvalMonadicMap` embedding (Prop. 5.5), `MonadicOLCat`/`MonadicOSCat` functoriality (Lems. 5.6–5.7), dual adjunction `mOLMOSAdjunction` (Thm. 5.8), dual equivalence with `MonadicOSOSCat` (Cor. 5.9), and `BenzeneBoolMOL` witness |
