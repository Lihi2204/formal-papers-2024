# Formalization of *On a Rice theorem for dynamical properties of SFTs on groups* (`arXiv:2401.10347`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicanor Carrasco-Vargas, *On a Rice theorem for dynamical properties of SFTs on groups* (`arXiv:2401.10347`). Every compiled definition, lemma, proposition, theorem, corollary, and example in `main.tex` (lines 1–404 to `\end{document}`) is formalized inside `namespace Papers.arxiv_2401_10347` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *On a Rice theorem for dynamical properties of SFTs on groups*
- **Author(s)**: Nicanor Carrasco-Vargas
- **Copyright**: Copyright © 2025 Nicanor Carrasco-Vargas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10347 (`arXiv:2401.10347v3`); DOI: https://doi.org/10.1007/s00013-025-02125-x; Archiv der Mathematik (Rank #192)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiom profile**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Shared symbolic dynamics & computability infrastructure**:
  - `PaperLib.Dynamics.SymbolicDynamics.FactorEntropy`: product subshifts (`MulSubshift.prod`) and disjoint-union subshifts (`MulSubshift.sum`), SFT closure (`IsOfFiniteType.prod`, `IsOfFiniteType.sum`), monotonicity of amenable topological entropy under factor maps (`topEntropy_le_of_isFactorMap`) and injective morphisms (`topEntropy_le_of_injective_isMorphism`), conjugacy invariance (`MulSubshiftEquiv.topEntropy_eq`), and union/product lower bounds (`topEntropy_le_sum_{left,right}`, `topEntropy_le_prod_{left,right}`).
  - `PaperLib.Dynamics.SymbolicDynamics.CompletePositiveEntropy`: positive open-cover entropy (`HasPositiveCoverEntropy`), topologically complete positive entropy (`MulSubshift.HasTCPE`) across compact Hausdorff topological `G`-factors, universe and conjugacy invariance (`hasTCPE_iff_univ`, `MulSubshiftEquiv.hasTCPE_iff`), full-shift TCPE over countable amenable groups (`hasTCPE_top`), failure of TCPE for `constBoolSubshift` factors and `⊥`, and the bridge to symbolic factor entropy (`HasTCPE.pos_topEntropy_of_isFactorMap`).
  - Canonical upstream carriers `MulSubshift`, `Pattern`, `mulSlidingBlockCode`, `MulSubshift.IsSofic`, `constBoolSubshift`, `Group.IsSymmetricGeneratingSet`, `TauCeti.HasFoelnerSets`, `ComputablePred`, `ManyOneReducible`, and `Computability.cauchyRepReal`.

## Module Map

| Module | Source Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2401_10347.lean` | Sections 2–6 | Top-level aggregator re-exporting all submodules |
| `Papers/arxiv_2401_10347/Presentations.lean` | §2 (`126–141`) | `Alphabet`, `evalWord`, `PatternPresentation`, `SFTPresentation`, `Primcodable` encodings |
| `Papers/arxiv_2401_10347/Subshifts.lean` | §2 (`126–151`) | `SFTPresentation.toSubshift`, `IsSFT`, `dominoProblem`, `HasUndecidableDominoProblem`, `IsDynamicalProperty`, `DecidableOnPresentations` |
| `Papers/arxiv_2401_10347/Operations.lean` | §3 (`156–204`) | `HasFixedPoint`, `decidableOnPresentations_hasFixedPoint`, `SFTPresentation.prodPresentation`, `SFTPresentation.sumPresentation` |
| `Papers/arxiv_2401_10347/BergerRice.lean` | §3 (`212–266`) | `IsBergerProperty`, `IsNonemptyBergerProperty`, `PreservedBySFTFactors`, `PreservedBySFTExtensions`, `not_decidableOnPresentations_of_isBergerProperty`, `not_decidableOnPresentations_of_preservedByFactors_of_bot`, `not_decidableOnPresentations_of_preservedByExtensions_of_not_bot` |
| `Papers/arxiv_2401_10347/Examples.lean` | §3.1 (`256–300`) | `fixedPointFreeSFT`, `HasDenseOrbit`, `IsMinimalSubshift`, `HasNoProperNonemptySubsystem`, `HasStronglyAperiodicConfig`, `MulSubshift.HasTCPE`, `AreConjugate`, `IsFactorOf`, `EmbedsInto` |
| `Papers/arxiv_2401_10347/Invariants.lean` | §4 (`301–338`) | `IsDynamicalInvariant`, `IsComputableRealFromPresentations`, `IsComputableRealFromPresentationsOn`, `isComputableRealFromPresentationsOn_iff_cauchyRepReal`, `eq_of_isComputableRealFromPresentations`, `eq_of_isComputableRealFromPresentationsOn`, `not_isComputableRealFromPresentations_topEntropy`, `not_isNontrivialOnSFTs_or_not_decidableOnPresentations_{le,lt,ge,gt}` |
| `Papers/arxiv_2401_10347/Sofic.lean` | §5 (`339–382`) | `LocalFunctionPresentation`, `SoficPresentation`, `SoficPresentation.toSubshift_isSofic`, `SoficPresentation.exists_soficPresentation_equiv`, `not_decidableOnSoficPresentations_of_nontrivial` |
| `Papers/arxiv_2401_10347/Remarks.lean` | §6 (`298, 384–399`) | `HasEmbeddingFrom`, `decidableOnPresentations_hasEmbeddingFrom_of_finite`, `not_isBergerProperty_hasEmbeddingFrom_of_finite`, `patternLanguage`, `DecidableContainsSet`, `decidableContainsSet_iff_computablePred_patternLanguage` |

## Formalization Notes

None.

## Verification

Verified on frozen `HEAD` under Lean `v4.36.0` (`module` system) via scoped builds, linters, and module-system checks:

```bash
lake build PaperLib.Dynamics.SymbolicDynamics.FactorEntropy PaperLib.Dynamics.SymbolicDynamics.CompletePositiveEntropy
lake exe runLinter --no-build PaperLib.Dynamics.SymbolicDynamics.FactorEntropy PaperLib.Dynamics.SymbolicDynamics.CompletePositiveEntropy
lake env .lake/build/bin/module-system 'Papers.arxiv_2401_10347' PaperLib.Dynamics.SymbolicDynamics.FactorEntropy PaperLib.Dynamics.SymbolicDynamics.CompletePositiveEntropy
```
