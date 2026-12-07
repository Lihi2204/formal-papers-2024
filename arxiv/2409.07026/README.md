# Wakamatsu Tilting Subcategories and Weak Support $\tau$-Tilting Subcategories in Recollements

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yongduo Wang, Hongyang Luo, Yu-Zhe Liu, Jian He, and Dejun Wu,
*Wakamatsu tilting subcategories and weak support tau-tilting subcategories in recollements*
(`arXiv:2409.07026`, 2025-10-05).

## Formalization Notes

None.

### Formalization Notes

- Standing hypotheses from Section 2 (such as subcategories being closed under isomorphisms) and
  Section 3 (such as categories having enough projectives where $\mathrm{Ext}$ is defined via
  projective resolutions or where Asadollahi–Sadeghi–Treffinger's Theorem 5.7 applies) are
  recorded explicitly as typeclass arguments on the corresponding statements.
- In Section 4 (`Theorem 4.2`, `isWeakSupportTauTilting_inverseImage_iShriek_inf_jStar`), the
  result holds for arbitrary abelian categories equipped with `HasExt` without needing enough
  projectives or injectives.

## Source & Attribution

- **Title**: *Wakamatsu tilting subcategories and weak support tau-tilting subcategories in recollements*
- **Author(s)**: Yongduo Wang, Hongyang Luo, Yu-Zhe Liu, Jian He, Dejun Wu
- **Copyright**: Copyright © 2025 Yongduo Wang, Hongyang Luo, Yu-Zhe Liu, Jian He, Dejun Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07026 (`arXiv:2409.07026v2`); arXiv math.RT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in Sections 2–5 of `arXiv:2409.07026` are formalized in full categorical generality
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminaries)**: Abelian recollements, good recollements, localization short exact
  sequences, exact adjunction $\mathrm{Ext}^n$-equivalences, biproduct splittings, complex
  horseshoe lemmas, Wakamatsu tilting subcategories, weak support and support $\tau$-tilting
  subcategories, $\tau$-cotorsion torsion triples, and the Asadollahi–Sadeghi–Treffinger
  Theorem 5.7 bijection.
- **Section 3 (Gluing Wakamatsu tilting subcategories)**: Gluing theorem (`Theorem 3.2`),
  exact adjunction and adjoint-triple transfer lemmas (`Lemmas 3.3–3.5`), and converse gluing
  theorem (`Theorem 3.6`).
- **Section 4 (Gluing weak support $\tau$-tilting subcategories)**: Gluing theorem (`Theorem 4.2`),
  exact adjoint-triple transfer (`Lemma 4.3`), and converse gluing theorem (`Theorem 4.4`).
- **Section 5 (Applications)**: Gluing and adjoint-triple transfer of contravariantly finite
  subcategories (`Lemmas 5.1, 5.3`), gluing and converse gluing of support $\tau$-tilting
  subcategories (`Corollaries 5.2, 5.4`), and gluing and converse gluing of $\tau$-cotorsion
  torsion triples (`Propositions 5.7, 5.8`), together with concrete product-recollement
  instantiations over $\mathbb{Z}\text{-}\mathbf{Mod}$ and $\mathbb{Q}\text{-}\mathbf{Mod}$.
- **Omitted**: Section 6 (computational examples on a specific gentle path algebra using
  Butler–Ringel string/band classifications and Baur–Coelho-Simões surface dissections) is
  outside the scope of this formalization.

## Module Structure

| Source Section | Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2 (Recollements) | `PaperLib.CategoryTheory.Abelian.Recollement.Basic` | `Recollement`, `Recollement.IsGood`, `Recollement.shortExact_jShriek_iStar`, `Recollement.shortExact_iShriek_jStar` |
| Section 2 ($\mathrm{Ext}$ & Horseshoes) | `PaperLib.CategoryTheory.Abelian.Recollement.Ext` | `Recollement.extEquivIStar`, `Recollement.extEquivIShriek`, `Recollement.extEquivJShriek`, `Recollement.extEquivJLowerStar`, `Recollement.biprodJShriekIStarIso`, `Recollement.biprodIShriekJStarIso`, `horseshoe_complex_right`, `horseshoe_complex_left` |
| Sections 2, 4, 5 ($\tau$-Tilting & AST) | `PaperLib.CategoryTheory.Abelian.TauTilting` | `ObjectProperty.fac`, `IsWeakSupportTauTilting`, `IsSupportTauTilting`, `IsTauCotorsionTorsionTriple`, `tauCotorsionTorsionTripleEquivSupportTauTilting` |
| Section 3 (Wakamatsu Gluing) | `Papers.arxiv_2409_07026.WakamatsuGluing` | `isWakamatsuTiltingSubcategory_inverseImage_iShriek_inf_jStar`, `isWakamatsuTiltingSubcategory_inverseImage_iStar_inf_jStar`, `isPosExtSelfOrthogonal_strictMap_right_of_adjunction`, `isWakamatsuTiltingSubcategory_strictMap_right_of_adjunction`, `isWakamatsuTiltingSubcategory_strictMap_of_adjointTriple`, `isWakamatsuTiltingSubcategory_map_iShriek_and_jStar` |
| Section 4 (Weak Support $\tau$-Tilting) | `Papers.arxiv_2409_07026.TauTiltingGluing` | `isWeakSupportTauTilting_inverseImage_iShriek_inf_jStar`, `isWeakSupportTauTilting_map_of_adjointTriple_left`, `isWeakSupportTauTilting_map_of_adjointTriple_mid`, `isWeakSupportTauTilting_map_iStar_and_jStar` |
| Section 5 (Support $\tau$-Tilting & Triples) | `Papers.arxiv_2409_07026.TauCotorsionTriples` | `isContravariantlyFinite_inverseImage_iShriek_inf_jStar`, `isSupportTauTilting_inverseImage_iStar_inf_iShriek_inf_jStar`, `isContravariantlyFinite_map_of_adjointTriple_left`, `isContravariantlyFinite_map_of_adjointTriple_mid`, `isSupportTauTilting_map_iStar_and_jStar`, `isTauCotorsionTorsionTriple_glued`, `isTauCotorsionTorsionTriple_iStar_and_jStar` |
| Umbrella | `Papers.arxiv_2409_07026` | Re-exports all paper modules above |
