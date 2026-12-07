# A short proof of the Frobenius property for generic fibrations (`arXiv:2402.04227`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A short proof of the Frobenius property for generic fibrations*
- **Author(s)**: Reid Barton
- **Copyright**: Copyright © 2024 Reid Barton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.04227 (`arXiv:2402.04227v2`); DOI: https://doi.org/10.1017/S0960129525000106; *Math. Struct. Comp. Sci.* 35 (2025) e20
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, lemmas, propositions, corollaries, examples, and mathematical counterexamples in `frob.tex` are formalized in Lean 4 strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or axiomatized external theorems.

- **Scope note on motivating / bibliographic remarks**: Section 1's historical survey (cartesian cubical sets in Awodey, Gambino–Sattler, and Hazratpour–Riehl) and the closing remark's pointer to Joyal and Lurie (`HTT` §4.1.2) on pushing forward right fibrations along left fibrations are background citations rather than claims proved in this paper. Every result proved in the paper—including the open-prism characterization of Kan fibrations, right properness and Frobenius for simplicial sets, and the left-fibration counterexample to the biased Frobenius property—is fully proved from first principles.

## Module Structure

### Paper Modules (`Papers.arxiv_2402_04227`)

- `Papers/arxiv_2402_04227.lean`: root re-export module for the paper formalization.
- `Papers/arxiv_2402_04227/Defs.lean`: Section 2 and `pt`-biased definitions:
  - Standing hypotheses `(H1)` (`PullbackPreservesFiniteColimits`), `(H2)` (`MorphismProperty.IsStableUnderBaseChange`), and `(H3)` (`InitialMorphismsIn`).
  - Proof that locally Cartesian closed categories satisfy `(H1)` (`pullbackPreservesFiniteColimits_of_isLocallyCartesianClosed`), and a witness in `Type u` showing `(H1)`–`(H3)` do not require cofibrations to be monomorphisms (`nonMonoCofibration_witness`).
  - Right-product finite-colimit and initial-object preservation under `(H1)` (`preservesFiniteColimits_prodRight`, `isInitialProdOfIsInitial`).
  - Generic trivial cofibrations `gtcMap c i` (`c ⊗_i δ`), `generatingTrivialCofibrations`, `genericFibrations`, `IsGenericFibration`, and `genericTrivialCofibrations`.
  - Graph lemma (`graphIsoGtcMap`, `graph_iso_generatingTrivialCofibration`, `mono_graph`), pullback-square lemma (`isPullback_gtcSquare`, `cof_prod_map_id`), and `pt`-biased pushout-products (`biasedPushoutProduct`, `biasedFibrations`).
- `Papers/arxiv_2402_04227/Frobenius.lean`: Section 3:
  - Pullback of a generating trivial cofibration along a generic fibration is a retract of a generating trivial cofibration (`pullback_gtc_is_retract_of_gtc`, `pullback_gtc_mem_genericTrivialCofibrations`).
  - Three-way slice-lifting TFAE characterization (`isGenericFibration_tfae`) and pullback stability of generating trivial cofibrations into generic trivial cofibrations (`pullback_generatingTrivialCofibration_mem_genericTrivialCofibrations`).
  - Main Frobenius corollary (`pushforward_obj_isGenericFibration`, `pushforward_isGenericFibration`, `pushforward_isGenericFibration_of_exponentiable`, `frobenius_of_isLocallyCartesianClosed`) and pullback preservation of all generic trivial cofibrations (`pullback_genericTrivialCofibration_of_isPullback`, `pullback_genericTrivialCofibration_mem_genericTrivialCofibrations`).
- `Papers/arxiv_2402_04227/SimplicialSets.lean`: simplicial-set instantiation and biased counterexample:
  - Verification of `(H1)`–`(H3)` on `(SSet.{u}, MorphismProperty.monomorphisms SSet.{u})`.
  - Proof via explicit poset retractions (`retractArrow_horn_pushoutProduct_ptZero`, `retractArrow_horn_pushoutProduct_ptOne`) and left properness of the Kan–Quillen model structure that open prism inclusions generate Kan fibrations (`openPrisms_rlp_eq_fibrations`), every generating trivial cofibration is anodyne (`anodyneExtensions_gtcMap_of_mono`), and generic fibrations in `SSet.{u}` coincide with Kan fibrations (`genericFibrations_sset_eq_fibrations`).
  - Right properness (`sset_isRightProper`) and the Frobenius property for Kan fibrations (`sset_frobenius_property`, `sset_frobenius_property_rightAdjoint`).
  - Equivalence between `0`-biased fibrations and Joyal's left fibrations (`biasedFibrations_sset_ptZero_eq_leftFibrations`) together with the counterexample (`biased_frobenius_counterexample`) showing `ptEndpoint 1` is a left fibration whose pullback of `ptEndpoint 0` is empty and along which pushing forward `⊥ ⟶ Δ[0]` fails to remain a left fibration.
  - Joint non-vacuity witness (`sset_joint_frobenius_witness`) on `nerve (SingleObj (Multiplicative (ULift.{u} ℤ)))`.

### Supporting General Library Modules (`PaperLib/`)

- `PaperLib/CategoryTheory/LocallyCartesianClosed/Presheaf.lean`: slice pushforward and local Cartesian closure for presheaf / functor-to-types categories `D ⥤ Type (max w v u)` and `SSet.{u}`, together with universal colimits and finite-colimit preservation of `Over.pullback`.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped `lake build` and `lake build 'PaperLib.CategoryTheory.LocallyCartesianClosed.Presheaf'`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`.

## Formalization Notes

Formalized source: Reid Barton, *"A short proof of the Frobenius property for generic fibrations"*, `arXiv:2402.04227` (`DOI: 10.1017/S0960129525000106`, *Math. Struct. Comp. Sci.* 35 (2025) e20).
