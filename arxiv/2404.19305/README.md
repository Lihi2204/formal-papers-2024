# Formalization of `arXiv:2404.19305v3` (*Species of structure and physical dimensions*)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Species of structure and physical dimensions*
- **Author(s)**: Heinz-Jürgen Schmidt
- **Copyright**: Copyright © 2025 Heinz-Jürgen Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.19305 (`arXiv:2404.19305v3`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `SSPDRevision.tex` (`arXiv:2404.19305v3`, 2337 lines) together with figures `FIGOHM.eps`, `PIG.eps`, and `FIGG.eps`.
- **Namespace**: Every declaration is placed inside `namespace Papers.arxiv_2404_19305` with `0` `sorry`s.

## Formalization Notes

- **Positive-range right distributivity (`SSPDRevision.tex:1909`, `arXiv:2404.19305v3`)**: The printed equation `(\lambda + \mu) \cdot p = \lambda \cdot p + \mu \cdot q` introduces a free variable `q` on the right-hand side instead of `p`, whereas lines 1932 and 2004 of `SSPDRevision.tex` apply the intended single-argument identity `(\lambda + \mu) \cdot p = \lambda \cdot p + \mu \cdot p`. Read with universal quantification over `p` and `q`, the printed equation fails on `PosReal` (`Papers.arxiv_2404_19305.literal_ax6_false_on_posReal`) and is inconsistent on any nonempty carrier satisfying additive commutativity, scalar associativity, and unit faithfulness (`Papers.arxiv_2404_19305.literal_ax6_inconsistent`). The axiomatic class `Papers.arxiv_2404_19305.PositiveRange` uses the intended identity (`Papers.arxiv_2404_19305.PositiveRange.add_smul_pos`), under which the shortening rule (`Papers.arxiv_2404_19305.posRange_add_right_cancel`) and embedding theorem (`Papers.arxiv_2404_19305.prop_positiveRange_embedding`) hold.

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
| :--- | :--- | :--- |
| [`OhmTheory.lean`](Papers/arxiv_2404_19305/OhmTheory.lean) | Sec. 2 (`sec:Ohm`), Fig. `FIGOHM` | Monotone linear maps, `(I →ₗ[ℝ] U) ≃ₗ[ℝ] U ⊗[ℝ] Dual ℝ I`, `OhmTheory` (`Axiom1`, `Axiom2`), bijective `resistanceMap`, `ohmUnit`, and `canonicalOhmTheory` |
| [`ScalarQuantities.lean`](Papers/arxiv_2404_19305/ScalarQuantities.lean) | Sec. 3.1 (`sec:SQ`) | `IsOneDimOrderedSpace`, `IsOneDimPosRay`, `rayRatio`, `dualPos`, `dualInv`, `cancelSingle`, `tensorPos`, and `sqrtQuantity` |
| [`TensorPowers.lean`](Papers/arxiv_2404_19305/TensorPowers.lean) | Sec. 3.1 (`sec:SQ`) | `intTensorPow`, zero/one/inverse equivalences, `zpowQuantity`, `intPowPos`, and basis-independent cancellation `cancelPow` |
| [`DerivedQuantities.lean`](Papers/arxiv_2404_19305/DerivedQuantities.lean) | Sec. 3.1 (`sec:SQ`) | `derivedRange`, `derivedPos`, `derivedMonomial`, `derivedZeroEquiv`, `derivedMul`, `derivedInv`, `derivedZPow`, `derivedFinProd`, and `derivedParamEquiv` |
| [`AffineQuot.lean`](Papers/arxiv_2404_19305/AffineQuot.lean) | Sec. 3.2 (`sec:BPT`) | Quotient affine space `AffineQuot` (`A ⧸ W`), canonical `AddTorsor`, and `factorAffineQuot` |
| [`BuckinghamPi.lean`](Papers/arxiv_2404_19305/BuckinghamPi.lean) | Sec. 3.2 (`sec:BPT`), Fig. `PIG`, App. A (`sec:Pi`) | `DilationGroup`, `RPlus`, `QPlus`, `PiPlus`, integer kernel basis, `(ker A)ᗮ = range Aᵀ`, Lemma 1 (`lemma_psi_factor_bij`), and Theorem 1 (`buckingham_pi_theorem`) |
| [`PendulumExample.lean`](Papers/arxiv_2404_19305/PendulumExample.lean) | Sec. 3.2 (`sec:BPT`), App. A (`sec:Pi`) | Small-amplitude and finite-amplitude plane pendulum models (via `TauCeti.Real.legendreK`) and zero-amplitude convergence `tendsto_pendulum_exact_zero` |
| [`VectorQuantities.lean`](Papers/arxiv_2404_19305/VectorQuantities.lean) | Sec. 3.3 (`sec:VQ`) | `DimEuclideanSpace` (`d = 3`, `d = 1`), `tensorScalar`, `dimNorm`, `dimlessInner`, `direction`, and equal-length orthogonal basis expansions |
| [`SpeciesOfStructure.lean`](Papers/arxiv_2404_19305/SpeciesOfStructure.lean) | Sec. 4 (`sec:SSGA`, `sec:SSPT`) | `EchelonScheme`, `SpeciesOfStructure`, topological and strict-order examples, `AutGroup`, categoricity isomorphism, `ohmSpecies` (`ΣO`), Proposition 1 (`prop_species_dilationInvariant`), and Ohm instantiation |
| [`NewtonianGravity.lean`](Papers/arxiv_2404_19305/NewtonianGravity.lean) | Sec. 5.1 (`sec:NGGA`) | Origin-independent `affineTopology`, two time orientations, `velocity` sign flip and `accelerationOf` orientation invariance, `gravAcc`, `SatisfiesGravAxiom` (`AxTN`), `circularTwoBodyOrbit`, and uniqueness of `Γ` |
| [`GravitySymmetries.lean`](Papers/arxiv_2404_19305/GravitySymmetries.lean) | Sec. 5.2 (`sec:NGIA`), Fig. `FIGG` | `eom1_iff_eom2`, `N = 2` nonvanishing force, `eomnorm`, and spatial/temporal Euclidean symmetries |
| [`GravityDilations.lean`](Papers/arxiv_2404_19305/GravityDilations.lean) | Sec. 5.2 (`sec:NGIA`) | `(λ, τ, μ)` dilation isomorphisms, `similarity_automorphism_iff_lineinv`, `kepler_third_law_similarity`, and `pure_mass_dilation_not_automorphism` |
| [`GravityScheme.lean`](Papers/arxiv_2404_19305/GravityScheme.lean) | Sec. 5.1–5.3 | Echelon scheme `gravityScheme`, `encodeGravExp`, `transportGravExp`, and `IsGravityStructure` |
| [`GravitySpecies.lean`](Papers/arxiv_2404_19305/GravitySpecies.lean) | Sec. 5.1–5.3 | Bourbaki species `ΣN` (`gravitySpecies`), `isGravityStructure_transportable`, `spaceIsometryEquiv`/`timeIsometryEquiv`, and `gravStructure` |
| [`GravitySpeciesAut.lean`](Papers/arxiv_2404_19305/GravitySpeciesAut.lean) | Sec. 5.2–5.3 | Euclidean and similarity automorphisms in `AutGroup` of `ΣN`, `pureDilationEquiv` vs. `AutGroup`, pure mass dilation exclusion, and `encodeGravExp` domain faithfulness |
| [`Interpretations.lean`](Papers/arxiv_2404_19305/Interpretations.lean) | Sec. 6 (`sec:AP`) | `ObservationalReport`, `FramedReport` (`ℱ ∧ ℬ`), `IsConsistentWith`, `leibniz_consistent_iff`, `active_consistent_iff`, `passive_consistent_iff`, non-automorphism counterexample, `mass_doubling_example`, and exclusive mass scaling vs. escape velocity in `TN` |
| [`GravityInterpretations.lean`](Papers/arxiv_2404_19305/GravityInterpretations.lean) | Sec. 6 (`sec:AP`) | Section 6 bridge onto `gravitySpecies` (`ΣN`): framed mass-doubling, Leibniz exclusive mass scaling `(1, 1, μ)`, and active mass-scaling inconsistency (`¬ IsConsistentWith`) |
| [`PositiveRanges.lean`](Papers/arxiv_2404_19305/PositiveRanges.lean) | App. B (`sec:ACP`) | `PositiveRange` axioms, `literal_ax6_false_on_posReal`, `literal_ax6_inconsistent`, intrinsic order, `posRange_add_right_cancel`, `GrothendieckDiff`, and `prop_positiveRange_embedding` |
| [`RationalPowers.lean`](Papers/arxiv_2404_19305/RationalPowers.lean) | App. C (`sec:RE`) | `HomogeneousPos`, `SignedHomogeneous`, `RatPower`, `hatUnit`, `ratPowerCancelIso`, `ratPowerDualCancelIso`, and `q = 1/2` compatibility with `sqrtQuantity` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2404_19305'
```
