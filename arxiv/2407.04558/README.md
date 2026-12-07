# Convex Roofs Witnessing Kirkwood-Dirac Nonpositivity (`arXiv:2407.04558v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christopher Langrenez, Stephan De Bièvre, and David R. M. Arvidsson-Shukur, *"Convex roofs witnessing Kirkwood-Dirac nonpositivity"* (`arXiv:2407.04558v1`, published in *J. Phys. A: Math. Theor.* **58** (2025) 215301).

## Source & Attribution

- **Title**: *Convex roofs witnessing Kirkwood-Dirac nonpositivity*
- **Author(s)**: Christopher Langrenez, Stephan De Bièvre, David R. M. Arvidsson-Shukur
- **Copyright**: Copyright © 2024 Christopher Langrenez, Stephan De Bièvre, David R. M. Arvidsson-Shukur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.04558 (`arXiv:2407.04558v1`); DOI: https://doi.org/10.1088/1751-8121/add58f; 2025 J. Phys. A: Math. Theor. 58 215301
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace isolation**: All paper-specific definitions and theorems live inside `namespace Papers.arxiv_2407_04558`.
- **Formalization notes**: `None.` (see `## Formalization Notes`). Note that nontrivial Hilbert-space statements for the DFT characterization (`completelyIncompatible_dft_iff_prime`, `Matrix.allMinorsNeZero_dftMatrix_iff`) and generic unitary bases (`simpleGeom_generic_unitary`) explicitly carry the `2 ≤ d` dimension guard excluding degenerate `d = 0` and trivial `d = 1` spaces.

## Module Map

### Paper Modules (`Papers/arxiv-2407.04558`)

- `Papers/arxiv_2407_04558.lean` — Umbrella module re-exporting all five paper modules (`Papers.arxiv_2407_04558`).
- `Papers/arxiv_2407_04558/Defs.lean` — Kirkwood–Dirac distribution (`kdDist`), marginal identities, informational completeness (`kdDist_injective_of_minOverlap_pos`), KD-positivity sets on `H →ₗ[ℂ] H` and `Matrix.HermFrobenius ι`, total KD nonpositivity (`totalKDNonpositivity`), support uncertainties (`supportUncertaintyOp`, `supportUncertaintyVec`), and convex roof constructions (`supportUncertaintyRoof`, `totalKDNonpositivityRoof`).
- `Papers/arxiv_2407_04558/Geometry.lean` — Simple-geometry criteria (`thm:simplegeom`: `d = 2`, prime DFT, generic unitary matrices for `2 ≤ d`) and complete incompatibility (`s:coinc`: noncommutativity of basis subspace projectors, `d ≤ 3` equivalence with `0 < minOverlap`, `d = 4` DFT counterexample, Haar-probability-`1` genericity, and DFT primality criterion).
- `Papers/arxiv_2407_04558/SupportUncertainty.lean` — Pure-state support uncertainty inequalities (`eq:KDplusnab`, `eq:nabcomplinc`), naive mixed support-uncertainty failure on the polytope and its intrinsic interior (`lem:uncsuppfail`), lower semicontinuity, Carathéodory optimal pure-state attainment, mixed convex roof bounds (`thm:Gen1`), generic unitary witness property, and exact convex hull of minimizers (`lem:CR2` specialization).
- `Papers/arxiv_2407_04558/NonpositivityRoof.lean` — Total KD nonpositivity convex roof witness theorem (`eq:NCroof1`), strict separation on `kdPositiveSet a b \ convexHull ℝ (pureKDPositiveSet a b)`, and comparison with bipartite entanglement of formation (`entanglementOfFormation`, `vonNeumannEntropyRoof`, maximally mixed separation).
- `Papers/arxiv_2407_04558/SpinOneCounterexample.lean` — Spin-1 (`d = 3`) counterexample (`App:spin1`): exact classification of all 15 pure minimal-uncertainty states and 9 pure KD-positive states, witness operator `spinOneFStar`, counterexample family `spinOneRho`, strict set inclusions (`eq:sharpincl`), and refutation of `\label{eq:question2}` (`spinOne_counterexample_question2`).

### Supporting General Theory (`PaperLib/`)

- `PaperLib/Analysis/Convex/ConvexRoof.lean` — General convex roof (convex envelope of a function on extreme points) on compact convex subsets of finite-dimensional spaces: infimum representation, Carathéodory attainment (`lem:CR3`, `lem:CR2`), greatest convex extension (`prop:CR1`), minimizer-set convex-hull characterization, and unit-disk sharpness example (`eq:sexample`).
- `PaperLib/Analysis/Matrix/DensityMatrixExtreme.lean` — Geometry of `Matrix.HermFrobenius` density matrices: compactness, convexity, extreme points (`extremePoints_densityStateSet`), rank-1 characterization via Frobenius norm/purity, and bridge to `QuantumInformation.IsDensityOperator`.
- `PaperLib/LinearAlgebra/Matrix/ChebotarevMinor.lean` — Predicate `Matrix.AllMinorsNeZero` and Chebotarev's theorem for DFT matrices: `allMinorsNeZero_dftMatrix_iff` (`2 ≤ d → ((dftMatrix d).AllMinorsNeZero ↔ d.Prime)`) via the Frenkel–Tao polynomial argument.
- `PaperLib/Analysis/Matrix/UnitaryZeroLocus.lean` — Cayley–Fubini theorem for real multivariate polynomials on `Matrix.unitaryGroup n ℂ` and openness, density, and Haar-probability-`1` genericity of `AllMinorsNeZero`.

## Formalized Results

| Source section / label | Key Lean declarations (`Papers.arxiv_2407_04558` / `PaperLib`) |
|:--- |:--- |
| Section 1 (`eq:KDGV1`, `eq:Qmarginals`, `eq:acalbcal`, `eq:inclusions`, `eq:N`, `eq:Nfaithful`) | `kdDist`, `sum_kdDist_right`, `sum_kdDist_left`, `sum_sum_kdDist_eq_trace`, `kdDist_injective_of_minOverlap_pos`, `IsKDPositive`, `kdPositiveSet`, `pureKDPositiveSet`, `convexHull_basisProj_subset_convexHull_pureKDPositiveSet_subset_kdPositiveSet`, `one_le_totalKDNonpositivity`, `totalKDNonpositivity_eq_one_iff`, `convexOn_totalKDNonpositivity` |
| Section 2.1 (`eq:Extegal`, `thm:simplegeom`) | `mem_convexHull_basisProj_of_mem_span_of_isKDPositive`, `simpleGeom_of_kdPositiveSet_subset_span`, `simpleGeom_of_card_eq_two`, `simpleGeom_of_prime_dft`, `simpleGeom_generic_unitary` |
| Section 2.2 (`s:coinc`) | `CompletelyIncompatible`, `not_commute_basisSubspaceProj_of_completelyIncompatible`, `completelyIncompatible_iff_minOverlap_pos_of_card_le_three`, `exists_minOverlap_pos_not_completelyIncompatible_finFour`, `isOpen_dense_haarProb_one_completelyIncompatible`, `completelyIncompatible_dft_iff_prime` |
| Section 2.3 (`s:suppuncpure`, `eq:naetnb`, `eq:nab`, `eq:KDplusnab`, `eq:nabcomplinc`) | `supportUncertaintyOp`, `supportUncertaintyVec`, `supportUncertaintyVec_le_card_add_one_of_pureKDPositive`, `card_add_one_le_supportUncertaintyVec_of_completelyIncompatible`, `supportUncertaintyVec_eq_card_add_one_of_completelyIncompatible_of_pureKDPositive` |
| Section 3 (`s:suppuncmixed`, `lem:uncsuppfail`, `def:Ext1`, `thm:Gen1`) | `maximallyMixed_supportUncertaintyOp_eq_two_mul_card`, `supportUncertaintyOp_eq_two_mul_card_of_pos_mix`, `mem_intrinsicInterior_convProjHerm_iff`, `supportUncertaintyOp_eq_two_mul_card_of_mem_intrinsicInterior`, `supportUncertaintyRoof`, `exists_optimal_pureComb_supportUncertaintyRoof`, `supportUncertaintyRoof_le_card_add_one_of_mem_conv_pureKDPositiveSet`, `card_add_one_le_supportUncertaintyRoof_of_completelyIncompatible`, `generic_unitary_kdPositiveSet_supportUncertaintyRoof_le`, `minimizers_supportUncertaintyRoof_eq_convexHull` |
| Section 4 (`s:NCroof`, `eq:NCroof1`) | `totalKDNonpositivityRoof`, `totalKDNonpositivity_le_roof`, `convexOn_totalKDNonpositivityRoof`, `totalKDNonpositivityRoof_eq_one_iff`, `totalKDNonpositivity_lt_roof_of_mem_sdiff`, `entanglementOfFormation`, `entanglementOfFormation_le_reducedEntropyLeft`, `vonNeumannEntropyRoof_eq_zero`, `maximallyMixed_bipartite_entanglement_separation` |
| Appendix A (`s:convexroofs`, `lem:CR3`, `prop:CR1`, `eq:sexample`, `lem:CR2`) | `Convex.convexEnvelopeOf_eq_sInf_convexComb`, `Convex.isGreatest_convexExtension_extremePoints`, `Convex.exists_optimal_convexComb_convexEnvelopeOf`, `Convex.minimizers_convexEnvelopeOf_eq_convexHull`, `Convex.convexEnvelopeOf_unitDisk_step_eq_zero_iff`, `Convex.unitDisk_zeroGap_closed_minimizers_ne_convexHull` |
| Appendix B (`App:spin1`, `eq:sharpincl`, `eq:question2`, `eq:Fstar`, `eq:conv`) | `completelyIncompatible_spinOne`, `spinOne_minimal_pure_states_eq`, `spinOne_pureKDPositiveSet_eq`, `isKDPositive_spinOneFStar`, `trace_spinOneFStar_mul_le_half_of_minimizer`, `charpoly_spinOneRhoMat`, `spinOneRho_mem_kdPositiveSet`, `spinOne_counterexample_question2`, `spinOne_strict_inclusions` |
