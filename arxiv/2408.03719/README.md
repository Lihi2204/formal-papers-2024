# Formalization of *Two Bijections on NBC Subsets* (`arXiv:2408.03719v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Two Bijections on NBC Subsets*
- **Author(s)**: Houshan Fu, Baoren Peng, Suijie Wang, Jinxing Yang
- **Copyright**: Copyright © 2024 Houshan Fu, Baoren Peng, Suijie Wang, Jinxing Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.03719 (`arXiv:2408.03719v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0). The Lean 4 formalization code and documentation in this package are licensed under Apache-2.0, while the underlying source paper remains licensed under CC BY 4.0.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, lemmas, theorems, remarks, and worked examples in `main.tex` (`arXiv:2408.03719v2`, submitted 2024-08-07). All declarations are placed inside `namespace Papers.arxiv_2408_03719` and proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization builds directly on canonical shared definitions for matroids, flats, broken circuits/NBC subsets, oriented matroids (`Matroid.Orientation`, `OrientedMatroid.SignedMatroid`, `OrientedMatroid.vectorSignedMatroid`), real hyperplane arrangements (`HyperplaneArrangement.AffineHyperplane`, `HyperplaneArrangement.Region`, `HyperplaneArrangement.coneForm`), and the Motzkin/Gordan theorem of the alternative (`Module.Dual.exists_forall_lt_zero_and_le_zero_iff`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2408_03719.lean`](Papers/arxiv_2408_03719/) | Root module exporting all eight submodules. |
| [`Defs.lean`](Papers/arxiv_2408_03719/Defs.lean) | Signed-matroid / orientation bridges, acyclicity, minor commutativity (`delete_contract_circuits_comm`), maximal-element broken circuits and NBC subsets (`IsBrokenCircuitMax`, `IsNBCMax`, `nbcSubsets`), Oxley Exercise 8 (`isLoopless_contract_iff_isFlat`), and ordered ground-set prefixes (`orderElem`, `orderPrefix`). |
| [`OrientedMatroidNBC.lean`](Papers/arxiv_2408_03719/OrientedMatroidNBC.lean) | Section 2: contraction acyclicity criterion (Proposition 2.2), pairings `PairingDomain`, step bijection `psiStep` and explicit inverse `psiStepInv` (Remark 2.6), Lemmas 2.3–2.5, and Theorem 1.1. |
| [`ExampleOrientedMatroid.lean`](Papers/arxiv_2408_03719/ExampleOrientedMatroid.lean) | Section 2.2 worked $U_{2,4}$ example (Example 2.1: `exampleVecOM`, `exampleOrient`), enumeration of all 8 acyclic reorientations and 8 NBC subsets, and the 8-row `psiStep` trace. |
| [`LinearArrangementBasics.lean`](Papers/arxiv_2408_03719/LinearArrangementBasics.lean) | Section 3.1 vector-matroid setup (`linearArrSM`, `linearArrOM`), geometric circuits and NBC subsets (Equation (3.1)), minor compatibility (`linearArr_minor_circuits_eq`), and the Gordan/Motzkin region–acyclic bijection (`regionEquivAcyclic`, Equation (3.2)). |
| [`LinearArrangementNBC.lean`](Papers/arxiv_2408_03719/LinearArrangementNBC.lean) | Sections 3.1–3.2 pairings `LinearPairingDomain`, step map `linearPhiStep` (Equation (3.3)), identification `tauMap` / `tauEquiv`, commutative square `tauMap_linearPhiStep`, and the linear case of Theorem 1.2 (`linearRegionEquivNBC`). |
| [`AffineArrangementBasics.lean`](Papers/arxiv_2408_03719/AffineArrangementBasics.lean) | Sections 1 and 3.3 affine hyperplane arrangements, contracted regions (`AffContractRegion`), coning `coneIdx`/`coneFun`/`embedOne`/`posCone`, affine circuits and affine NBC subsets, and coning region bijections. |
| [`AffineArrangementNBC.lean`](Papers/arxiv_2408_03719/AffineArrangementNBC.lean) | Section 3.3 coning bijection (`affineRegionEquivNBCByConing`), direct affine step map `affPhiStep` and inverse `affPhiStepInv` (Remark 3.1), `affRegionEquivNBC`, Theorem 3.2, and Theorem 1.2. |
| [`ExampleAffineArrangement.lean`](Papers/arxiv_2408_03719/ExampleAffineArrangement.lean) | Section 3.3 worked 4-line arrangement in $\mathbb{R}^2$ (Example 3.3: `exampleAffArr`), all 10 affine NBC subsets and 10 regions, the 4-step trace on the yellow region `exampleRegionYellow`, and evaluations matching Figure 1. |

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2408_03719.*`) |
|:--- |:--- |
| Section 1, Theorem 1.1 (citing Las Vergnas 1980, Theorem 3.1) | `acyclicReorientationsEquivNBC`, `card_acyclicReorientations_eq_card_nbcSubsets`, `ncard_acyclicReorientations_eq_ncard_nbcSubsets`, `card_acyclicReorientationsSM_eq_nbcSubsets` |
| Section 1, Theorem 1.2 (citing Zaslavsky 1975; Orlik–Terao 1992) | `affRegionEquivNBC`, `card_affineRegion_eq_card_affineNBC`, `regionCount_affineArrFinset_eq_ncard_affineNBC`, `setAffineRegionEquivNBC`, `card_region_eq_card_affineNBC`, `regionCount_eq_ncard_affineNBC` |
| Section 2.1, Minor commutativity (citing Björner et al. 1999, Prop. 3.3.3) | `delete_contract_circuits_comm`, `isAcyclic_delete_contract_comm` |
| Section 2.2, Pairing $\mathscr{N}_k$ and bijection $\psi_k$ (Equation (2.1)) | `PairingDomain`, `psiStep`, `psiStepEquiv`, `psiPrefixEquiv` |
| Section 2.2, Example 2.1 (worked $U_{2,4}$ example) | `exampleVecOM`, `exampleOrient_circuits`, `acyclicReorientations_exampleOrient`, `nbcSubsets_example`, `psiStep_trace_*`, `acyclicReorientationsEquivNBC_example_*` |
| Section 2.2, Proposition 2.2 | `acyclic_of_contract_singleton`, `acyclic_of_contract_singleton_of_not_isLoop` |
| Section 2.3, Lemma 2.3 (well-definedness of $\psi_k$) | `psiStep_mem` |
| Section 2.3, Lemma 2.4 (injectivity of $\psi_k$) | `psiStep_injOn` |
| Section 2.3, Lemma 2.5 & Remark 2.6 (surjectivity and $\psi_k^{-1}$) | `psiStepInv`, `psiStepInv_mem_and_rightInv`, `psiStep_surjOn`, `psiStepInv_psiStep` |
| Section 2.3, Oxley (2011, p. 105, Exercise 8) (loopless contractions and flats) | `isLoopless_contract_iff_isFlat`, `isLoopless_delete_contract_iff_isFlat` |
| Section 3.1, Equations (3.1) and (3.2), minor compatibility | `isLinearCircuit_iff_isCircuit`, `isLinearNBC_iff`, `linearArr_minor_circuits_eq`, `exists_point_sign_iff_isAcyclic`, `regionEquivAcyclic` |
| Section 3.1–3.2, Pairings $\mathscr{B}_k$, $\phi_k$ (Equation (3.3)), and $\tau_k \circ \phi_k = \psi_k \circ \tau_{k-1}$ | `LinearPairingDomain`, `linearPhiStep`, `tauMap`, `tauEquiv`, `linearPhiStep_mem_and_tauMap_comm`, `tauMap_linearPhiStep`, `linearPhiStepEquiv`, `linearRegionEquivNBC`, `card_linearRegion_eq_card_nbcSubsets` |
| Section 3.3, Coning $c\mathcal{A}$, affine circuits/NBC, and regions | `coneIdx`, `coneFun`, `embedOne`, `posCone`, `IsAffineCircuit`, `isAffineCircuit_iff_cone_isCircuit`, `isAffineNBC_iff_cone_insert_top_isNBCMax`, `affContractRegionEquivPosCone`, `affineRegionEquivConeRegion` |
| Section 3.3, Coning bijection & direct affine step $\phi_k$, Remark 3.1 ($\phi_k^{-1}$) | `affineRegionEquivNBCByConing`, `AffPairingDomain`, `affPhiStep`, `affPhiStepInv`, `affPhiStepEquiv`, `affRegionEquivNBC`, `affRegionEquivNBC_eq_byConing` |
| Section 3.3, Theorem 3.2 (citing Fu–Wang–Yang 2024, Theorem 4.2) | `card_affineRegion_eq_sum_affContractRegion`, `fintypeCard_affineRegion_eq_sum_affContractRegion`, `regionCount_affineArrFinset_eq_sum_affContractRegion`, `card_region_eq_sum_affContractRegion`, `fintypeCard_region_eq_sum_affContractRegion`, `regionCount_eq_sum_affContractRegion` |
| Section 3.3, Example 3.3 & Figure 1 (worked 4-line arrangement) | `exampleAffArr`, `exampleAffArrFinset`, `isAffineCircuit_example_iff`, `affineNBCSubsets_example`, `card_region_exampleAffArr`, `affPhiStep_trace_yellow`, `affRegionEquivNBC_example_*` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2408_03719
lake exe axioms --module Papers.arxiv_2408_03719
```
