# On the Protection Against Noise for Measurement-Based Quantum Computation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Valentin Vankov Iliev
- **Paper**: [`arXiv:2412.11903v2`](https://arxiv.org/abs/2412.11903)
- **Lean Module Root**: `Papers.arxiv_2412_11903` (`Papers/arxiv_2412_11903`)
- **Axioms**: Verified exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Source & Attribution

- **Source Paper**: Valentin Vankov Iliev, *"On the Protection Against Noise for Measurement-Based Quantum Computation"*, `arXiv:2412.11903` (`v1`), <https://arxiv.org/abs/2412.11903>.
- **Original License**: Original paper copyright (c) 2024 the author(s), licensed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)), provided without warranties (see <https://creativecommons.org/licenses/by/4.0/legalcode>); see also `SOURCE_LICENSE.txt`.
- **Adaptation Notice**: Mathematical definitions, statements, and proofs from `arXiv:2412.11903v2` were translated and formalized in Lean 4; no endorsement by the original author is implied.

## Scope

This formalization covers the complete mathematical content of `arXiv:2412.11903v2` (Sections 1–4, including Proposition 2.1.1, Theorem 2.1.2, Theorem 2.2.1, Section 3's Boltzmann–Shannon entropy and informational independence criteria, and Subsections 4.1–4.3 and Remark 4.2.1 on the coordinate planes $x = 0$, $y = 0$, and $z = 0$). All definitions and theorems are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℂ (ZMod 2)`, `EuclideanSpace ℂ (ZMod 2 × ZMod 2)`, `Matrix (ZMod 2) (ZMod 2) ℂ`, `TauCeti.pauli`, `QuantumInformation.IsNormalizedState`, `PMF`, `Real.binEntropy`, `InformationTheory.pmfShannonEntropyReal`, `InformationTheory.mutualInfo`, and `ProbabilityTheory.IndepFun`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section 1 (Subsections 1.1–1.2) | [`Basic.lean`](Papers/arxiv_2412_11903/Basic.lean) | `spinEigenvalue`, `trigIdx`, `trigProd`, `SingleQubit`, `TwoQubit`, `basisKet`, `prodKet`, `prodBasisKet`, `bipartiteOp`, `pauli1`, `pauli2`, `pauli3`, `hadamardMat`, `bellState` |
| Section 1.1 & Section 2 | [`Operators.lean`](Papers/arxiv_2412_11903/Operators.lean) | `IsTracelessHermitian`, `tracelessHermitianFromVec`, `IsUnitSphereTracelessHermitian`, `blochGate`, `blochEigenket`, `blochEigenspace` |
| Section 2 | [`BipartiteFrame.lean`](Papers/arxiv_2412_11903/BipartiteFrame.lean) | `prodEigenket`, `inner_prodEigenket`, `sum_norm_inner_prodEigenket_sq`, `bipartiteLeftGate`, `bipartiteRightGate`, `commute_bipartiteLeftGate_bipartiteRightGate` |
| Section 2.1 (Prop. 2.1.1, Thm. 2.1.2) & Section 2.2 (Thm. 2.2.1) | [`Probabilities.lean`](Papers/arxiv_2412_11903/Probabilities.lean) | `jointOutcomeProb`, `jointOutcomePMF`, `obsARV`, `obsBRV`, `leftMarginalProb`, `rightMarginalProb`, `jointOutcomeProb_symm_iff_marginals_eq`, `jointOutcomeProb_bellState`, `bellState_leftMarginalProb_eq_half`, `jointOutcomeProb_bellState_zero_zero_eq_first`, `jointOutcomeProb_bellState_zero_zero_eq_second`, `jointOutcomeProb_bellState_zero_one_eq_first`, `jointOutcomeProb_bellState_zero_one_eq_second` |
| Section 3 (*The Noise*) | [`Noise.lean`](Papers/arxiv_2412_11903/Noise.lean) | `boltzmannShannonEntropy`, `boltzmannShannonEntropy_eq_binEntropy_add_log_two`, `pmfShannonEntropyReal_jointOutcomePMF_bellState`, `crosstalkInfo`, `toReal_mutualInfo_jointOutcomePMF_bellState`, `degreeOfDependence`, `IsInformationallyIndependent`, `isInformationallyIndependent_iff_indepFun`, `isInformationallyIndependent_iff_mutualInfo_eq_zero`, `isInformationallyIndependent_iff_trig_first`, `isInformationallyIndependent_iff_trig_second` |
| Section 4 (Subsections 4.1–4.3 & Remark 4.2.1) | [`CoordinatePlanes.lean`](Papers/arxiv_2412_11903/CoordinatePlanes.lean) | `planeXZeroGate`, `isInformationallyIndependent_planeXZero_iff`, `planeYZeroGate`, `isInformationallyIndependent_planeYZero_iff`, `isInformationallyIndependent_planeYZero_singlet_iff`, `planeZZeroGate`, `isInformationallyIndependent_planeZZero_iff`, `isInformationallyIndependent_pauli3_pauli1`, `isInformationallyIndependent_pauli3_pauli2`, `isInformationallyIndependent_pauli1_pauli2` |
