# Hidden Activations Are Not Enough: A General Approach to Neural Network Predictions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Samuel Leblanc, Aiky Rasolomanana, and Marco Armenta,
*Hidden Activations Are Not Enough: A General Approach to Neural Network Predictions*
([arXiv:2409.13163v1](https://arxiv.org/abs/2409.13163), version `arXiv:2409.13163v1`).

## Formalization Notes

Source: Samuel Leblanc, Aiky Rasolomanana, Marco Armenta, *Hidden Activations Are Not Enough: A General Approach to Neural Network Predictions*, `arXiv:2409.13163v1` (`main.tex`).

None.

## Source & Attribution

- **Title**: *Hidden Activations Are Not Enough: A General Approach to Neural Network Predictions*
- **Author(s)**: Samuel Leblanc, Aiky Rasolomanana, Marco Armenta
- **Copyright**: Copyright © 2024 Samuel Leblanc, Aiky Rasolomanana, Marco Armenta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.13163 (`arXiv:2409.13163v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all mathematical definitions, intermediate lemmas, and theoretical
results of Sections 3–4 and Appendix B of `arXiv:2409.13163v1` (Theorems 3.1, 3.2, 4.1, 4.2,
4.3, 4.4, 4.5, and the Corollary of Theorem 4.13 of Armenta–Jodoin), together with a concrete
multi-layer ReLU MLP instantiation demonstrating Dinh et al. positive-scale isomorphism invariance
with diverging hidden activations, joint intended-domain non-vacuity, and sharpness of the
nonzero hidden pre-activation domain hypothesis `ValidInput`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero external axiomatized theorems and zero open-conjecture hypotheses. The empirical
experiments, grid searches, and adversarial-attack benchmarks in Sections 5–7 and Appendices A and C
(Algorithm 1, MNIST/FashionMNIST training runs, and empirical tables/figures) are outside the
mathematical theorem scope.

## Canonical Upstream Carriers Used

- Quivers, directed paths, path categories, and categorical isomorphisms: `Quiver`, `Quiver.Path`,
  `CategoryTheory.Paths`, `CategoryTheory.Iso` (`Mathlib`).
- Acyclic quivers, source/sink vertices, finiteness of paths, and quiver representations:
  `TauCeti.Quiver.IsAcyclic`, `TauCeti.Quiver.IsSource`, `TauCeti.Quiver.IsSink`,
  `TauCeti.finite_paths_of_isAcyclic`, `TauCeti.QuiverRep` (`TauCeti`), plus `TauCeti.RepSpace`,
  `TauCeti.GaugeGroup`, `TauCeti.RepSpace.toQuiverRep`, and `TauCeti.RepSpace.evalPath`
  (`PaperLib.RepresentationTheory.Quiver.RepresentationSpace`).
- Matrix spaces, vectorization, operator norms, `PiLp` norms, convexity, Lebesgue measure, and
  scalar ReLU activation: `Matrix`, `Matrix.vec`, `Matrix.Norms.Operator`, `PiLp`, `WithLp.toLp`,
  `Convex`, `MeasureTheory.volume`, `MeasureTheory.Measure.addHaar_submodule` (`Mathlib`),
  `TauCeti.volume_preserving_matrixVecMeasurableEquiv` (`TauCeti`), and `Real.relu`
  (`PaperLib.Analysis.Approximation.BarronRidge`).

## Module Map

- [`Papers/arxiv_2409_13163.lean`](Papers/arxiv_2409_13163/) — Umbrella module re-exporting all six
  submodules.
- [`Defs.lean`](Papers/arxiv_2409_13163/Defs.lean) — Hidden-vertex predicate `IsHidden`, network quivers `NetworkQuiver`
  (built on `TauCeti.Quiver.IsAcyclic`, `TauCeti.Quiver.IsSource`, and `TauCeti.Quiver.IsSink`),
  thin real quiver representations `ThinQuiverRep`, neural networks `NeuralNetwork`, recursive
  `activation` / `preActivation` / `networkFunction`, `ValidInput`, `knowledgeMap`, `pathSum`,
  `contractMatrix`, `inducedMatrix`, `evalRepOnes`, `evalMatOnes`, `NeuralNetworkHom`,
  `NeuralNetworkIso`, `IsIsomorphic`, and `decisionRegion` / `undecidedRegion`.
- [`QuiverInvariance.lean`](Papers/arxiv_2409_13163/QuiverInvariance.lean) — Theorem 3.1 (`thm_netfunc`), path-contraction
  factorization (`networkFunction_eq_evalMatOnes_inducedMatrix`), Corollary of Theorem 4.13
  (`cor_iso_activation_preActivation`), Theorem 3.2 (`thm_networkFunction_eq_of_isIsomorphic`),
  Theorem 4.1 (`thm_inducedQuivReps`), and Theorem 4.2 (`thm_sameMatrices`).
- [`DecisionRegions.lean`](Papers/arxiv_2409_13163/DecisionRegions.lean) — Matrix-space partition
  (`undecidedRegion_union_iUnion_decisionRegion`), Theorem 4.3 (`thm_M_0Measure`) with `k = 0` and
  `d = 0` sharpness checks, and Theorem 4.4 (`thm_convex`).
- [`MatrixNorms.lean`](Papers/arxiv_2409_13163/MatrixNorms.lean) — Logit classification equivalence
  (`mem_decisionRegion_inducedMatrix_iff`) and isomorphism invariance, operator/vector norm bounds
  (`norm_evalMatOnes_le_linfty_opNorm`, `lpNorm_evalMatOnes_le_l1Norm_vec`), and Theorem 4.5
  (`thm_matrixNorm_infty`, `thm_matrixNorm_vec_one`, `thm_matrixNorm`).
- [`ReLUNetwork.lean`](Papers/arxiv_2409_13163/ReLUNetwork.lean) — Concrete 1-hidden-layer MLP quiver `MLPVertex`,
  `mlpNetworkQuiver`, general MLP constructor `mlpNetwork`, and closed-form feed-forward and
  induced-matrix entry formulas.
- [`ReLUWitness.lean`](Papers/arxiv_2409_13163/ReLUWitness.lean) — ReLU (`Real.relu`) positive-scale gauge isomorphism
  `rescaleReLUNetworkIso`, concrete 2-2-2 non-vacuity witness `sampleReLUNetwork_joint_nonvacuity`,
  and `ValidInput` sharpness counterexamples for Theorems 3.1 and 4.5.
- `## Formalization Notes` — Formalization notes record (`None.`).
