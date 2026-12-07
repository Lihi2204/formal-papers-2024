# Equivariant Graph Neural Operator for Modeling 3D Dynamics (`arXiv:2401.11037v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, equivariance theorems, physical dynamics
solution operator, and universal approximation proposition in *"Equivariant Graph Neural Operator
for Modeling 3D Dynamics"* (`arXiv:2401.11037v2`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or conditional conjecture
hypotheses.

## Formalization Notes

- **Title**: *Equivariant Graph Neural Operator for Modeling 3D Dynamics*
- **Authors**: Minkai Xu, Jiaqi Han, Aaron Lou, Jean Kossaifi, Arvind Ramanathan, Kamyar Azizzadenesheli, Jure Leskovec, Stefano Ermon, Anima Anandkumar
- **Source Version**: `arXiv:2401.11037v2`

None.

## Source & Attribution

- **Title**: *Equivariant Graph Neural Operator for Modeling 3D Dynamics*
- **Author(s)**: Minkai Xu, Jiaqi Han, Aaron Lou, Jean Kossaifi, Arvind Ramanathan, Kamyar Azizzadenesheli, Jure Leskovec, Stefano Ermon, Anima Anandkumar
- **Copyright**: Copyright © 2024 Minkai Xu, Jiaqi Han, Aaron Lou, Jean Kossaifi, Arvind Ramanathan, Kamyar Azizzadenesheli, Jure Leskovec, Stefano Ermon, Anima Anandkumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11037 (`arXiv:2401.11037v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all mathematical definitions, constructions, intermediate lemmas, propositions, and theorems in Sections 3--4 and Appendix A of `arXiv:2401.11037v2` (`icml2024.tex`), together with the evaluation metrics (`F-MSE`, `A-MSE`), temporal discretization grids (`EGNO-U`, `EGNO-L`), and sinusoidal positional time embeddings in Section 5.1 and Appendix B.2. Empirical benchmark training runs and dataset simulation tables in Section 5 and Appendices B--C are numerical experiments outside theorem-proving scope.

## Module Map

- `Papers/arxiv_2401_11037.lean`: Top-level public umbrella module re-exporting all formalized modules in `namespace Papers.arxiv_2401_11037`.
- `Papers/arxiv_2401_11037/Defs.lean`:
  - Canonical 3D Euclidean carriers (`Vec3`, `Vec3C`), `SO(3)` (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`), geometric graph states (`GeomGraph`, `PhaseGeomGraph`, `FreqGeomGraph`), and `SO(3)` / `SE(3)` actions (`rotVec3`, `rotVec3C`, `rotGeomGraph`, `rotTrajectory`, `se3PhaseGraph`).
  - Truncated discrete Fourier and inverse discrete Fourier transforms (`truncDFT`, `truncInvDFT`, `IsBandLimitedDFT`, `geomDFT`, `geomInvDFT`) built on `ZMod.dft`.
  - Block-diagonal spectral kernel multiplication (`TemporalKernelParams`, `mulFreqH`, `mulFreqZ`, `blockDiagFreqMul`, `temporalKernel`), norm-gated directional activation (`gatedVecAct`, `temporalActivation`), and temporal Fourier convolution layer (`temporalConvLayer`).
  - Center-of-mass translation normalization (`centerOfMass`, `zeroCoMPhase`, `comTemporalConvLayer`), spatial `SE(3)`-equivariant layer interface (`IsSE3EquivariantLayer`), EGNO block (`egnoPhaseBlock`), sinusoidal time embeddings (`sinusoidalTimeEmb`), temporal grids (`uniformGridStep`, `tailGridStep`), and `finalMSE` / `averageMSE`.
- `Papers/arxiv_2401_11037/Equivariance.lean`:
  - **Lemma A.2**: `SO(3)`-equivariance of forward and inverse discrete Fourier transforms (`dft_rotVec3C`, `truncDFT_rotVec3C`, `geomDFT_rotTrajectory`, `isBandLimitedDFT_rotVec3C`, `truncInvDFT_rotVec3C_of_categorical`, `truncInvDFT_rotVec3C`, `geomInvDFT_rotFreqGeomGraph`).
  - **Theorem 4.1**: `SO(3)`-equivariance of the Fourier-space temporal convolution layer (`temporalConvLayer_rotTrajectory`, `temporalConvLayer_rotTrajectory_eq`), intermediate spectral/activation equivariance lemmas, and a concrete `SO(3)` counterexample (`not_forall_coordwiseVecAct_rotVec3`) showing un-gated coordinatewise ReLU on 3D vectors breaks rotational equivariance.
  - **Section 4.3**: Full `SE(3)`-equivariance of center-of-mass-normalized temporal convolutions (`comTemporalConvLayer_se3Equivariant`), single and multi-block EGNO architectures (`egnoPhaseBlock_se3Equivariant`, `egnoPhaseStack_se3Equivariant`), concrete pairwise Euclidean distance-weighted EGNN message-passing instantiation (`egnnMessagePassingLayer_isSE3Equivariant`, `exists_nontrivial_se3Equivariant_egnnLayer`), and `SE(3)`-invariance of `finalMSE` and `averageMSE`.
- `Papers/arxiv_2401_11037/Universality.lean`:
  - **Section 4.1**: Newtonian multi-body physical dynamics drift (`newtonianDrift`), exact trajectory solution operator `F^†` (`dynamicsSolutionOp`) constructed via `ODE.nonautFlow`, initial condition, kinematic and momentum differential equations, Grönwall trajectory uniqueness (`eq_dynamicsSolutionOp_of_hasDerivWithinAt`), and joint continuity in initial graph structure and time (`continuousOn_dynamicsSolutionOp_carrier`).
  - **Section 3.3 & Proposition A.1**: Continuous-time Fourier integral operators (`FourierIntegralKernel`, `fourierKernelEval`) on `AddCircle T`, `L`-layer Fourier Neural Operators (`FNOLayer`, `FNOArch`, `fnoEval`, `fnoPredictGraph`), universal approximation of `dynamicsSolutionOp` on compact initial-structure ensembles over `[0, ΔT]` (`exists_fno_approx_dynamicsSolutionOp`), continuous-time integral and discretized trajectory training loss corollaries (`exists_fno_trajectoryIntegralLoss_lt`, `exists_fno_discretizedLoss_and_averageMSE_lt`), and a concrete 3D multi-body harmonic pair-interaction instantiation (`exists_fno_sigmoid_approx_harmonicPairDynamics`).
