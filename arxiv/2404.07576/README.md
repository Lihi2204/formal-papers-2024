# GAN-based iterative motion estimation in HASTE MRI (`arXiv:2404.07576v1`)

`sorry`-free Lean 4 (`v4.36.0`) formalization of the mathematical models, operators,
algorithms, loss functionals, and theoretical properties in Mathias S. Feinler and
Bernadette N. Hahn, *GAN-based iterative motion estimation in HASTE MRI*
(`arXiv:2404.07576v1`, `templateArxiv.tex`).

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2404_07576.lean`](Papers/arxiv_2404_07576/)
  (`'Papers.arxiv_2404_07576'`, all declarations in `namespace Papers.arxiv_2404_07576`).
- Upstream foundations reused:
  - `PaperLib.Analysis.Fourier.RectangularDFT` (`ZMod.dft2D` and discrete Plancherel identity
    `ZMod.sum_norm_dft2D_sq_eq`).
  - `TauCeti.Analysis.Fourier.{Continuous,ChangeOfVariables}` and
    `Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform` (continuous 2D Fourier transform
    and linear change of variables).
- All mathematical definitions, operators, algorithms, loss functionals, and theoretical claims
  from Sections 2, 3, and 5 of `arXiv:2404.07576v1` are formalized and proved under standard
  Lean axioms. Empirical runtime tables and image reconstruction metrics in Section 4 (Tables 1–2
  and Figures 4–6) are experimental benchmarks outside formal theorem scope.

| Module | Source section (`templateArxiv.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`ForwardModel.lean`](Papers/arxiv_2404_07576/ForwardModel.lean) | Sections 2.1–2.3, 3.1 (`lines 125–189`, `eq:model`, `eq:HASTE`, `eq:reco`, `subsec:motest`) | `fovRect`, `warpImage`, `exists_warpImage_add_ne`, `batchelorForward`, `noisyBatchelorData`, `isotropicGaussianLogLikelihood_le_iff`, `discreteForward`, `discreteResidualSq`, `IsJointMotionReco`, `IsStaticMotionReco`, `hasteTime`, `hasteMask`, `hasteMask_mul_eq_zero_of_ne`, `discreteHasteMask`, `hasteStaticReplicant`, `discreteResidualSq_hasteStaticReplicant`, `exists_hasteStaticReplicant_zero_residual_ne_ref`, `partialStaticReco`, `shotPartialReco`, `warpImage_rot90CLE_fourierInv_stripe_ne`, `exists_warpImage_uRot90_shotPartialReco_ne`, `tendsto_shotPartialReco`, `tendsto_batchelorForward_of_eLpNorm_tendsto_zero` |
| [`PiecewiseDeformation.lean`](Papers/arxiv_2404_07576/PiecewiseDeformation.lean) | Sections 3.3–3.4 (`lines 213–281`, `subsec:subsection_deformation_model`) | `pwlKnotIndex`, `pwlKnotFrac`, `pwlKnotTime`, `pwlTemporalField`, `pwlTemporalField_pwlKnotTime`, `continuous_pwlTemporalField`, `exists_warpImage_convex_ne`, `approxTemporalWarp`, `approxBatchelorForward`, `norm_approxBatchelorForward_sub_batchelorForward_le`, `bilinearShift2D`, `bilinearShift2D_half_comp_neg_half`, `exists_bilinearShift_half_comp_ne`, `sincShift2D`, `sincShift2D_neg_comp`, `sum_norm_sincShift2D_sq_eq`, `applyPatchSincShift2D_seven_neg_comp` |
| [`SyntheticMotion.lean`](Papers/arxiv_2404_07576/SyntheticMotion.lean) | Sections 3.6.1–3.6.2 (`lines 372–404`, `1007–1017`, `sec:def_brain_MRI`, `sec:def_abdominal_MRI`) | `fBar`, `abs_fBar_le_one`, `MotionCurveParams`, `fTimeDep`, `fTimeDep_zero`, `abs_fTimeDep_le_two`, `BrainMotionParams`, `IsValidBrainParams`, `rotMatrix2D`, `brainRigidTransform`, `brainRigidWarp`, `brainRigidWarp_zero`, `warpImage_brainRigidTransformInv_brainRigidWarp`, `measurePreserving_brainRigidTransform`, `vecDivergence2D`, `scalarGradient2D`, `vecLaplacian2D`, `navierCauchyOp`, `cauchyStrain2D`, `navierCauchyEnergyDensity`, `SatisfiesFreeSlipBC`, `abdominalDeformation`, `abdominalDeformation_zero`, `navierCauchyOp_quasistatic_scale`, `satisfiesFreeSlipBC_quasistatic_scale` |
| [`GanAndCascade.lean`](Papers/arxiv_2404_07576/GanAndCascade.lean) | Sections 3.2, 3.5, 3.5.1, 5 (`lines 192–212`, `289–369`, `1225–1231`, `subsec:gan`, `alg:iterGAN`) | `binaryCrossEntropy`, `classicalGanPointLoss`, `classicalGanPointLoss_le_neg_two_log_two`, `motionWeightKappa`, `motionWeightKappa_zero`, `motionWeightKappa_self`, `motionWeightKappa_antitone`, `weightedGanAdversarialLoss`, `condGanL2Penalty`, `ganIdentityPenalty`, `totalMotionGanLoss`, `discreteForwardAdjoint`, `imgInner_discreteForwardAdjoint_eq_kspaceInner`, `cgSense`, `cgSense_fixed_of_exact`, `iterGANStep`, `iterGAN`, `iterGANFrom_fixed_of_steady_state`, `meanDeformationField`, `normalizedDeformation`, `normalizedDeformation_comp_equiv`, `normalizedDeformation_self_eq_id`, `refIndepMotionLoss`, `inverseFieldFunctional`, `unsupervisedMotionLoss` |

## Source & Attribution

- **Title**: *GAN-based iterative motion estimation in HASTE MRI*
- **Author(s)**: Mathias S. Feinler, Bernadette N. Hahn
- **Copyright**: Copyright © 2024 Mathias S. Feinler, Bernadette N. Hahn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07576 (`arXiv:2404.07576v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2404_07576'
lake exe axioms --module 'Papers.arxiv_2404_07576'
```
