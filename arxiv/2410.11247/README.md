# A Unified Framework for Forward and Inverse Problems in Subsurface Imaging using Latent Space Translations (`arXiv:2410.11247v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, latent-space translation theory,
architectural specializations, and concrete benchmark instantiations from *"A Unified Framework for
Forward and Inverse Problems in Subsurface Imaging using Latent Space Translations"* (`ICLR 2025`,
`arXiv:2410.11247v3`).

## Formalization Notes

Formalization of *"A Unified Framework for Forward and Inverse Problems in Subsurface Imaging using
Latent Space Translations"* by Naveen Gupta, Medha Sawhney, Arka Daw, Youzuo Lin, and Anuj
Karpatne (`arXiv:2410.11247v3`, ICLR 2025).

None.

## Source & Attribution

- **Title**: *A Unified Framework for Forward and Inverse Problems in Subsurface Imaging using Latent Space Translations*
- **Author(s)**: Naveen Gupta, Medha Sawhney, Arka Daw, Youzuo Lin, Anuj Karpatne
- **Copyright**: Copyright © 2025 Naveen Gupta, Medha Sawhney, Arka Daw, Youzuo Lin, Anuj Karpatne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11247 (`arXiv:2410.11247v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized mathematical content**: All formal mathematical definitions, PDE operators and
  analytical solutions, encoder-decoder and latent-translation compositions, supervised and
  cycle-consistency risk functionals over joint probability measures, data normalization and
  unnormalization homeomorphisms, Appendix A forward and inverse latent-translation existence
  theorems and quantitative Lipschitz/risk bounds, architectural specializations (InversionNet,
  VelocityGAN, WaveformNet, Auto-Linear, Latent U-Net with residual skip connections and manifold
  regularization, and Invertible X-Net with bijective IU-Net coupling and cycle loss), and
  non-degenerate benchmark instantiations on OpenFWI Hilbert spaces are formalized in Lean 4.
- **Empirical experiments outside formal scope**: Large-scale GPU training runs, Adam/StepLR
  optimization trajectories, and empirical evaluation tables across OpenFWI, Marmousi, and
  Overthrust datasets are empirical computational experiments outside the formal mathematical
  claims.

## Module & Source Correspondence

| Module | Paper Section(s) | Key Formalized Content |
|:--- |:--- |:--- |
| [WaveEquation.lean](Papers/arxiv_2410_11247/WaveEquation.lean) | Section 1 (`Eq. 1`), Section 4.1, Appendix A & B (`Table 2`), Appendix D.3 (`Table 3`) | Continuous 2D+t subsurface acoustic wave operator (`acousticWaveOp`, `IsAcousticWaveSolution`), linearity and superposition, analytical plane-wave dispersion solution (`isAcousticWaveSolution_planeWave`), non-constant variable-velocity solution (`exists_variableVelocity_acousticWaveSolution`), and OpenFWI Euclidean Hilbert spaces `(1, 70, 70)`, `(5, 1000, 70)`, `(128, 70, 70)`, and `(512, 1, 1)` |
| [GfiFramework.lean](Papers/arxiv_2410_11247/GfiFramework.lean) | Section 3.1 (`Fig. 1`, `Eqs. 2–5`), Section 3.4 (`Eqs. 8–9`), Section 4.2, Appendix D.2 | Coupled `AutoencoderPair` and `LatentTranslationPair` (`forwardOp`, `inverseOp`), pointwise `squaredErrorLoss` and `absErrorLoss`, expected supervised/reconstruction/joint risks over joint measures `q`, `q`-a.e. zero-risk equivalences, triangle and quadratic risk decompositions, and `minMaxNormHomeomorph`, `standardScaleHomeomorph`, and `signedLogNormHomeomorph` |
| [LatentTranslationTheory.lean](Papers/arxiv_2410_11247/LatentTranslationTheory.lean) | Appendix A (`Lemmas 1–2`), Section 3.4 (`Eqs. 6–7`) | Canonical `inducedForwardLatent` and `inducedInverseLatent`, exact commutation and operator recovery under exact autoencoder reconstruction, existence of inverse latent translations for bijective forward operators, quantitative Lipschitz and metric approximation bounds, expected MAE risk bounds, and bijective/homeomorphic unification (`inducedLatentEquiv`, `inducedLatentHomeomorph`, `inducedLatentEquiv_unifies_gfi`) |
| [Architectures.lean](Papers/arxiv_2410_11247/Architectures.lean) | Section 3.2–3.4 (`Table 1`, `Fig. 2`, `Eqs. 6–9`), Section 5.1.2–5.1.3, Appendix C (`Fig. 9`), Appendix D.1 & D.3, Appendix F.2–F.3 | Bottleneck identity specializations (`inversionNetPair`, `velocityGANPair`, `waveformNetPair`), cross-dimensional linear isomorphism obstructions (`not_exists_linearEquiv_of_finrank_ne`), `AutoLinearBridge` with operator-norm Lipschitz stability, `skipResidualOp`, `unetSkipStage`, `LatentUNetBridge` manifold-regularized objectives, and `InvertibleXNetBridge` cycle-consistency identities, risk reductions, and distortion bounds |
| [Benchmarks.lean](Papers/arxiv_2410_11247/Benchmarks.lean) | Sections 1, 3.1–3.4, 4.1, 5.1.3, Appendix A–D & F.3 | Nonlinear multi-layer affine-coupling IU-Net homeomorphisms (`iuNetCouplingTwoLayer`, `openFwiCouplingHomeomorph`) with nonlinearity proofs, zero-padded dimension augmentation vs bottleneck projection (`liftedAutoencoderPair`, `subspaceAutoencoderPair`), normalized Invertible X-Net zero-risk vs identity-translation positive-risk separation over two-point probability measures, cross-dimensional Auto-Linear and Latent U-Net penalty benchmarks, and `gfi_end_to_end_subsurface_benchmark` |
| [arxiv-2410.11247.lean](Papers/arxiv_2410_11247/) | All sections (`arXiv:2410.11247v3`) | Top-level umbrella module re-exporting all five formalization modules |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2410_11247'
lake exe axioms --module 'Papers.arxiv_2410_11247'
```
