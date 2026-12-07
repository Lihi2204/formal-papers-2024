# Generalized Step-Chirp Sequences With Flexible Bandwidth

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions,
equations, propositions, theorems, and proofs in **Generalized Step-Chirp Sequences With Flexible
Bandwidth** (`arXiv:2404.16327v1`) by Cheng Du and Yi Jiang, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Generalized Step-Chirp Sequences With Flexible Bandwidth*
- **Author(s)**: Cheng Du, Yi Jiang
- **Copyright**: Copyright © 2024 Cheng Du, Yi Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.16327 (`arXiv:2404.16327v1`); DOI: https://doi.org/10.1109/ISIT57864.2024.10619148; 2024 IEEE International Symposium on Information Theory (ISIT), Athens, Greece, 2024, pp. 1788-1793
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, equations, propositions, and theorems from `arXiv:2404.16327v1`
(Sections I–IV) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2404_16327`, with zero custom axioms and zero
external megatheorems. Canonical upstream carriers from `Mathlib` and `PaperLib` are reused
directly:

- `InformationTheory.aperiodicAutoCorr`, `InformationTheory.sequenceEnergy`, and
  `InformationTheory.envelopePower` from
  `PaperLib.InformationTheory.ComplementaryCode.AperiodicCorrelation`
- `Real.sincPi` from `PaperLib.Analysis.BernsteinSpace.Basic`

Numerical simulation plots (Figs. 1–6, which are referenced by `\includegraphics` in `gsc.tex`
without bundled figure files in the arXiv source tarball) are not reproduced as raster graphics;
their underlying mathematical constructions, parameter configurations, phase-resolution ratios,
beam-coverage partitions, and discrete spectrum metrics (NRMSE and SLR) are formalized and proved.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Definitions across Sections I–IV | `Papers/arxiv_2404_16327/Defs.lean` | `omegaN`, `omegaNExp`, `RealModEq`, `IsModIco`, `modIco`, `IsConstantModulus`, `radiatedPower`, `dftCodeword`, `dftDirection`, `dftDirectionSet`, `isl`, `mowC`, `MowSequence`, `mowXi`, `mowSeq`, `stepFreq`, `stepChirpPhase`, `stepChirpSignal`, `samplePhase`, `stepChirpFourier`, `analogPassbandLow`, `analogPassbandHigh`, `gscZeta`, `gscSeq`, `gscOmega0`, `gscPassband`, `gscBeamDir`, `gscBeamCoverage`, `gcSeq`, `gscPhaseRes`, `gcPhaseRes`, `mowPhaseRes`, `nyquistGscPhaseRes`, `nyquistGscHalfIntPhaseRes`, `dftSpectrum`, `passbandNRMSE`, `stopbandLeakageRatio` |
| Section I & Section II-A: Notations and DFT Codebook-Based Beam Sweeping (Eqs. (1)–(3)) | `Papers/arxiv_2404_16327/Preliminaries.lean` | `omegaNExp_eq_of_realModEq`, `isModIco_iff_eq_modIco`, `isModIco_zero_iff`, `radiatedPower_eq_envelopePower`, `radiatedPower_add_two`, `radiatedPower_dftCodeword_self`, `radiatedPower_dftCodeword_of_even_sub`, `radiatedPower_dftCodeword_le`, `radiatedPower_dftCodeword_of_sin_ne_zero`, `tendsto_dftCodeword_half_power_pos`, `tendsto_dftCodeword_half_power_neg`, `card_dftDirectionSet`, `iUnion_Icc_dftDirection` |
| Section II-B: Aperiodic Autocorrelation, ISL, Parseval Identity, and Mow Sequences (Definitions 1 & 2, Eqs. (4)–(8), Fig. 1(b)) | `Papers/arxiv_2404_16327/Autocorrelation.lean` | `aperiodicAutoCorr_eq_sum_zeroPad`, `radiatedPower_eq_sum_aperiodicAutocorr`, `half_integral_radiatedPower_eq_sequenceEnergy`, `half_integral_radiatedPower_sub_one_sq_eq_double_sum`, `half_integral_radiatedPower_sub_one_sq_eq_isl`, `isConstantModulus_mowSeq`, `sequenceEnergy_mowSeq`, `fig1MowSequence`, `realModEq_fig1MowSequence_beta` |
| Section III-A: Step-Chirp Signal, Sampling Phase, Sinc-Sum Fourier Transform, and Theorem 1 (Eqs. (9)–(20), Fig. 2) | `Papers/arxiv_2404_16327/ContinuousChirp.lean` | `integral_stepFreq_nat_add_substep`, `samplePhase_eq`, `samplePhase_eq_gsc`, `chirpSlope_eq_of_sampling_params`, `one_div_le_gamma`, `integral_exp_unit_eq_sincPi`, `stepChirpFourier_eq_sum_sinc`, `sincPi_at_analogPassbandLow`, `sincPi_at_analogPassbandHigh`, `digitalPassbandLow_eq`, `digitalPassbandHigh_eq`, `digitalPassband_image_eq`, `gscSeq_eq_sampled_stepChirpSignal`, `gsc_theorem` |
| Sections III-B.1 & III-B.2: Relations to DFT Codebook and GC Sequences, Phase Resolution Bounds (Eqs. (21)–(23)) | `Papers/arxiv_2404_16327/Relations.lean` | `gscSeq_dft_eq_exp`, `gscPassband_dft`, `gscBeamDir_dft`, `gscSeq_dft_eq_dftCodeword`, `exists_gsc_eq_dftCodeword`, `gscSeq_one_eq_gcSeq`, `exists_int_mul_gscPhaseRes`, `gscSeq_mem_phaseConstellation`, `exists_int_mul_gcPhaseRes`, `gcPhaseRes_le_gscPhaseRes`, `gscPhaseRes_le_mul_gcPhaseRes`, `gscPhaseRes_p_eq_one` |
| Section III-B.3: Nyquist GSC Sequence, Proposition 1 (Equivalence with Mow Sequences), and Mow Phase Resolution (Eqs. (24)–(28), Fig. 3) | `Papers/arxiv_2404_16327/MowEquivalence.lean` | `gscZeta_nyquist_mul_add`, `even_mul_add_two_mul_sub_one`, `odd_mul_quadratic_eq`, `realModEq_odd_mul_quadratic`, `coprime_self_two_mul_sub_one`, `realModEq_gscZeta_nyquist_odd`, `mowSequenceOfEvenS`, `gscSeq_nyquist_eq_mowSeq_of_even`, `mowSequenceOfOddS`, `gscSeq_nyquist_eq_mowSeq_of_odd`, `gscSeq_nyquist_eq_mowSeq_of_constraints`, `mowPhaseRes_eq_div_quot`, `exists_int_mul_mowPhaseRes`, `exists_int_mul_nyquistGscPhaseRes`, `exists_int_mul_nyquistGscHalfIntPhaseRes`, `nyquistGscHalfInt_phase_one_not_int_mul_nyquistGscPhaseRes`, `mowPhaseRes_lt_nyquistGscPhaseRes`, `mowPhaseRes_lt_nyquistGscHalfIntPhaseRes` |
| Section IV: Beam-Sweeping Contiguous Coverage, Discrete Parseval Identity, NRMSE/SLR Metrics, and Benchmarks (Eqs. (29)–(30), Figs. 4–6) | `Papers/arxiv_2404_16327/Simulations.lean` | `sweepDirection`, `sweepOffset`, `pairwiseDisjoint_gscBeamCoverage_sweep`, `iUnion_gscBeamCoverage_sweep`, `fig4_a_coverage`–`fig4_d_coverage`, `norm_dftSpectrum_sq_eq_radiatedPower`, `sum_norm_dftSpectrum_sq_eq_mul_sequenceEnergy`, `stopbandLeakageRatio_le_one`, `passbandNRMSE_eq_zero_iff`, `fig5_gscPhaseRes_eq_ten_mul_gcPhaseRes`, `squarefree_462`, `card_mow_462_eq`, `fig6MowSequence`, `fig6_m1_eq_mowSeq`, `nyquistGscHalfIntPhaseRes_462_21_eq_mul_mowPhaseRes`, `mowPhaseRes_462_1_lt_nyquistGscHalfIntPhaseRes_462_21` |
