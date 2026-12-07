# Conservation of the Passband Signal Amplitude Using a Filter Based on the Fast Fourier Transform Algorithm (`arXiv:2407.13414v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Flávio Dalossa Freire and Isabel Gebauer Soares**, *"Conservation of
the passband signal amplitude using a filter based on the Fast Fourier Transform algorithm"*
(`arXiv:2407.13414v1`, submitted 2024-07-18).

## Formalization Notes

The notes below record the statement and code discrepancies identified while formalizing
**Flávio Dalossa Freire and Isabel Gebauer Soares**, *"Conservation of the passband signal
amplitude using a filter based on the Fast Fourier Transform algorithm"* (`arXiv:2407.13414v1`),
alongside standing-assumption-compliant Lean 4 counterexamples and amended statements.

---

### 1. Imaginary-Part DFT Scaling Acts Only on the Odd (Sine-Phase) Component

* **Source location**: `main.tex` (`arXiv:2407.13414v1`),
  Section 3, lines 195–197:
  > *"A multiplication by two of the imaginary components in the already filtered vector, returned
  > by the FFT, results in double the amplitude of the wave represented by the corresponding vector
  > transformed by the IFFT. Thus, we can conclude that the first element of the vector returned
  > by the FFT correlates with the mean of the data in the vector resulting from the IFFT, and
  > information about the wave amplitude in the time domain is contained in the imaginary
  > components of the fast transformed vector."*
* **Note**: For any real-valued discrete signal $y : \mathbb{Z}/N\mathbb{Z} \to \mathbb{R}$,
  decomposing $y = y_{\mathrm{even}} + y_{\mathrm{odd}}$ into its even part
  $y_{\mathrm{even}}(n) = \frac{1}{2}(y(n) + y(-n))$ and odd part
  $y_{\mathrm{odd}}(n) = \frac{1}{2}(y(n) - y(-n))$ satisfies
  $\mathcal{F}(y_{\mathrm{even}})(k) = \operatorname{Re}(\mathcal{F}y(k))$ and
  $\mathcal{F}(y_{\mathrm{odd}})(k) = i \operatorname{Im}(\mathcal{F}y(k))$. Consequently,
  multiplying the imaginary part of every DFT bin by a real factor $\alpha$ and applying the
  inverse DFT produces $y_{\mathrm{even}} + \alpha y_{\mathrm{odd}}$, doubling purely odd
  (sine-phase) signals (`y (-n) = -y n`) while leaving purely even (cosine-phase) signals
  (`y (-n) = y n`) completely unchanged.
* **Lean counterexample & amended statements** (`Papers/arxiv_2407_13414/RealSpectrum.lean`,
  namespace `Papers.arxiv_2407_13414`):
  * Counterexample on `ZMod 4`: `erratum_scaleImag_two_cosine_fin4` exhibits the unit cosine
    signal `y n = Real.cos (2 * Real.pi * (n.val : ℝ) / 4)` (`y 0 = 1`), for which scaling
    imaginary DFT components by `2` and inverting returns `y` identically (amplitude `1`, not `2`).
  * Exact quadrature scaling law: `invDFT_scaleImagSpectrum_dft_real` proves
    `𝓕⁻ (scaleImagSpectrum α (𝓕 (realToComplex y))) n = ((evenPart y n + α * oddPart y n : ℝ) : ℂ)`,
    with odd-signal doubling in `complexReSignal_invDFT_scaleImagSpectrum_two_odd` and
    even-signal invariance in `complexReSignal_invDFT_scaleImagSpectrum_even`.

---

### 2. 1-Based R Slice Boundary Indexing in `filter_IF` (`shift_sim = TRUE`)

* **Source location**: `main.tex` (`arXiv:2407.13414v1`),
  Section 5.2 (R Example, `filter_IF`), lines 351–361:
  ```r
  if(!is.null(interval) & shift_sim){
    indices1 <- which(far <= interval[2])
    indices2 <- which(far >= interval[1])
    index1 <- indices1[length(indices1)]
    index2 <- indices2[1]
    Fft_smooth[(index1+1):(N-index1+1)] <- 0
    Fft_smooth[1:(index2-1)] <- 0
    Fft_smooth[(N-index2+3):N] <- 0
  }
  ```
* **Note**: Unlike Python's half-open slicing (which yields an empty slice when the start
  index exceeds the stop index) and MATLAB's monotone `a:b` operator (which yields `[]` when
  `a > b`), R's sequence operator `a:b` generates the decreasing vector `c(a, a - 1, ..., b)`
  whenever `a > b`. Under 1-based bin indices `r₂ = k₂ + 1` (`index2`) and `r₁ = k₁ + 1`
  (`index1`) corresponding to 0-based cutoff bins `0 ≤ k₂ ≤ k₁ < N`:
  1. **Fundamental frequency bin (`k₂ = 1`, `index2 = 2`)**: `(N - index2 + 3):N` evaluates to
     `(N + 1):N = c(N + 1, N)`, writing `0` out of bounds at `N + 1` (extending the vector length
     to `N + 1`) and zeroing bin `N` (the conjugate partner of bin `2`) while leaving bin `2`
     nonzero, breaking conjugate symmetry.
  2. **DC-inclusive lower cutoff (`k₂ = 0`, `index2 = 1`)**: `1:(index2 - 1)` evaluates to
     `1:0 = c(1, 0)`, zeroing the DC bin `1` (`k = 0`), while `(N - index2 + 3):N` evaluates to
     `(N + 2):N = c(N + 2, N + 1, N)`, zeroing bin `N` and writing out of bounds.
  3. **High upper cutoff (`N < 2 * k₁ + 2`, e.g. `N = 8, k₁ = 4`, `index1 = 5`)**:
     `(index1 + 1):(N - index1 + 1)` evaluates to `6:4 = c(6, 5, 4)`, zeroing passband bins
     `4` and `5` (`k = 3, 4`).
* **Lean counterexamples & amended statements** (`Papers/arxiv_2407_13414/SpectralMasks.lean`,
  namespace `Papers.arxiv_2407_13414`):
  * Counterexamples using R's exact bidirectional sequence operator `rSeq`:
    `erratum_rMatlab_fundamental_bin_asymmetry` (`N = 8, k₂ = 1, k₁ = 2`),
    `erratum_r_dc_bin_zeroed` (`N = 8, k₂ = 0, k₁ = 2`), and
    `erratum_r_upper_cutoff_inversion` (`N = 8, k₂ = 2, k₁ = 4`).
  * Amended conditions and monotone/Python equivalences:
    `rExactShiftedMask_eq_shiftedIntervalMaskNat` proves agreement with `shiftedIntervalMaskNat`
    under `2 ≤ k₂ ≤ k₁` and `2 * k₁ + 2 ≤ N`, while `rMatlabShiftedMask_eq_shiftedIntervalMaskNat`
    and `pythonShiftedMask_eq_shiftedIntervalMaskNat` establish exact agreement across all
    `0 ≤ k₂ ≤ k₁ < N`.

---

### 3. Sample Count and Off-Grid Frequencies in the Five-Tone Simulation

* **Source location**: `main.tex` (`arXiv:2407.13414v1`),
  Section 6.1, line 458:
  > *"The R function presented above was applied to a data set representing a signal generated by
  > simulation, summing 5 sine waves with frequencies 3, 10, 20, 40, and 80 Hz, amplitudes 1,
  > with a sampling frequency of 1770 Hz over an interval of 1 second, resulting in 1777 simulated
  > measurements."*
* **Note**: Sampling over a `1`-second interval at `fs = 1770` Hz produces `1770` samples
  (half-open `[0, 1)`) or `1771` samples (closed `[0, 1]`), rather than `1777`. With `N = 1777`
  and `fs = 1770` Hz, the discrete FFT frequency grid is `(1770 / 1777) * k` Hz for
  `0 ≤ k < 1777`; because `gcd(1770, 1777) = 1`, none of the five simulation frequencies
  `{3, 10, 20, 40, 80}` Hz coincides with any DFT grid bin, causing point-frequency lookup
  (`far == point_freq`) to return empty and inducing nonzero spectral leakage across all `1777`
  DFT bins. At `N = 1770`, `freqGrid 1770 1770 k = k` Hz places all five tones on exact integer
  bins.
* **Lean counterexample & amended statements**
  (`Papers/arxiv_2407_13414/FIRComparisonAndSimulation.lean` and
  `Papers/arxiv_2407_13414/AmplitudeConservation.lean`, namespace `Papers.arxiv_2407_13414`):
  * Counterexample & grid alignment: `erratum_fiveTone_1777_off_grid` proves
    `∀ m : Fin 5, pointFreqIdx 1777 1770 (fiveToneFreqs m : ℝ) = none` alongside
    `∀ m : Fin 5, pointFreqIdx 1770 1770 (fiveToneFreqs m : ℝ) = some (fiveToneFreqs m)`,
    while `dft_offGrid_exp_ne_zero` proves non-vanishing DFT leakage across all bins for any
    non-integer-cycle complex exponential.

---

### Note on Unshifted Mask Comparison (`shift_sim = FALSE`)

In Section 3 (lines 198–202), the authors explain why the naive unshifted interval mask
(`shift_sim = FALSE`) distorts signals whereas shifted conjugate symmetry (`shift_sim = TRUE`)
preserves passband amplitudes. In `Papers/arxiv_2407_13414/AmplitudeConservation.lean`,
`erratum_unshifted_halves_cosine_fin8` formalizes the authors' own `shift_sim = FALSE` comparison
(rather than a paper error) on `cosMode 8 1` with passband `[1, 1]`:
`filterIntervalShifted 8 1 1` preserves unit amplitude `1` at `n = 0`, whereas
`filterIntervalUnshifted 8 1 1` drops the conjugate bin `7 = -1`, halving the real-part
amplitude to `1 / 2` at `n = 0` and leaving a spurious imaginary component `1 / 2` at `n = 2`.

## Source & Attribution

- **Title**: *Conservation of the passband signal amplitude using a filter based on the Fast Fourier Transform algorithm*
- **Author(s)**: Flávio Dalossa Freire, Isabel Gebauer Soares
- **Copyright**: Copyright © 2024 Flávio Dalossa Freire, Isabel Gebauer Soares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.13414 (`arXiv:2407.13414v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, spectral-mask constructions, discrete Fourier transform (DFT)
conjugate-symmetry theorems, quadrature scaling laws, passband amplitude-conservation theorems,
orthogonal projection and root-mean-square error (RMSE) optimality results, off-grid Dirichlet
spectral leakage identities, finite impulse response (FIR) frequency-response comparisons, and
multi-tone benchmark properties from `main.tex` (`arXiv:2407.13414v1`,
Sections 1–7) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero external axiom pillars or unproven hypotheses.

In Section 6, the source paper also displays empirical plots (Figures 3–12) and tabulated RMSE
figures (Table 1) generated from an unprinted pseudo-random white-noise realization and MATLAB
`firpm` design output; these are formalized via exact analytical denoising RMSE bounds
(`signalRMSE_filter_add_noise`, `signalRMSE_proj_le_multiplier_noisy`,
`signalRMSE_fiveTone_broad_noisy`, `signalRMSE_fiveTone_40Hz_noisy`), sinusoidal FIR steady-state
and cyclic RMSE identities (`firConvolve_sinusoid_steadyState`,
`signalRMSE_sq_firCyclicConvolve_sinusoid`), and exact formalizations of the benchmark equiripple
FIR specifications `firSpec3to80` and `firSpec39to41`.

## Module Architecture & Section Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2407_13414` and are
re-exported by `Papers/arxiv_2407_13414.lean`.

| Module | Paper Sections | Key Formalized Content |
|:--- |:--- |:--- |
| `SpectralMasks.lean` | Sections 2, 3, 4, 5 | Discrete frequency grid `freqGrid`, cutoff bin selection (`lowerCutoffIdx`, `upperCutoffIdx`, `pointFreqIdx`), shifted-symmetric masks (`shiftedIntervalMask`, `lowPassMask`, `highPassMask`, `bandStopMask`, `dcPreservingShiftedMask`, `pointFreqMask`), unshifted mask asymmetry (`unshiftedIntervalMask_asymmetry`), 0-based Python & 1-based MATLAB slice equivalences (`pythonShiftedMask_eq_shiftedIntervalMaskNat`, `rMatlabShiftedMask_eq_shiftedIntervalMaskNat`), and R's bidirectional `:` sequence model (`rSeq`, `rExactShiftedMask`). |
| `RealSpectrum.lean` | Section 3, Figs. 1–2 | Real-signal embedding `realToComplex`, Hermitian spectrum iff real IDFT (`isHermitianSpectrum_iff_invDFT_im_eq_zero`), even/odd self-conjugate bin structure (`dft_realToComplex_zero_eq`, `dft_realToComplex_mid_even_eq`, `neg_eq_self_iff_zero_odd`), DC-bin mean correspondence (`invDFT_zeroDC_eq_sub_mean`, `invDFT_restoreDC_eq`), and even/odd quadrature scaling (`invDFT_scaleImagSpectrum_dft_real`). |
| `AmplitudeConservation.lean` | Sections 1, 2, 3, 6.1, 6.2 | Spectral filter operators (`applySpectralMask`, `filterIntervalShifted`, `filterIntervalDC`, `filterPoint`, `filterLowPass`, `filterHighPass`, `filterBandStop`), exact passband conservation for sinusoids, physical cutoffs, and multi-tone signals (`filterIntervalShifted_sinusoid_eq_self`, `filterIntervalShifted_cutoff_sinusoid_eq_self`, `filterIntervalShifted_multiTone_eq_self`, `filterIntervalShifted_cosMode_zero`), complementary band-stop splitting (`filterIntervalShifted_add_filterBandStop`), Parseval energy splitting (`sum_sq_eq_sum_sq_filter_add_residual`), RMSE optimality over conjugate-even multipliers (`signalRMSE_proj_le_multiplier_noisy`), and off-grid Dirichlet leakage (`dft_offGrid_exp_ne_zero`). |
| `FIRComparisonAndSimulation.lean` | Sections 5, 6.1, 6.2, Table 1, 7 | Causal & cyclic FIR convolution and frequency response (`FIRFilter`, `firConvolve`, `firCyclicConvolve`, `firFreqResponse`), steady-state and cyclic sinusoidal RMSE (`firConvolve_sinusoid_steadyState`, `signalRMSE_sq_firCyclicConvolve_sinusoid`), equiripple bandpass specifications (`EquirippleBandpassSpec`, `firSpec3to80`, `firSpec39to41`, `bandpassNotchFIR`, `exists_isEquirippleBandpass`), FFT-vs-FIR RMSE separation (`fft_zero_rmse_vs_fir_pos_rmse`, `firSpec3to80_fiveTone_passband`, `firSpec39to41_fiveTone_split`), and five-tone orthogonality (`fiveToneSignal`, `sum_fiveToneSignal_sq`). |
