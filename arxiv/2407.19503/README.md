# Discrete Spectrum Analysis of Vector OFDM Signals (`arXiv:2407.19503v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiang-Gen Xia and Wei Wang, *Discrete Spectrum Analysis of Vector OFDM Signals* (`arXiv:2407.19503v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Fullness of `y_k` when `M > 1` (`paper_1c.tex`, Section II, lines 260–265)**:
   - *Compiled text*: After Theorem 1, the text states that when `M > 1`, *"if any component of information symbol vector `x_k` is not `0`, then none of the spectrum components in `y_k` vanishes, i.e., `y_k` is full, for any `0 ≤ k ≤ N - 1`."*
   - *Discrepancy*: Because `y_k` is the unitary `M`-point DFT of the twiddle-modulated vector `x̂_k(n) = x_k(n) W_{MN}^{nk}`, destructive interference across two or more nonzero entries of `x_k` can force one or more components of `y_k` to vanish—even when every component of `x_k` is nonzero.
   - *Counterexamples & adjusted formulation (`Papers/arxiv_2407_19503/DiscreteSpectrum.lean`)*:
     - `counterexample_M2_N2_spectrum_vanishes` exhibits `M = 2, N = 2`, `k = 0`, `x_0 = (1, 1)^T` (both entries nonzero), where `y_0(1) = 0`.
     - `counterexample_all_components_nonzero_has_zero_spectrum` proves that for every `M > 1`, `N ≥ 1`, and `0 ≤ k < N`, choosing `x_k` via inverse `M`-point DFT and inverse twiddle demodulation of `e_0` yields `x_k(n) ≠ 0` for all `0 ≤ n < M` while `y_k(1) = 0`.
     - `vofdmSpectrumVec_apply_ne_zero_of_single_nonzero` proves the sharp corrected statement: if `x_k` has a single nonzero entry `x_k(n_0) ≠ 0` (`x_k(n) = 0` for all `n ≠ n_0`), then `y_k(m) ≠ 0` for every `0 ≤ m < M`.

2. **Component count and subcarrier range in the `(M = 8, N = 64)` band-avoidance example (`paper_1c.tex`, Section III, lines 431–432, line 444, and compiled Fig. 7 caption, line 469)**:
   - *Compiled text*: For `M = 8` and `N = 64`, lines 431–432 and 444 state that *"the first `31` components"* of each vector `x_k` (`32 ≤ k ≤ 63`) are free, and compiled Fig. 7's caption (line 469) writes *"the last `32` information symbol vectors `x_k`, `31 ≤ k ≤ 63`"*.
   - *Discrepancy*: Each symbol vector `x_k` has dimension `M = 8` with `1` precoded trailing entry, leaving `M - 1 = 7` free entries (not `31`); and the last `32` subcarriers of `N = 64` are indexed by `32 ≤ k ≤ 63` (since `63 - 32 + 1 = 32`, whereas `31 ≤ k ≤ 63` has `33` indices).
   - *Formalized resolution (`Papers/arxiv_2407_19503/Precoding.lean`)*: `vofdmSpectrum_last_32_zero_of_precoded` formalizes the exact statement for `M = 8, N = 64` with `7` free entries per vector and `32 ≤ k ≤ 63`.

## Source & Attribution

- **Title**: *Discrete Spectrum Analysis of Vector OFDM Signals*
- **Author(s)**: Xiang-Gen Xia, Wei Wang
- **Copyright**: Copyright © 2025 Xiang-Gen Xia, Wei Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.19503 (`arXiv:2407.19503v2`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2407_19503/Defs.lean`: Discrete VOFDM signal model without cyclic prefix (eqs. `(0)`–`(3)`), `(M * N)`-point discrete spectrum `y = FFT_{MN}(X)` and stride-`N` spectrum vectors `y_k` (eqs. `(4)`–`(5)`), twiddle modulation `x̂_k(n) = x_k(n) W_{MN}^{nk}` and inverse demodulation, and column-partitioned submatrices of `W_M` and `I_M` (eqs. `(7)`–`(10)`).
- `Papers/arxiv_2407_19503/DiscreteSpectrum.lean`: Step-by-step derivation of eq. `(6)` (`vofdmSpectrum_freqFlatIndex_eq`, `vofdmSpectrumVec_apply_eq`), Theorem 1 (`vofdmSpectrumVec_eq_dft_modulatedVec` and `vofdmSpectrumVec_eq_zero_of_eq_zero` together with its sharp converse `vofdmSpectrumVec_eq_zero_iff` and stride-`N` vanishing `vofdmSpectrum_freqFlatIndex_eq_zero_of_eq_zero`), conventional OFDM `M = 1` specialization (`vofdmSpectrumVec_one`), counterexamples and 1-sparse repair for the post-Theorem 1 fullness claim when `M > 1`, and analytical verification of the Section III `(M = 4, N = 4)` and `(M = 8, N = 64)` zero-input spectrum configurations.
- `Papers/arxiv_2407_19503/Precoding.lean`: Equivalence between eq. `(6)` and the partitioned linear precoding system `(I_{M,1}, -W_{M,2})(y_{k,1}, x̂_{k,2}) = (W_{M,1}, -I_{M,2})(x̂_{k,1}, 0)` of eq. `(10)` (`dft_append_zero_eq_iff_precoding_system`), Vandermonde nonsingularity of the trailing DFT subblock `W_{22}` (`det_dftSubblock₂₂_ne_zero`) and of the precoding system matrix (`precodingLHS_mulVec_bijective`), unique existence and explicit closed-form construction of the precoded symbol tail `x_{k,2}` (`existsUnique_precoding_solution`, `precodedTail`, `vofdmSpectrumVec_precodedInfoVec`), over-allocated precoding degrees of freedom (`overAllocatedTail_injective`), the Section III `(M = 8, N = 64)` 32-frequency nulling theorem (`vofdmSpectrum_last_32_zero_of_precoded`), and arbitrary frequency subset precoding both per subcarrier (`det_dftSubblockRow₂₂_ne_zero`, `precodedTailOn`, `vofdmSpectrumVec_precodedInfoVecOn`, `existsUnique_precoded_infoVec_finset`) and across the full `(M * N)`-point spectrum (`existsUnique_precoded_vofdmSpectrum_finset_eq_zero`).

## Scope & Notes

- Every definition, derivation step, Theorem 1, the linear precoding system `(10)` and its unique solvability, arbitrary-subset discrete spectrum precoding (Abstract, Section I, and Section IV), the over-allocated precoding parametrization, and the analytical zero-spectrum properties tested in Section III (`paper_1c.tex` of `arXiv:2407.19503v2`, including compiled Figs. 1, 2, and 5) are formalized under standard Lean axioms.
- Empirical Monte Carlo magnitude averages and peak-to-average power ratio (PAPR) plots in Section III (compiled Figs. 3, 4, 6, and 7, `paper_1c.tex` lines 388–418 and 437–472) are numerical simulation figures rather than formal mathematical propositions and are not formalized.
- Two statement/index discrepancies in `arXiv:2407.19503v2` (the fullness claim for `M > 1` on lines 260–265, resolved with compiling Lean counterexamples and a 1-sparse repair, and component/subcarrier index typos on lines 431–432, 444, and 469, resolved directly in `vofdmSpectrum_last_32_zero_of_precoded`) are documented in `## Formalization Notes`.
