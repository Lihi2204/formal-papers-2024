# CRC-Assisted Channel Codes for Integrated Passive Sensing and Communications

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *CRC-Assisted Channel Codes for Integrated Passive Sensing and Communications* by Chenghong Bian, Kaitao Meng, Huihui Wu, Yumeng Zhang, and Deniz Gündüz (`arXiv:2411.05531v2`).

## Formalization Notes

See `## Formalization Notes` for three counterexample-backed discrepancies identified and repaired in `arXiv:2411.05531v2` (each accompanied by a standard-Lean-axioms counterexample theorem and a proved repair), together with minor typographical notes on intermediate Appendix A displays. None affects the validity of Proposition 1 (`pro:pro1`) or the $K$-best decoding algorithm.

This file records discrepancies between literal compiled displays in `main.tex` (`arXiv:2411.05531v2`) and the mathematically true statements. Every discrepancy below is repairable without affecting the main result (Proposition 1, `pro:pro1`) or the decoding algorithms, and each of the three substantive discrepancies is accompanied by a standard-Lean-axioms counterexample theorem and a proved repair.

### 1. Coefficient $-(N_G M - 1)$ vs. $-(N_G M - 2)$ in Appendix A PSR Formula (`main.tex:1146-1147`)

- **Location**: Appendix A (`sec:APPA`), final unnumbered display at `main.tex:1146-1147` (`arXiv:2411.05531v2`).
- **Issue**: Substituting the constant (grid-independent) noise and substitution-energy terms of $\mathbb{E}[|r_{n_g, v}|^2]$ into
  $$\mathrm{PSR} = \mathbb{E}[|r_{0, 0}|^2] - \sum_{(n_g, v) \neq (0, 0)} \mathbb{E}[|r_{n_g, v}|^2]$$
  over the $N_G M$ delay-Doppler grid points combines $+1$ from the peak $(0, 0)$ with $-(N_G M - 1)$ from the $N_G M - 1$ sidelobe points, giving coefficient $1 - (N_G M - 1) = -(N_G M - 2)$. The source display omits the $+1$ from $|r_{0, 0}|^2$ and writes $-(N_G M - 1)$ on both $\sigma^2 (M - 1) N$ and $(\sigma^2 + \mathbb{E}[|a|^2]) \sum_n \mathbb{E}[|u_n|^2]$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2411_05531.psr_appendix_formula_counterexample` (`Papers/arxiv_2411_05531/Witnesses.lean`) constructs a concrete finite product probability space ($N = 2, N_G = 2, M = 2, \sigma = 1$) satisfying all Appendix A standing hypotheses on which the literal $-(N_G M - 1)$ formula does not hold as stated.
- **Formalization**: Proved with the exact coefficient $-(N_G M - 2)$ in `Papers.arxiv_2411_05531.psr_exact_formula` and `Papers.arxiv_2411_05531.psr_exact_formula_at` (`Papers/arxiv_2411_05531/PsrOptimality.lean`). Because $N_G M - 2 \ge 0$ for all $N_G \ge 1$ and even $M \ge 2$ (and strictly positive for $N_G M \ge 3$), Proposition 1 (`psr_optimal_zero`, `psr_optimal_zero_at`, `psr_strictly_optimal_zero`) holds in full.

### 2. Off-Diagonal Zero Correlation for Pilot Symbols in Eq. `equ:sum_smk` (`main.tex:1094-1100`)

- **Location**: Appendix A (`sec:APPA`), Eq. `equ:sum_smk` at `main.tex:1094-1100` (`arXiv:2411.05531v2`).
- **Issue**: Eq. `equ:sum_smk` asserts $\mathbb{E}[S_{n, m} S^*_{n', m'}] = 0$ for $m \neq m'$ (`main.tex:1096`). However, in the paper's OFDM frame, pilot symbols are deterministic unit-modulus entries ($X_{n, m} = 1$), so two distinct pilot columns $m_0 \neq m_1$ have $\mathbb{E}[S_{n, m_0} S^*_{n, m_1}] = 1 \neq 0$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2411_05531.sum_smk_pilot_counterexample` (`Papers/arxiv_2411_05531/Witnesses.lean`) on $N = 2$ subcarriers and even $M = 4$ symbols ($M_p = 2$ unitary pilot columns, $M_d = 2$ zero-mean unit-variance data columns, failed data column $m^* = 3$).
- **Formalization**: The off-diagonal correlation property of $S$ is not needed for Eq. `equ:E_r_nv`: since AWGN $W$ is independent of $(a, X, u)$ with white covariance $\mathbb{E}[W_{n, m} W^*_{n', m'}] = \sigma^2 \delta_{n, n'} \delta_{m, m'}$, the AWGN covariance alone eliminates all off-diagonal $(n, m) \neq (n', m')$ noise terms (`expected_matchedFilter_norm_sq` in `Papers/arxiv_2411_05531/PsrOptimality.lean`).

### 3. Constant Shift in Recursive $K$-Best Score Metric (`main.tex:607, 620, 768-782`)

- **Location**: Section IV.B, Eq. `eq:recursive` (`main.tex:769-773`), Algorithm 2 (`main.tex:607, 620`), and surrounding text (`main.tex:774-782`, `arXiv:2411.05531v2`).
- **Issue**: Initializing $s^{(0)} = 0$ (`main.tex:607, 776`) and applying the layer-$l$ recursion
  $$s^{(l)} = s^{(l - 1)} + \|\bm{\mathcal{C}}_{l, \bm{H}}[d_l]\|_2^2 + 2 \operatorname{Re}\!\left(\bm{\mathcal{C}}_{l, \bm{H}}^\dagger[d_l] \bm{u}^{(l - 1)} - \bm{\mathcal{C}}_{l, \bm{H}}^\dagger[d_l] \bm{y}\right)$$
  with cumulative vector $\bm{u}^{(l - 1)} = \sum_{i = 1}^{l - 1} \bm{\mathcal{C}}_{i, \bm{H}}[d_i]$ yields
  $$s^{(V)} = \left\|\bm{y} - \sum_{v = 1}^V \bm{\mathcal{C}}_{v, \bm{H}}[d_v]\right\|_2^2 - \|\bm{y}\|_2^2$$
  rather than $\|\bm{y} - \sum_{v = 1}^V \bm{\mathcal{C}}_{v, \bm{H}}[d_v]\|_2^2$ as stated at `main.tex:774` (exact equality holds when $s^{(0)} = \|\bm{y}\|_2^2$).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2411_05531.kBestRecursiveScore_zero_ne_l2_counterexample` (`Papers/arxiv_2411_05531/NosDecoding.lean`).
- **Formalization**: Proved the exact shifted identity `kBestRecursiveScore_zero_eq`, the exact $\ell_2$ identity with $s^{(0)} = \|\bm{y}\|_2^2$ (`kBestRecursiveScore_norm_sq_eq`), and the order equivalence `kBestRecursiveScore_zero_le_iff`, confirming that candidate ranking in Algorithm 2 is unaffected since $-\|\bm{y}\|_2^2$ does not depend on $(d_1, \dots, d_V)$.

### 4. Minor Typographical Slips in Intermediate Appendix A Displays (`main.tex:1081, 1106, 1109, 1110`)

- **Location**: Appendix A, Eq. `equ:r_nv_square` (`main.tex:1081`) and Eq. `equ:term1` (`main.tex:1106, 1109, 1110`, `arXiv:2411.05531v2`).
- **Note**: In `equ:r_nv_square` (`main.tex:1081`), the signal-noise cross term prints $|a|^2$ instead of $a$; in `equ:term1`, `main.tex:1106, 1110` print $u_n$ instead of $u_n^*$ (from $S^*_{n, m^*}$) in the failed-packet sum, and `main.tex:1109` prints $X^*_{n', m^*} u^*_{n'}$ instead of $X^*_{n', m^*} u_{n'}$ in the cross term. All three are corrected in the deterministic decompositions `matchedFilter_norm_sq_decomp` and `signal_norm_sq_decomp` (`Papers/arxiv_2411_05531/PsrModel.lean`), and none alters any expectation or Proposition 1.

## Source & Attribution

- **Title**: *CRC-Assisted Channel Codes for Integrated Passive Sensing and Communications*
- **Author(s)**: Chenghong Bian, Kaitao Meng, Huihui Wu, Yumeng Zhang, Deniz Gunduz
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.05531 (`arXiv:2411.05531v2`); arXiv eess.SP (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, identities, remarks, Proposition 1 (`pro:pro1`), Appendix A derivations, Section IV NOS/SPARC and $K$-best decoding derivations, and repairable formalization notes counterexamples and repairs from `main.tex` (`arXiv:2411.05531v2`) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conjecture axioms. Section V of the paper presents numerical Monte Carlo simulation plots rather than mathematical theorems and is not formalized.

## Module Structure

All declarations live in `namespace Papers.arxiv_2411_05531` and are re-exported by `Papers/arxiv_2411_05531.lean`:

| Module | Source Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_05531/SystemModel.lean` | Sections II, III.A–III.D | SIMO-OFDM channel model, delay-Doppler grid cardinality (`card_delayDopplerGrid`), Remark 1 Doppler phase scaling (`doppler_phase_scaling`), pilot SNR (`pilot_snr_eq_inv_sigma_sq`), PER and normalized MSE bounds, MUSIC covariance/pseudospectrum (`musicCovariance_posSemidef`, `musicSpectrum_nonneg`), Remark 2 all-failed-packet substitution (`dataSubstitute_all_failed_zero`, `dataEqualize_failed_zero`), and Woodbury identity for both the general-prior and unit-covariance MMSE RCS estimators (`rcsMmseEstimatorGeneral_woodbury_eq`, `rcsMmseEstimator_woodbury_eq`). |
| `Papers/arxiv_2411_05531/PsrModel.lean` | Appendix A (`equ:uni_tgt_channel`–`equ:term1`) | Single-target matched filter output $r_{n_g, v}$, PSR definition, exact phase-shift reduction from general $(n_0, v_0)$ to $(0, 0)$ (`matchedFilterOutput_shift`), and exact deterministic decompositions (`knownSignalPower_eq_double_sum`, `matchedFilter_norm_sq_decomp`, `signal_norm_sq_decomp`). |
| `Papers/arxiv_2411_05531/PsrOptimality.lean` | Section III.C (`pro:pro1`), Appendix A | Exact expectation $\mathbb{E}[|r_{n_g, v}|^2]$ (`expected_matchedFilter_norm_sq`), repaired exact PSR formulas (`psr_exact_formula`, `psr_exact_formula_at`), and Proposition 1 establishing optimality and strict uniqueness of zero substitution $\bm{u} = \bm{0}_N$ (`psr_optimal_zero`, `psr_optimal_zero_at`, `psr_strictly_optimal_zero`). |
| `Papers/arxiv_2411_05531/NosDecoding.lean` | Section IV.A–IV.B | NOS/SPARC expected symbol energy (`sparc_expected_energy_eq`), subcarrier MMSE equalizer optimality (`subcarrierMmseEqualizer_minimizes_mse`), cross-entropy, sensing, and weighted loss properties (`crossEntropyLoss_nonneg`, `sensingLoss_eq_zero_iff`, `weightedLoss_mono_lambda`), MAP-to-$\ell_2$ equivalence (`map_posterior_le_iff_l2_ge`), and $K$-best recursive score identity, ranking equivalence, and initial-value counterexample (`kBestRecursiveScore_zero_eq`, `kBestRecursiveScore_zero_le_iff`, `kBestRecursiveScore_zero_ne_l2_counterexample`). |
| `Papers/arxiv_2411_05531/Witnesses.lean` | Appendix A | Non-vacuity witness on a finite product probability space (`psr_appendix_formula_counterexample`) jointly satisfying all Appendix A hypotheses, witnessing strict PSR optimality, and disproving the literal $-(N_G M - 1)$ display; plus `sum_smk_pilot_counterexample` on $N = 2$, even $M = 4$ disproving the off-diagonal pilot zero-correlation claim in Eq. `equ:sum_smk`. |
