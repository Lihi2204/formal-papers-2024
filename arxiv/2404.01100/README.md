# Finite Sample Frequency Domain Identification (`arXiv:2404.01100v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, assumptions, lemmas, and theorems of
Anastasios Tsiamis, Mohamed Abdalmoaty, Roy S. Smith, and John Lygeros, *"Finite Sample Frequency
Domain Identification"* (`arXiv:2404.01100v2`, 2024).

## Formalization Notes

During the Lean 4 formalization of **Anastasios Tsiamis, Mohamed Abdalmoaty, Roy S. Smith, and John
Lygeros**, *"Finite Sample Frequency Domain Identification"* (`arXiv:2404.01100v2`), four minor
statement discrepancies were identified in the compiled LaTeX source. Each item below cites the
exact source location in `arXiv:2404.01100v2`, links to a compiling counterexample on the paper's
carriers in `Papers/arxiv-2404.01100/Errata.lean`, and records the adjusted formulations used in the
formalization.

### 1. Input-Dimension Factor $\sqrt{d_u}$ in the Stacked Deterministic Transient Bound

- **Location**: `sections/analysis.tex`, lines 62–67, Lemma 2 (Deterministic Transient),
  and the inherited transient terms in Theorem 1 (ETFE Finite-Sample, lines 34–43)
  and Theorem 3 (Guarantees in $\mathcal{H}_\infty$ norm, lines 122–130).
- **Source statement**: Lemma 2 states $\sup_{k \in [N]} \|T_{k,N}\|_{\mathrm{op}} \le 2 \|G\|_\star D_u / \sqrt{N}$
  for the stacked $d_y \times d_u$ transient matrix $T_{k,N} = \bar{Y}_k - G(e^{j\omega_k}) U_k$
  across $d_u$ experiments, where Assumption 2 (Input Bound) bounds each
  individual experiment's input norm by $\|u_t^{(i)}\|_2 \le D_u$.
- **Discrepancy & counterexample**: Each of the $d_u$ columns of $T_{k,N}$ satisfies the
  single-trajectory Euclidean bound $\|T_{k,N}^{(i)}\|_2 \le 2 \|G\|_\star D_u / \sqrt{N}$ from
  Ljung (1999, Sec. 2.2), so stacking $d_u$ columns introduces a factor of $\sqrt{d_u}$ in the
  matrix operator norm when $d_u \ge 2$. For $d_y = 1$, $d_u = 2$, $M = 1$, $N = 2$, $D_u = 1$,
  $\sigma_u = 3/5$, strictly stable impulse response $g_1 = [1, 0]$ ($g_t = 0$ for $t \ne 1$, so
  $\|G\|_\star = 1$), and $1$-periodic unit-norm inputs $u_t^{(0)} = (-4/5, 3/5)^\top$,
  $u_t^{(1)} = (-4/5, -3/5)^\top$ ($t \ge 0$) with past inputs $u_t^{(i)} = (1, 0)^\top$ ($t < 0$)
  satisfying Assumptions 2, 3, and 4 simultaneously, one has
  $\|T_{0,2}\|_{\mathrm{op}} = 9/5 > \sqrt{2} = 2 \|G\|_\star D_u / \sqrt{2}$.
  Formalized in `Papers.arxiv_2404_01100.erratum_deterministic_transient_missing_sqrt_du`.
- **Formalization**: Include the factor $\sqrt{d_u}$ in `norm_transientMatrix_le`
  ($\|T_{k,N}\|_{\mathrm{op}} \le 2 \|G\|_\star D_u \sqrt{d_u} / \sqrt{N}$), `etfeGridBound`, and
  `hinfGuaranteeBound` (coinciding with the printed formula when $d_u = 1$).

### 2. Omitted $\exp(\cdot)$ Wrapper on the Right-Hand Side of the Hanson–Wright MGF Bound

- **Location**: `sections/appendix.tex`, lines 70–76 (and lines 93, 101), Lemma 6
  (MGF bound).
- **Source statement**: Line 73 prints
  $\mathbb{E}\exp(\lambda \|\mathcal{A}(z)\|^2 - \lambda \mathbb{E}\|\mathcal{A}(z)\|^2) \le 36 \lambda^2 K^4 \|\mathcal{A}\|_{\mathrm{op}}^2 \|\mathcal{A}\|_{\mathrm{F}}^2$
  for $|\lambda| \le (8\sqrt{2} K^2 \|\mathcal{A}\|_{\mathrm{op}}^2)^{-1}$.
- **Discrepancy & counterexample**: At $\lambda = 0$ (which satisfies the hypothesis on $\lambda$),
  the left-hand side equals $\mathbb{E}[1] = 1$, whereas the printed right-hand side equals $0$
  (and Proposition A.1 of Ziemann et al., 2023, cited on line 91, bounds the MGF by
  $\exp(36 \lambda^2 K^4 \|\cdot\|_{\mathrm{F}}^2)$, as subsequently used in the Chernoff step of
  Theorem 2). Formalized in `Papers.arxiv_2404_01100.erratum_mgf_HW_missing_exp` and on an
  inhabited Rademacher sequence space in
  `Papers.arxiv_2404_01100.erratum_mgf_HW_missing_exp_inhabited`.
- **Formalization**: Restore the exponential wrapper
  $\exp(36 \lambda^2 K^4 \|\mathcal{A}\|_{\mathrm{op}}^2 \|\mathcal{A}\|_{\mathrm{F}}^2)$ on the
  right-hand side of `mgf_semiInfinite_quadForm_le`.

### 3. Coordinate Independence in Sub-Gaussian Innovations and Semi-Infinite Hanson–Wright

- **Location**: `sections/formulation.tex`, lines 3–13, Assumption 1 (Noise);
  `sections/analysis.tex`, lines 93–99, Theorem 2 (Semi-infinite Hanson–Wright); `sections/appendix.tex`,
  lines 70–76, Lemma 6 (MGF bound).
- **Source statement**: Assumption 1 and Theorem 2 assume independent zero-mean random vectors
  $z_t \in \mathbb{R}^p$ (resp. $e_t \in \mathbb{R}^{d_e}$) satisfying the joint vector MGF bound
  $\mathbb{E}\exp(\xi^\top z_t) \le \exp(K^2 \|\xi\|^2 / 2)$ and isotropic covariance
  $\mathbb{E}[z_t z_t^\top] = \sigma_e^2 I_p$, without stating independence across the $p$
  coordinates within each vector $z_t$ (as required by the finite-dimensional Hanson–Wright
  inequality of Rudelson–Vershynin, 2013, and Ziemann et al., 2023, Prop. A.1).
- **Discrepancy & counterexample**: Isotropic covariance plus joint vector $K^2$-sub-Gaussianity
  allows multiplicative common-scale dependence across coordinates that prevents concentration of
  $\|\mathcal{A}(z)\|^2$. Specifically, for $p = 2000$ and i.i.d. vectors $z_t = \eta_t \varepsilon_t$
  with independent uniform $\eta_t \in \{0, \sqrt{2}\}$ and i.i.d. Rademacher
  $\varepsilon_t \in \{-1, 1\}^p$, each $z_t$ has mean $0$, covariance $I_p$ ($\sigma_e = 1$), and
  joint $2$-sub-Gaussian MGF ($K = \sqrt{2}$), yet for the $t = 0$ coordinate projection
  $\mathcal{A} : \mathcal{L}_2(p) \to \mathbb{R}^p$ ($\|\mathcal{A}\|_{\mathrm{op}} = 1$,
  $\|\mathcal{A}\|_{\mathrm{F}}^2 = p$), $\|\mathcal{A}(z)\|^2 \in \{0, 2p\}$ almost surely, so
  $\mathbb{P}(|\|\mathcal{A}(z)\|^2 - \mathbb{E}\|\mathcal{A}(z)\|^2| > \frac{1}{2}\|\mathcal{A}\|_{\mathrm{F}}^2) = 1$,
  exceeding the exponential bound of Theorem 2. Formalized in
  `Papers.arxiv_2404_01100.erratum_coord_indep_counterexample`.
- **Formalization**: Include coordinate-wise independence across `Fin p` / `Fin d_e` in
  `IsSubgaussianNoise`, `mgf_semiInfinite_quadForm_le`, and `semiInfinite_hansonWright`.

### 4. Circular Wraparound Modulo $2\pi$ in the Piecewise-Constant Estimator

- **Location**: `sections/analysis.tex`, lines 107–119, the naive estimator definition and
  Theorem 3 (Guarantees in $\mathcal{H}_\infty$ norm, lines 122–130).
- **Source statement**: For $\omega \in [0, 2\pi)$, the naive estimator definition writes
  $\hat{G}^N(e^{j\omega}) = \sum_{\ell=0}^{M-1} \hat{G}_{\ell N_p} \chi\!\left(\frac{\omega - \omega_{\ell N_p}}{2\pi / M}\right)$
  with $\chi = \mathbf{1}_{[-1/2, 1/2)}$, intending selection of the closest grid frequency modulo
  $2\pi$.
- **Discrepancy & counterexample**: Without modular reduction modulo $2\pi$, for every
  $\omega \in [2\pi - \pi/M, 2\pi)$ and every $\ell \in \{0, \dots, M-1\}$, one has
  $(\omega - 2\pi\ell / M) / (2\pi / M) \ge (2\pi - \pi/M - 2\pi(M-1)/M) / (2\pi/M) = 1/2$, so all
  $M$ indicator terms vanish identically on $[2\pi - \pi/M, 2\pi)$. Even for the noiseless constant
  system $G(e^{j\omega}) = 1$ ($\|G\|_\star = 0$) with $M$-periodic excitation where
  $\hat{G}_{\ell N_p} = 1$ for all $\ell \in [M]$, the un-wrapped sum vanishes at
  $\omega = 2\pi - \pi/(2M) \in [0, 2\pi)$, giving estimation error $1 > 0$, contradicting line 117
  and Theorem 3. Formalized in `Papers.arxiv_2404_01100.erratum_naive_estimator_missing_wraparound`.
- **Formalization**: Wrap frequencies modulo $2\pi$ in `circularGridIndex` and `naiveEstimator` so that
  the arc $[2\pi - \pi/M, 2\pi)$ maps to the nearest grid point $\ell = 0$ on the circle
  $\mathbb{R} / 2\pi\mathbb{Z}$.

## Source & Attribution

- **Title**: *Finite Sample Frequency Domain Identification*
- **Author(s)**: Anastasios Tsiamis, Mohamed Abdalmoaty, Roy S. Smith, John Lygeros
- **Copyright**: Copyright © 2024 Anastasios Tsiamis, Mohamed Abdalmoaty, Roy S. Smith, John Lygeros (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01100 (`arXiv:2404.01100v2`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, and main theorems in the compiled source of
`arXiv:2404.01100v2` (`main.tex`, `macros.tex`, `sections/introduction.tex`,
`sections/formulation.tex`, `sections/analysis.tex`, and `sections/appendix.tex`) are formalized
inside `namespace Papers.arxiv_2404_01100` and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero
open-conjecture hypotheses.

- **Empirical simulation section (`sections/simulation.tex`, Figs. 1–2)**: The Monte Carlo PRBS
  numerical experiments and empirical error plots in Section 5 (`figures/discretized_function_plot.pdf`
  and `figures/whole_function_plot.pdf`) are numerical illustrations of Theorems 1 and 3 rather
  than mathematical theorem statements, and are outside the scope of theorem formalization.
- **Statement discrepancies**: Four minor statement discrepancies in `arXiv:2404.01100v2` (a
  missing $\sqrt{d_u}$ dimension factor in the stacked deterministic transient operator norm, an
  omitted $\exp(\cdot)$ wrapper on the right-hand side of the Hanson–Wright MGF bound, coordinate
  independence across noise channels for Hanson–Wright concentration, and circular wraparound
  modulo $2\pi$ in the piecewise-constant frequency-domain estimator) are documented with
  machine-checked counterexamples in `## Formalization Notes` and `Papers/arxiv-2404.01100/Errata.lean`. In
  addition, Theorem 1 and Theorem 3 include the standard non-degeneracy guard $h \ne 0$ so that the
  aliased noise power spectral density $\Phi_{v,N}(k)$ is nonzero and the signal-to-noise ratio
  $\mathrm{SNR}_{k,N}$ avoids division by zero, and use the explicit universal constant
  $c = 48\sqrt{\log 9}$ (`etfeUniversalConst`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2404.01100/Defs.lean` | LTI frequency response `freqResp`, strict stability `IsStrictlyStable` / `strictStabilityNorm`, input bound `IsBoundedInput`, sub-Gaussian noise `IsSubgaussianNoise` / `filteredNoise`, normalized DFTs `normDft` / `stackedRealDft`, periodic excitation `IsPeriodicExcitation`, `etfe`, `transientMatrix`, `autocorr`, `aliasedPSD`, `powerSpec`, `snr`, `worstCaseSNR`, `worstCaseSigma`. |
| `Papers/arxiv-2404.01100/SemiInfiniteExtension.lean` | Hilbert sequence space `L2Seq p`, orthonormal basis `l2Basis p`, finite-horizon truncations `truncOp` / `partialSum`, almost-sure and $L^2$ convergence of `semiInfiniteExt` (Lemma 5) and `filteredNoise`. |
| `Papers/arxiv-2404.01100/SemiInfiniteHansonWright.lean` | Sharp symmetric finite-dimensional MGF bound with constant $36$, semi-infinite MGF bound `mgf_semiInfinite_quadForm_le` (Lemma 6), and semi-infinite Hanson–Wright tail inequalities `semiInfinite_hansonWright` / `semiInfinite_hansonWright_of_cov` (Theorem 2). |
| `Papers/arxiv-2404.01100/TransientAndExcitation.lean` | Autocovariance series `autocorr_eq_tsum`, Bartlett identity `aliasedPSD_eq_sum_autocorr`, stochastic transient bound `norm_powerSpec_sub_aliasedPSD_le` (Lemma 1), deterministic transient bound `norm_transientMatrix_le` (Lemma 2), and periodic input energy / inverse DFT bounds `stackedRealDft_periodic_mul_conjTranspose_ge` and `l2_opNorm_stackedRealDft_periodic_inv_le` (Lemma 3). |
| `Papers/arxiv-2404.01100/NoiseConcentration.lean` | Hermitian $\varepsilon$-net operator-norm bounds `l2_opNorm_hermitian_le_of_isCover_sphere` / `measureReal_l2_opNorm_hermitian_ge_le` (Lemma 7), modulus inequality `abs_sq_sub_one_ge_max` (Lemma 8), real-lifted DFT-convolution operator `noiseLiftOp`, and `noise_concentration` (Lemma 4). |
| `Papers/arxiv-2404.01100/CircularEstimator.lean` | Angle wrapping `wrapAngle`, circular nearest-grid index `circularGridIndex`, `AddCircle` distance bound `addCircle_norm_sub_grid_le`, circular piecewise-constant estimator `naiveEstimator`, $\mathcal{H}_\infty$ norm `hinfNorm`, and Lipschitz discretization reduction `hinfNorm_freqResp_sub_naiveEstimator_le`. |
| `Papers/arxiv-2404.01100/FiniteSampleETFE.lean` | Non-degenerate PSD and SNR positivity under $h \ne 0$, ETFE error decomposition `etfe_sub_freqResp_eq`, universal constant `etfeUniversalConst`, single-frequency tail bound `measureReal_opNorm_noiseDft_gt_le`, grid error bound `etfeGridBound`, and main grid guarantees `finite_sample_etfe_tail` (Problem 1) and `finite_sample_etfe` (Theorem 1). |
| `Papers/arxiv-2404.01100/UniformGuarantees.lean` | $2\pi$-periodic $[0, 2\pi)$ supremum characterization `hinfNorm_eq_sSup_Ico`, uniform $\mathcal{H}_\infty$ rate bounds `sup_norm_guarantees_tail` and `sup_norm_guarantees` (Theorem 3), and non-degenerate MIMO inhabitation witness `intendedDomain_jointly_satisfiable`. |
| `Papers/arxiv-2404.01100/Errata.lean` | Machine-checked counterexamples witnessing each item in `## Formalization Notes` under all standing system and excitation assumptions. |

## Source-to-Lean Correspondence

| Source Item (`arXiv:2404.01100v2`) | Lean Declaration(s) (`Papers.arxiv_2404_01100`) |
|:--- |:--- |
| Assumption 1 (Noise) | `IsSubgaussianNoise`, `IsSquareSummableFilter`, `filteredNoise` |
| Assumption 2 (Input Bound) | `IsBoundedInput` |
| Assumption 3 (Excitation) | `IsPeriodicExcitation` |
| Problem 1 (Finite-Sample ETFE) | `etfeGridBound`, `etfeGridBound_pos`, `finite_sample_etfe_tail` |
| Assumption 4 (Strict Stability) | `strictStabilityNorm`, `IsStrictlyStable`, `autocorr` |
| Theorem 1 (ETFE Finite-Sample) | `finite_sample_etfe`, `finite_sample_etfe_tail` |
| Lemma 1 (Stochastic Transient) | `norm_powerSpec_sub_aliasedPSD_le`, `inv_snr_le_of_isStrictlyStable_autocorr` |
| Lemma 2 (Deterministic Transient) | `norm_transientMatrix_le` |
| Lemma 3 (Input energy) | `stackedRealDft_periodic_eq`, `stackedRealDft_periodic_mul_conjTranspose_ge`, `l2_opNorm_stackedRealDft_periodic_inv_le` |
| Lemma 4 (Concentration of noise) | `noise_concentration`, `noise_concentration_of_ne_zero` |
| Theorem 2 (Semi-infinite Hanson–Wright) | `semiInfinite_hansonWright`, `semiInfinite_hansonWright_of_cov` |
| Theorem 3 (Guarantees in $\mathcal{H}_\infty$ norm) | `sup_norm_guarantees`, `sup_norm_guarantees_tail` |
| Lemma 5 (Well-posedness) | `ae_tendsto_partialSum`, `ae_tendsto_filteredNoise` |
| Lemma 6 (MGF bound) | `mgf_semiInfinite_quadForm_le`, `integrable_exp_semiInfinite_quadForm` |
| Lemma 7 (Operator Norm on a net) | `l2_opNorm_hermitian_le_of_isCover_sphere`, `measureReal_l2_opNorm_hermitian_ge_le` |
| Lemma 8 (Elementary inequality) | `abs_sq_sub_one_ge_max` |
