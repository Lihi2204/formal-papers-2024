module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Vlahov, Jason Gibson, David D. Fan,
   Patrick Spieler, Ali-akbar Agha-mohammadi, Evangelos A. Theodorou, "Low Frequency Sampling in
   Model Predictive Path Integral Control", arXiv:2404.03094 (v1),
   https://arxiv.org/abs/2404.03094v1, DOI: https://doi.org/10.1109/LRA.2024.3382530. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HermitianDFT

/-!
# Low-Frequency Colored Noise Distribution

This module formalizes Section III-A of *Low Frequency Sampling in Model Predictive Path Integral
Control* (`arXiv:2404.03094v1`) under standard Lean axioms, developing the power-law spectral
variance profile, Hermitian-symmetric inverse DFT synthesis, time-domain Gaussianity, positive
definiteness of the resulting circulant covariance matrix, the odd-vs-even horizon variance
analysis, and explicit time-correlation witnesses:

1. **Frequency count, cutoff frequency, and power-law profile**:
   `numFreqSamples`, `minCutoffFreq`, `clampedRelFreq`, and `unnormColoredVar`, together with
   positivity, evaluation formulas at DC and positive frequencies, monotonicity across frequencies,
   and monotonic high-frequency attenuation with respect to the colored exponent $\gamma$.
2. **Normalization constants**:
   `paperZeta` and `paperColoredFreqVar` model the paper's normalization formula, while
   `exactZeta` and `exactColoredFreqVar` provide the parity-aware normalization that accounts for
   the real-valued Nyquist mode when the horizon $T$ is even.
3. **Hermitian extension and trigonometric synthesis**:
   `coloredIFFT`, `coloredIFFTLinearMap`, and `coloredIFFTEuclideanLin` wrap the real
   trigonometric synthesis of a Hermitian-symmetric half-spectrum and connect it to `ZMod.dft.symm`
   and `ZMod.hermitianSynthMatrix`.
4. **Gaussian law, circulant covariance, parity theorem, and time-correlation**:
   `paperColoredNoiseLaw` and `exactColoredNoiseLaw` push forward diagonal frequency-domain
   multivariate Gaussians to `EuclideanSpace ℝ (Fin T)`. We prove Gaussianity, positive
   definiteness (`posDef_coloredSpectralCovMatrix`), exact marginal variance $\sigma^2$ for all
   odd $T$ under `paperZeta` and for all $T > 0$ under `exactZeta`, strict variance shortfall for
   even $T \ge 2$ under `paperZeta` (including $T = 2$ and the hardware horizon $T = 250$), and
   non-zero lag-1/lag-2 covariances confirming time correlation.

## Main declarations

* `Papers.arxiv_2404_03094.numFreqSamples`, `Papers.arxiv_2404_03094.minCutoffFreq`,
  `Papers.arxiv_2404_03094.clampedRelFreq`, `Papers.arxiv_2404_03094.unnormColoredVar`.
* `Papers.arxiv_2404_03094.paperZeta`, `Papers.arxiv_2404_03094.paperColoredFreqVar`,
  `Papers.arxiv_2404_03094.exactZeta`, `Papers.arxiv_2404_03094.exactColoredFreqVar`.
* `Papers.arxiv_2404_03094.coloredIFFT`, `Papers.arxiv_2404_03094.coloredIFFTLinearMap`,
  `Papers.arxiv_2404_03094.coloredIFFTEuclideanLin`,
  `Papers.arxiv_2404_03094.invDFT_hermitianExtend_eq_coloredIFFT`,
  `Papers.arxiv_2404_03094.hermitianSynthMatrix_mulVec_eq_coloredIFFT`,
  `Papers.arxiv_2404_03094.hermitianSynthMatrix_mulVec_surjective`.
* `Papers.arxiv_2404_03094.paperColoredNoiseLaw`,
  `Papers.arxiv_2404_03094.exactColoredNoiseLaw`,
  `Papers.arxiv_2404_03094.isGaussian_paperColoredNoiseLaw`,
  `Papers.arxiv_2404_03094.isGaussian_exactColoredNoiseLaw`,
  `Papers.arxiv_2404_03094.paperColoredNoiseLaw_eq_multivariateGaussian`,
  `Papers.arxiv_2404_03094.exactColoredNoiseLaw_eq_multivariateGaussian`,
  `Papers.arxiv_2404_03094.posDef_coloredSpectralCovMatrix`.
* `Papers.arxiv_2404_03094.variance_paperColoredNoiseLaw_of_odd`,
  `Papers.arxiv_2404_03094.variance_exactColoredNoiseLaw`,
  `Papers.arxiv_2404_03094.variance_paperColoredNoiseLaw_even_lt_sq`,
  `Papers.arxiv_2404_03094.counterexample_even_horizon_paperZeta_variance`.
* `Papers.arxiv_2404_03094.covariance_exactColoredNoiseLaw_three_zero_one`,
  `Papers.arxiv_2404_03094.covariance_exactColoredNoiseLaw_four_zero_one_pos`.

## Source correspondence

* `ms.tex` (`arXiv:2404.03094v1`), Section III-A
  (, lines 157--230):
  - Frequency count $N = \lfloor T/2 \rfloor + 1$, cutoff $f_{\min} = 1/N$, and power-law weight
    $(\max\{n/N, f_{\min}\})^{-\gamma}$ (lines 165--166): `numFreqSamples`, `minCutoffFreq`,
    `clampedRelFreq`, `unnormColoredVar`.
  - Equation (1) normalization $\zeta$ (line 168): `paperZeta` and `paperColoredFreqVar`, contrasted
    with the parity-aware `exactZeta` and `exactColoredFreqVar`.
  - Equations (2)--(3) Hermitian extension $Z'_T$ and iFFT synthesis $\Psi(Z_N)$ (lines 176--186):
    `coloredIFFT`, `invDFT_hermitianExtend_eq_coloredIFFT`.
  - Equations (4)--(5) matrix representation $M$ (lines 189--228): `coloredIFFTLinearMap`,
    `coloredIFFTEuclideanLin`, `hermitianSynthMatrix_mulVec_eq_coloredIFFT`.
  - Time-domain Gaussianity and time correlation (lines 161, 229): `paperColoredNoiseLaw`,
    `exactColoredNoiseLaw`, `isGaussian_paperColoredNoiseLaw`, `isGaussian_exactColoredNoiseLaw`,
    and covariance witnesses.
* `ms.tex`, Section IV-A (lines 362, 413):
  - Off-road hardware parameters $T = 250$, $\gamma_{\mathrm{steering}} = 4$, $\sigma = 0.8$:
    `counterexample_even_horizon_paperZeta_variance`.

## Formalization notes

* `ms.tex` (`arXiv:2404.03094v1`), Section III-A, Eq. (1)
  (line 168): the normalization constant $\zeta = T^{-2} N^\gamma (1 + 4 \sum_{n=1}^{N-1}
  n^{-\gamma})$ yields exact time-domain marginal variance $\sigma^2$ for all odd $T$, but for
  even $T \ge 2$ the real-valued Nyquist mode $n = T/2$ contributes $(T/2)^{-\gamma}$ rather than
  $4(T/2)^{-\gamma}$, making the resulting time-domain variance strictly less than $\sigma^2$
  (proven in `variance_paperColoredNoiseLaw_even_lt_sq` and instantiated at $T = 2$ and the
  hardware horizon $T = 250$ in `counterexample_even_horizon_paperZeta_variance`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03094

open scoped BigOperators ComplexConjugate Matrix Real ZMod

/-! ### Frequency Count, Cutoff Frequency, and Power-Law Profile -/

section FrequencyProfile

/-- Number of non-negative frequency samples `T / 2 + 1` for a discrete-time horizon `T`. -/
abbrev numFreqSamples (T : ℕ) : ℕ :=
  T / 2 + 1

/-- Definitional formula for `numFreqSamples`. -/
theorem numFreqSamples_def (T : ℕ) : numFreqSamples T = T / 2 + 1 := by rfl

/-- Evaluation formula for `numFreqSamples`. -/
@[simp, grind =]
theorem numFreqSamples_apply (T : ℕ) : numFreqSamples T = T / 2 + 1 := by rfl

/-- The number of frequency samples is always positive. -/
theorem numFreqSamples_pos (T : ℕ) : 0 < numFreqSamples T := by
  rw [numFreqSamples_apply]
  omega

/-- Cast positivity of `numFreqSamples T` in `ℝ`. -/
private lemma numFreqSamples_cast_pos (T : ℕ) : (0 : ℝ) < numFreqSamples T := by
  exact_mod_cast numFreqSamples_pos T

/-- Minimum cutoff frequency `1 / (numFreqSamples T)` ensuring positive variance at DC. -/
def minCutoffFreq (T : ℕ) : ℝ :=
  1 / (numFreqSamples T : ℝ)

/-- Definitional formula for `minCutoffFreq`. -/
theorem minCutoffFreq_def (T : ℕ) : minCutoffFreq T = 1 / (numFreqSamples T : ℝ) := by rfl

/-- Evaluation formula for `minCutoffFreq`. -/
@[simp, grind =]
theorem minCutoffFreq_apply (T : ℕ) : minCutoffFreq T = 1 / (numFreqSamples T : ℝ) := by rfl

/-- The minimum cutoff frequency is strictly positive. -/
theorem minCutoffFreq_pos (T : ℕ) : 0 < minCutoffFreq T := by
  rw [minCutoffFreq_apply]
  exact div_pos one_pos (numFreqSamples_cast_pos T)

/-- Clamped relative frequency `max (n / numFreqSamples T) (minCutoffFreq T)`. -/
def clampedRelFreq (T n : ℕ) : ℝ :=
  max ((n : ℝ) / (numFreqSamples T : ℝ)) (minCutoffFreq T)

/-- Definitional formula for `clampedRelFreq`. -/
theorem clampedRelFreq_def (T n : ℕ) :
    clampedRelFreq T n = max ((n : ℝ) / (numFreqSamples T : ℝ)) (minCutoffFreq T) := by rfl

/-- Evaluation formula for `clampedRelFreq`. -/
@[simp, grind =]
theorem clampedRelFreq_apply (T n : ℕ) :
    clampedRelFreq T n = max ((n : ℝ) / (numFreqSamples T : ℝ)) (minCutoffFreq T) := by rfl

/-- At frequency index `0`, the clamped relative frequency equals the cutoff `minCutoffFreq T`. -/
theorem clampedRelFreq_zero (T : ℕ) : clampedRelFreq T 0 = minCutoffFreq T := by
  rw [clampedRelFreq_apply]
  simp only [Nat.cast_zero, zero_div]
  exact max_eq_right (minCutoffFreq_pos T).le

/-- For every positive frequency index `1 ≤ n`, clamping is inactive. -/
theorem clampedRelFreq_of_pos (T : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    clampedRelFreq T n = (n : ℝ) / (numFreqSamples T : ℝ) := by
  rw [clampedRelFreq_apply, minCutoffFreq_apply]
  refine max_eq_left ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (numFreqSamples_cast_pos T).le

/-- The clamped relative frequency is strictly positive for all `T` and `n`. -/
theorem clampedRelFreq_pos (T n : ℕ) : 0 < clampedRelFreq T n := by
  rw [clampedRelFreq_apply]
  exact lt_of_lt_of_le (minCutoffFreq_pos T) (le_max_right _ _)

/-- The clamped relative frequency is monotone in the frequency index `n`. -/
theorem clampedRelFreq_mono (T : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    clampedRelFreq T m ≤ clampedRelFreq T n := by
  rw [clampedRelFreq_apply, clampedRelFreq_apply]
  refine max_le_max ?_ le_rfl
  exact div_le_div_of_nonneg_right (by exact_mod_cast hmn) (numFreqSamples_cast_pos T).le

/-- Within the half-spectrum `n ≤ numFreqSamples T`, the clamped relative frequency is at most
`1`. -/
theorem clampedRelFreq_le_one (T : ℕ) {n : ℕ} (hn : n ≤ numFreqSamples T) :
    clampedRelFreq T n ≤ 1 := by
  rw [clampedRelFreq_apply, minCutoffFreq_apply]
  have hNpos : (0 : ℝ) < numFreqSamples T := numFreqSamples_cast_pos T
  refine max_le ?_ ?_
  · exact (div_le_one hNpos).mpr (by exact_mod_cast hn)
  · exact (div_le_one hNpos).mpr (by exact_mod_cast numFreqSamples_pos T)

/-- Unnormalized power-law variance weight `(clampedRelFreq T n) ^ (-γ)`. -/
def unnormColoredVar (T : ℕ) (γ : ℝ) (n : ℕ) : ℝ :=
  (clampedRelFreq T n) ^ (-γ)

/-- Definitional formula for `unnormColoredVar`. -/
theorem unnormColoredVar_def (T : ℕ) (γ : ℝ) (n : ℕ) :
    unnormColoredVar T γ n = (clampedRelFreq T n) ^ (-γ) := by rfl

/-- Evaluation formula for `unnormColoredVar`. -/
@[simp, grind =]
theorem unnormColoredVar_apply (T : ℕ) (γ : ℝ) (n : ℕ) :
    unnormColoredVar T γ n = (clampedRelFreq T n) ^ (-γ) := by rfl

/-- The unnormalized power-law variance weight is strictly positive. -/
theorem unnormColoredVar_pos (T : ℕ) (γ : ℝ) (n : ℕ) : 0 < unnormColoredVar T γ n := by
  rw [unnormColoredVar_apply]
  exact Real.rpow_pos_of_pos (clampedRelFreq_pos T n) (-γ)

/-- The unnormalized power-law variance weight is non-negative. -/
theorem unnormColoredVar_nonneg (T : ℕ) (γ : ℝ) (n : ℕ) : 0 ≤ unnormColoredVar T γ n :=
  (unnormColoredVar_pos T γ n).le

/-- When the colored exponent is `γ = 0`, every frequency has unit unnormalized weight. -/
theorem unnormColoredVar_zero_eq_one (T n : ℕ) : unnormColoredVar T 0 n = 1 := by
  rw [unnormColoredVar_apply, neg_zero, Real.rpow_zero]

/-- At the DC mode `n = 0`, the unnormalized weight equals `(numFreqSamples T : ℝ) ^ γ`. -/
theorem unnormColoredVar_zero_freq (T : ℕ) (γ : ℝ) :
    unnormColoredVar T γ 0 = (numFreqSamples T : ℝ) ^ γ := by
  rw [unnormColoredVar_apply, clampedRelFreq_zero, minCutoffFreq_apply, one_div,
    Real.inv_rpow (numFreqSamples_cast_pos T).le, Real.rpow_neg (numFreqSamples_cast_pos T).le,
    inv_inv]

/-- For every positive frequency `1 ≤ n`, the unnormalized weight factors as
`(numFreqSamples T : ℝ) ^ γ * (n : ℝ) ^ (-γ)`. -/
theorem unnormColoredVar_pos_freq (T : ℕ) (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    unnormColoredVar T γ n = (numFreqSamples T : ℝ) ^ γ * (n : ℝ) ^ (-γ) := by
  have hNpos : (0 : ℝ) < numFreqSamples T := numFreqSamples_cast_pos T
  rw [unnormColoredVar_apply, clampedRelFreq_of_pos T hn, div_eq_mul_inv,
    Real.mul_rpow (Nat.cast_nonneg n) (inv_nonneg.mpr hNpos.le),
    Real.inv_rpow hNpos.le, Real.rpow_neg hNpos.le, inv_inv, mul_comm]

/-- Frequency mode `n = 1` carries the same unnormalized weight as the DC mode `n = 0`. -/
theorem unnormColoredVar_one_eq_zero_freq (T : ℕ) (γ : ℝ) :
    unnormColoredVar T γ 1 = unnormColoredVar T γ 0 := by
  rw [unnormColoredVar_pos_freq T γ le_rfl, unnormColoredVar_zero_freq, Nat.cast_one,
    Real.one_rpow, mul_one]

/-- For `0 ≤ γ`, the unnormalized power-law variance weight is antitone in the frequency index. -/
theorem unnormColoredVar_antitone_freq (T : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) {m n : ℕ} (hmn : m ≤ n) :
    unnormColoredVar T γ n ≤ unnormColoredVar T γ m := by
  rw [unnormColoredVar_apply, unnormColoredVar_apply]
  exact Real.rpow_le_rpow_of_nonpos (clampedRelFreq_pos T m) (clampedRelFreq_mono T hmn)
    (neg_nonpos.mpr hγ)

/-- Normalized by the DC weight, a positive mode `1 ≤ n` has relative power `(n : ℝ) ^ (-γ)`. -/
theorem unnormColoredVar_div_zero_eq (T : ℕ) (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    unnormColoredVar T γ n / unnormColoredVar T γ 0 = (n : ℝ) ^ (-γ) := by
  have hNpos : (0 : ℝ) < (numFreqSamples T : ℝ) ^ γ :=
    Real.rpow_pos_of_pos (numFreqSamples_cast_pos T) γ
  rw [unnormColoredVar_pos_freq T γ hn, unnormColoredVar_zero_freq,
    mul_div_cancel_left₀ _ hNpos.ne']

/-- Within the half-spectrum `n ≤ numFreqSamples T` and for `0 ≤ γ`, the unnormalized
power-law variance weight is at least `1`. -/
theorem unnormColoredVar_ge_one_of_le_numFreqSamples (T : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ}
    (hn : n ≤ numFreqSamples T) : 1 ≤ unnormColoredVar T γ n := by
  rw [unnormColoredVar_apply]
  have hle := Real.rpow_le_rpow_of_nonpos (clampedRelFreq_pos T n) (clampedRelFreq_le_one T hn)
    (neg_nonpos.mpr hγ)
  simpa only [Real.one_rpow] using hle

/-- Monotonic high-frequency attenuation: increasing `γ` never increases the DC-normalized power
of any positive mode `1 ≤ n`. -/
theorem unnormColoredVar_rel_antitone_exp (T : ℕ) {γ₁ γ₂ : ℝ} {n : ℕ} (hn1 : 1 ≤ n)
    (hγ : γ₁ ≤ γ₂) :
    unnormColoredVar T γ₂ n / unnormColoredVar T γ₂ 0 ≤
      unnormColoredVar T γ₁ n / unnormColoredVar T γ₁ 0 := by
  rw [unnormColoredVar_div_zero_eq T γ₂ hn1, unnormColoredVar_div_zero_eq T γ₁ hn1]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (neg_le_neg hγ)

/-- Strict high-frequency attenuation: strictly increasing `γ` strictly decreases the
DC-normalized power of every harmonic `2 ≤ n`. -/
theorem unnormColoredVar_rel_strictAnti_exp (T : ℕ) {γ₁ γ₂ : ℝ} {n : ℕ} (hn2 : 2 ≤ n)
    (hγ : γ₁ < γ₂) :
    unnormColoredVar T γ₂ n / unnormColoredVar T γ₂ 0 <
      unnormColoredVar T γ₁ n / unnormColoredVar T γ₁ 0 := by
  have hn1 : 1 ≤ n := by omega
  rw [unnormColoredVar_div_zero_eq T γ₂ hn1, unnormColoredVar_div_zero_eq T γ₁ hn1]
  exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n)) (neg_lt_neg hγ)

end FrequencyProfile

/-! ### Paper Normalization vs. Parity-Aware Exact Normalization -/

section Normalization

/-- Paper normalization constant `ζ = T ^ (-2) * N ^ γ * (1 + 4 * ∑ n ∈ Ico 1 N, n ^ (-γ))`. -/
def paperZeta (T : ℕ) (γ : ℝ) : ℝ :=
  (T : ℝ) ^ (-2 : ℤ) * (numFreqSamples T : ℝ) ^ γ *
    (1 + 4 * ∑ n ∈ Finset.Ico 1 (numFreqSamples T), (n : ℝ) ^ (-γ))

/-- Definitional formula for `paperZeta`. -/
theorem paperZeta_def (T : ℕ) (γ : ℝ) :
    paperZeta T γ = (T : ℝ) ^ (-2 : ℤ) * (numFreqSamples T : ℝ) ^ γ *
      (1 + 4 * ∑ n ∈ Finset.Ico 1 (numFreqSamples T), (n : ℝ) ^ (-γ)) := by rfl

/-- Evaluation formula for `paperZeta`. -/
@[simp, grind =]
theorem paperZeta_apply (T : ℕ) (γ : ℝ) :
    paperZeta T γ = (T : ℝ) ^ (-2 : ℤ) * (numFreqSamples T : ℝ) ^ γ *
      (1 + 4 * ∑ n ∈ Finset.Ico 1 (numFreqSamples T), (n : ℝ) ^ (-γ)) := by rfl

/-- For every positive horizon `0 < T`, `paperZeta T γ` is strictly positive. -/
theorem paperZeta_pos {T : ℕ} (hT : 0 < T) (γ : ℝ) : 0 < paperZeta T γ := by
  rw [paperZeta_apply]
  have hTpos : (0 : ℝ) < (T : ℝ) ^ (-2 : ℤ) := zpow_pos (by exact_mod_cast hT) (-2)
  have hNpos : (0 : ℝ) < (numFreqSamples T : ℝ) ^ γ :=
    Real.rpow_pos_of_pos (numFreqSamples_cast_pos T) γ
  have hsum : 0 ≤ ∑ n ∈ Finset.Ico 1 (numFreqSamples T), (n : ℝ) ^ (-γ) :=
    Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-γ)
  positivity

/-- For all horizons `T` (including `T = 0`), `paperZeta T γ` is non-negative. -/
theorem paperZeta_nonneg (T : ℕ) (γ : ℝ) : 0 ≤ paperZeta T γ := by
  rcases eq_or_ne T 0 with rfl | hTne
  · simp [paperZeta_apply]
  · exact (paperZeta_pos (Nat.pos_of_ne_zero hTne) γ).le

/-- Frequency-domain variance profile scaled by `paperZeta`. -/
def paperColoredFreqVar (T : ℕ) (γ σ : ℝ) (n : ℕ) : ℝ :=
  unnormColoredVar T γ n * (σ ^ 2 / paperZeta T γ)

/-- Definitional formula for `paperColoredFreqVar`. -/
theorem paperColoredFreqVar_def (T : ℕ) (γ σ : ℝ) (n : ℕ) :
    paperColoredFreqVar T γ σ n = unnormColoredVar T γ n * (σ ^ 2 / paperZeta T γ) := by rfl

/-- Evaluation formula for `paperColoredFreqVar`. -/
@[simp, grind =]
theorem paperColoredFreqVar_apply (T : ℕ) (γ σ : ℝ) (n : ℕ) :
    paperColoredFreqVar T γ σ n = unnormColoredVar T γ n * (σ ^ 2 / paperZeta T γ) := by rfl

/-- `paperColoredFreqVar` is non-negative for all parameters. -/
theorem paperColoredFreqVar_nonneg (T : ℕ) (γ σ : ℝ) (n : ℕ) :
    0 ≤ paperColoredFreqVar T γ σ n := by
  rw [paperColoredFreqVar_apply]
  exact mul_nonneg (unnormColoredVar_nonneg T γ n)
    (div_nonneg (sq_nonneg σ) (paperZeta_nonneg T γ))

/-- For `0 < T` and `σ ≠ 0`, `paperColoredFreqVar` is strictly positive at every frequency. -/
theorem paperColoredFreqVar_pos {T : ℕ} (hT : 0 < T) (γ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (n : ℕ) :
    0 < paperColoredFreqVar T γ σ n := by
  rw [paperColoredFreqVar_apply]
  exact mul_pos (unnormColoredVar_pos T γ n) (div_pos (sq_pos_of_ne_zero hσ) (paperZeta_pos hT γ))

/-- Parity-aware exact normalization constant matching the time-domain diagonal variance for both
even and odd horizons `T`. -/
def exactZeta (T : ℕ) (γ : ℝ) : ℝ :=
  (T : ℝ) ^ (-2 : ℤ) * (numFreqSamples T : ℝ) ^ γ *
    (1 + 4 * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2), (n : ℝ) ^ (-γ) +
      if Even T then ((T / 2 : ℕ) : ℝ) ^ (-γ) else 0)

/-- Definitional formula for `exactZeta`. -/
theorem exactZeta_def (T : ℕ) (γ : ℝ) :
    exactZeta T γ = (T : ℝ) ^ (-2 : ℤ) * (numFreqSamples T : ℝ) ^ γ *
      (1 + 4 * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2), (n : ℝ) ^ (-γ) +
        if Even T then ((T / 2 : ℕ) : ℝ) ^ (-γ) else 0) := by rfl

/-- Evaluation formula for `exactZeta`. -/
@[simp, grind =]
theorem exactZeta_apply (T : ℕ) (γ : ℝ) :
    exactZeta T γ = (T : ℝ) ^ (-2 : ℤ) * (numFreqSamples T : ℝ) ^ γ *
      (1 + 4 * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2), (n : ℝ) ^ (-γ) +
        if Even T then ((T / 2 : ℕ) : ℝ) ^ (-γ) else 0) := by rfl

/-- For every positive horizon `0 < T`, `exactZeta T γ` is strictly positive. -/
theorem exactZeta_pos {T : ℕ} (hT : 0 < T) (γ : ℝ) : 0 < exactZeta T γ := by
  rw [exactZeta_apply]
  have hTpos : (0 : ℝ) < (T : ℝ) ^ (-2 : ℤ) := zpow_pos (by exact_mod_cast hT) (-2)
  have hNpos : (0 : ℝ) < (numFreqSamples T : ℝ) ^ γ :=
    Real.rpow_pos_of_pos (numFreqSamples_cast_pos T) γ
  have hsum : 0 ≤ ∑ n ∈ Finset.Ico 1 ((T + 1) / 2), (n : ℝ) ^ (-γ) :=
    Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) (-γ)
  have hnyq : 0 ≤ if Even T then ((T / 2 : ℕ) : ℝ) ^ (-γ) else 0 := by
    split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) (-γ)
    · exact le_rfl
  positivity

/-- For all horizons `T` (including `T = 0`), `exactZeta T γ` is non-negative. -/
theorem exactZeta_nonneg (T : ℕ) (γ : ℝ) : 0 ≤ exactZeta T γ := by
  rcases eq_or_ne T 0 with rfl | hTne
  · simp [exactZeta_apply]
  · exact (exactZeta_pos (Nat.pos_of_ne_zero hTne) γ).le

/-- Frequency-domain variance profile scaled by the parity-aware exact normalization `exactZeta`. -/
def exactColoredFreqVar (T : ℕ) (γ σ : ℝ) (n : ℕ) : ℝ :=
  unnormColoredVar T γ n * (σ ^ 2 / exactZeta T γ)

/-- Definitional formula for `exactColoredFreqVar`. -/
theorem exactColoredFreqVar_def (T : ℕ) (γ σ : ℝ) (n : ℕ) :
    exactColoredFreqVar T γ σ n = unnormColoredVar T γ n * (σ ^ 2 / exactZeta T γ) := by rfl

/-- Evaluation formula for `exactColoredFreqVar`. -/
@[simp, grind =]
theorem exactColoredFreqVar_apply (T : ℕ) (γ σ : ℝ) (n : ℕ) :
    exactColoredFreqVar T γ σ n = unnormColoredVar T γ n * (σ ^ 2 / exactZeta T γ) := by rfl

/-- `exactColoredFreqVar` is non-negative for all parameters. -/
theorem exactColoredFreqVar_nonneg (T : ℕ) (γ σ : ℝ) (n : ℕ) :
    0 ≤ exactColoredFreqVar T γ σ n := by
  rw [exactColoredFreqVar_apply]
  exact mul_nonneg (unnormColoredVar_nonneg T γ n)
    (div_nonneg (sq_nonneg σ) (exactZeta_nonneg T γ))

/-- For `0 < T` and `σ ≠ 0`, `exactColoredFreqVar` is strictly positive at every frequency. -/
theorem exactColoredFreqVar_pos {T : ℕ} (hT : 0 < T) (γ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (n : ℕ) :
    0 < exactColoredFreqVar T γ σ n := by
  rw [exactColoredFreqVar_apply]
  exact mul_pos (unnormColoredVar_pos T γ n) (div_pos (sq_pos_of_ne_zero hσ) (exactZeta_pos hT γ))

/-- For every odd horizon `T`, `paperZeta T γ` coincides with `exactZeta T γ`. -/
theorem paperZeta_eq_exactZeta_of_odd {T : ℕ} (hT : Odd T) (γ : ℝ) :
    paperZeta T γ = exactZeta T γ := by
  have hnotEven : ¬ Even T := Nat.not_even_iff_odd.mpr hT
  have hIco : (T + 1) / 2 = numFreqSamples T := by
    rw [numFreqSamples_apply]
    obtain ⟨k, rfl⟩ := hT; omega
  rw [paperZeta_apply, exactZeta_apply, hIco]
  simp only [hnotEven, ite_false, add_zero]

/-- For every positive even horizon `T`, `paperZeta T γ` exceeds `exactZeta T γ` by three times the
Nyquist contribution. -/
theorem paperZeta_sub_exactZeta_of_even {T : ℕ} (hTe : Even T) (hT : 0 < T) (γ : ℝ) :
    paperZeta T γ - exactZeta T γ =
      3 * (T : ℝ) ^ (-2 : ℤ) * (numFreqSamples T : ℝ) ^ γ * ((T / 2 : ℕ) : ℝ) ^ (-γ) := by
  obtain ⟨k, rfl⟩ := hTe
  have hkpos : 1 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  have hhalf : (k + k + 1) / 2 = k := by omega
  have hN : numFreqSamples (k + k) = k + 1 := by rw [numFreqSamples_apply]; omega
  rw [paperZeta_apply, exactZeta_apply, hN, hhalf, hdiv, Finset.sum_Ico_succ_top hkpos]
  simp only [show Even (k + k) from ⟨k, rfl⟩, ite_true]
  ring

/-- For every positive even horizon `T`, `exactZeta T γ < paperZeta T γ`. -/
theorem exactZeta_lt_paperZeta_of_even {T : ℕ} (hTe : Even T) (hT : 0 < T) (γ : ℝ) :
    exactZeta T γ < paperZeta T γ := by
  have hdiff := paperZeta_sub_exactZeta_of_even hTe hT γ
  have hTpos : (0 : ℝ) < (T : ℝ) ^ (-2 : ℤ) := zpow_pos (by exact_mod_cast hT) (-2)
  have hNpos : (0 : ℝ) < (numFreqSamples T : ℝ) ^ γ :=
    Real.rpow_pos_of_pos (numFreqSamples_cast_pos T) γ
  have hhalf_pos : 0 < T / 2 := by obtain ⟨k, rfl⟩ := hTe; omega
  have hNyq : (0 : ℝ) < ((T / 2 : ℕ) : ℝ) ^ (-γ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hhalf_pos) (-γ)
  have hpos : 0 < paperZeta T γ - exactZeta T γ := by rw [hdiff]; positivity
  linarith

/-- For every horizon `T`, `exactZeta T γ ≤ paperZeta T γ`. -/
theorem exactZeta_le_paperZeta (T : ℕ) (γ : ℝ) : exactZeta T γ ≤ paperZeta T γ := by
  rcases eq_or_ne T 0 with rfl | hTne
  · simp [exactZeta_apply, paperZeta_apply]
  · by_cases hTe : Even T
    · exact (exactZeta_lt_paperZeta_of_even hTe (Nat.pos_of_ne_zero hTne) γ).le
    · rw [paperZeta_eq_exactZeta_of_odd (Nat.not_even_iff_odd.mp hTe) γ]

/-- Diagonal spectral covariance of `unnormColoredVar T γ` equals `exactZeta T γ` for `0 < T`. -/
theorem hermitianSpectralCov_unnormColoredVar_diag {T : ℕ} (hT : 0 < T) (γ : ℝ) (t : Fin T) :
    ZMod.hermitianSpectralCov T (unnormColoredVar T γ) t t = exactZeta T γ := by
  rw [ZMod.hermitianSpectralCov_diag, exactZeta_apply]
  have hsum :
      ∑ n ∈ Finset.Ico 1 ((T + 1) / 2), unnormColoredVar T γ n =
        (numFreqSamples T : ℝ) ^ γ * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2), (n : ℝ) ^ (-γ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn ↦ unnormColoredVar_pos_freq T γ (Finset.mem_Ico.mp hn).1
  have hnyq :
      (if Even T then unnormColoredVar T γ (T / 2) else 0) =
        if Even T then (numFreqSamples T : ℝ) ^ γ * ((T / 2 : ℕ) : ℝ) ^ (-γ) else 0 := by
    split_ifs with hTe
    · exact unnormColoredVar_pos_freq T γ (by obtain ⟨k, rfl⟩ := hTe; omega)
    · rfl
  rw [unnormColoredVar_zero_freq, hsum, hnyq]
  split_ifs <;> ring

private lemma hermitianSpectralCov_const_mul (T : ℕ) (c : ℝ) (v : ℕ → ℝ) (s t : Fin T) :
    ZMod.hermitianSpectralCov T (fun n ↦ c * v n) s t = c * ZMod.hermitianSpectralCov T v s t := by
  rw [ZMod.hermitianSpectralCov_apply, ZMod.hermitianSpectralCov_apply]
  have hsum :
      ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
        (c * v n) * Real.cos (2 * Real.pi * n * ((t.val : ℤ) - s.val) / T) =
      c * ∑ n ∈ Finset.Ico 1 ((T + 1) / 2),
        v n * Real.cos (2 * Real.pi * n * ((t.val : ℤ) - s.val) / T) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum]
  split_ifs <;> ring

/-- Under `exactColoredFreqVar`, the diagonal time-domain spectral covariance equals `σ ^ 2` for
every positive horizon `T`. -/
theorem hermitianSpectralCov_exactColoredFreqVar_diag {T : ℕ} (hT : 0 < T) (γ σ : ℝ)
    (t : Fin T) :
    ZMod.hermitianSpectralCov T (exactColoredFreqVar T γ σ) t t = σ ^ 2 := by
  have hprof : exactColoredFreqVar T γ σ =
      fun n ↦ (σ ^ 2 / exactZeta T γ) * unnormColoredVar T γ n := by
    funext n; rw [exactColoredFreqVar_apply]; ring
  rw [hprof, hermitianSpectralCov_const_mul, hermitianSpectralCov_unnormColoredVar_diag hT γ t,
    div_mul_cancel₀ _ (exactZeta_pos hT γ).ne']

/-- Under `paperColoredFreqVar`, the diagonal time-domain spectral covariance equals
`σ ^ 2 * (exactZeta T γ / paperZeta T γ)` for every positive horizon `T`. -/
theorem hermitianSpectralCov_paperColoredFreqVar_diag {T : ℕ} (hT : 0 < T) (γ σ : ℝ)
    (t : Fin T) :
    ZMod.hermitianSpectralCov T (paperColoredFreqVar T γ σ) t t =
      σ ^ 2 * (exactZeta T γ / paperZeta T γ) := by
  have hprof : paperColoredFreqVar T γ σ =
      fun n ↦ (σ ^ 2 / paperZeta T γ) * unnormColoredVar T γ n := by
    funext n; rw [paperColoredFreqVar_apply]; ring
  rw [hprof, hermitianSpectralCov_const_mul, hermitianSpectralCov_unnormColoredVar_diag hT γ t]
  ring

end Normalization

/-! ### Hermitian Extension, iFFT Synthesis, and Surjective Synthesis Matrix -/

section Synthesis

/-- Real-valued colored-noise synthesis map taking a half-spectrum `Z : Fin (numFreqSamples T) → ℂ`
to its real trigonometric time-domain trajectory. -/
def coloredIFFT (T : ℕ) (Z : Fin (numFreqSamples T) → ℂ) : Fin T → ℝ :=
  ZMod.hermitianInvDFTReal T Z

/-- Function-level definitional formula for `coloredIFFT`. -/
theorem coloredIFFT_def (T : ℕ) (Z : Fin (numFreqSamples T) → ℂ) :
    coloredIFFT T Z = ZMod.hermitianInvDFTReal T Z := by rfl

/-- Pointwise evaluation formula for `coloredIFFT`. -/
@[simp, grind =]
theorem coloredIFFT_apply (T : ℕ) (Z : Fin (numFreqSamples T) → ℂ) (t : Fin T) :
    coloredIFFT T Z t = ZMod.hermitianInvDFTReal T Z t := by rfl

/-- Real-linear map realizing trigonometric synthesis on packed Hermitian frequency coordinates. -/
def coloredIFFTLinearMap (T : ℕ) : (ZMod.HermitianFreqCoord T → ℝ) →ₗ[ℝ] (Fin T → ℝ) :=
  Matrix.mulVecLin (ZMod.hermitianSynthMatrix T)

/-- Definitional formula for `coloredIFFTLinearMap`. -/
theorem coloredIFFTLinearMap_def (T : ℕ) :
    coloredIFFTLinearMap T = Matrix.mulVecLin (ZMod.hermitianSynthMatrix T) := by rfl

/-- Evaluation formula for `coloredIFFTLinearMap`. -/
@[simp, grind =]
theorem coloredIFFTLinearMap_apply (T : ℕ) (v : ZMod.HermitianFreqCoord T → ℝ) :
    coloredIFFTLinearMap T v = (ZMod.hermitianSynthMatrix T).mulVec v := by rfl

/-- Euclidean-space linear map realizing trigonometric synthesis from packed frequency coordinates
to time-domain trajectories. -/
def coloredIFFTEuclideanLin (T : ℕ) :
    EuclideanSpace ℝ (ZMod.HermitianFreqCoord T) →ₗ[ℝ] EuclideanSpace ℝ (Fin T) :=
  (ZMod.hermitianSynthMatrix T).toEuclideanLin

/-- Definitional formula for `coloredIFFTEuclideanLin`. -/
theorem coloredIFFTEuclideanLin_def (T : ℕ) :
    coloredIFFTEuclideanLin T = (ZMod.hermitianSynthMatrix T).toEuclideanLin := by rfl

/-- Evaluation formula for `coloredIFFTEuclideanLin`. -/
@[simp, grind =]
theorem coloredIFFTEuclideanLin_apply (T : ℕ)
    (v : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) :
    coloredIFFTEuclideanLin T v = (ZMod.hermitianSynthMatrix T).toEuclideanLin v := by rfl

/-- When DC and (for even `T`) Nyquist frequency entries are real, the inverse DFT of the Hermitian
extension `ZMod.hermitianExtend T Z` equals `coloredIFFT T Z` embedded in `ℂ`. -/
theorem invDFT_hermitianExtend_eq_coloredIFFT {T : ℕ} [NeZero T]
    (Z : Fin (numFreqSamples T) → ℂ) (h0 : (Z 0).im = 0)
    (hHalf : Even T → (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).im = 0) (t : Fin T) :
    ZMod.dft.symm (ZMod.hermitianExtend T Z) (t.val : ZMod T) = (coloredIFFT T Z t : ℂ) :=
  ZMod.invDFT_hermitianExtend_eq_ofReal Z h0 hHalf t

/-- Multiplying `ZMod.hermitianSynthMatrix T` by the packed frequency vector
`ZMod.packHermitianFreq T Z` reproduces `coloredIFFT T Z`. -/
theorem hermitianSynthMatrix_mulVec_eq_coloredIFFT (T : ℕ) (Z : Fin (numFreqSamples T) → ℂ) :
    (ZMod.hermitianSynthMatrix T).mulVec (ZMod.packHermitianFreq T Z) = coloredIFFT T Z :=
  ZMod.hermitianSynthMatrix_mulVec_pack T Z

private lemma packHermitianFreq_add (T : ℕ) (Z₁ Z₂ : Fin (T / 2 + 1) → ℂ) :
    ZMod.packHermitianFreq T (Z₁ + Z₂) =
      ZMod.packHermitianFreq T Z₁ + ZMod.packHermitianFreq T Z₂ := by
  ext j
  simp only [Pi.add_apply, ZMod.packHermitianFreq_apply]
  rcases j with ⟨⟩ | (⟨k, b⟩ | ⟨⟩)
  · simp
  · cases b <;> simp
  · simp

private lemma packHermitianFreq_smul_real (T : ℕ) (c : ℝ) (Z : Fin (T / 2 + 1) → ℂ) :
    ZMod.packHermitianFreq T (c • Z) = c • ZMod.packHermitianFreq T Z := by
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, ZMod.packHermitianFreq_apply]
  rcases j with ⟨⟩ | (⟨k, b⟩ | ⟨⟩)
  · simp [Complex.real_smul]
  · cases b <;> simp [Complex.real_smul]
  · simp [Complex.real_smul]

/-- Additivity of `coloredIFFT` on half-spectra. -/
theorem coloredIFFT_add (T : ℕ) (Z₁ Z₂ : Fin (numFreqSamples T) → ℂ) :
    coloredIFFT T (Z₁ + Z₂) = coloredIFFT T Z₁ + coloredIFFT T Z₂ := by
  rw [← hermitianSynthMatrix_mulVec_eq_coloredIFFT, packHermitianFreq_add, Matrix.mulVec_add,
    hermitianSynthMatrix_mulVec_eq_coloredIFFT, hermitianSynthMatrix_mulVec_eq_coloredIFFT]

/-- Real homogeneity of `coloredIFFT` on half-spectra. -/
theorem coloredIFFT_smul (T : ℕ) (c : ℝ) (Z : Fin (numFreqSamples T) → ℂ) :
    coloredIFFT T (c • Z) = c • coloredIFFT T Z := by
  rw [← hermitianSynthMatrix_mulVec_eq_coloredIFFT, packHermitianFreq_smul_real, Matrix.mulVec_smul,
    hermitianSynthMatrix_mulVec_eq_coloredIFFT]

/-- Value of `coloredIFFT` at the zero half-spectrum. -/
theorem coloredIFFT_zero (T : ℕ) : coloredIFFT T 0 = 0 := by
  simpa only [zero_smul] using coloredIFFT_smul T 0 0

/-- The Hermitian trigonometric synthesis matrix `ZMod.hermitianSynthMatrix T` has surjective
`mulVec` onto `Fin T → ℝ` for every `T : ℕ`. -/
theorem hermitianSynthMatrix_mulVec_surjective (T : ℕ) :
    Function.Surjective (ZMod.hermitianSynthMatrix T).mulVec := by
  intro x
  rcases eq_or_ne T 0 with rfl | hTne
  · refine ⟨0, by ext t; exact Fin.elim0 t⟩
  have : NeZero T := ⟨hTne⟩
  let xC : ZMod T → ℂ := fun t ↦ (x ⟨t.val, ZMod.val_lt t⟩ : ℂ)
  let Zfull : ZMod T → ℂ := ZMod.dft xC
  let Z : Fin (T / 2 + 1) → ℂ := fun k ↦ Zfull (k.val : ZMod T)
  have hZfull : ZMod.IsHermitianFreq Zfull :=
    ZMod.dft_real_isHermitianFreq fun _ ↦ Complex.ofReal_im _
  have h0 : (Z 0).im = 0 := by
    change (Zfull ((0 : ℕ) : ZMod T)).im = 0
    simpa only [Nat.cast_zero] using ZMod.isHermitianFreq_im_zero_at_zero hZfull
  have hHalf : Even T → (Z ⟨T / 2, Nat.lt_succ_self (T / 2)⟩).im = 0 :=
    fun hTe ↦ ZMod.isHermitianFreq_im_zero_at_half hZfull hTe
  have hExt : ZMod.hermitianExtend T Z = Zfull := by
    ext n; rw [ZMod.hermitianExtend_apply]
    split_ifs with hn
    · simp [Z]
    · have hn_lt : n.val < T := ZMod.val_lt n
      have hneg : ((T - n.val : ℕ) : ZMod T) = -n := by
        rw [eq_neg_iff_add_eq_zero]
        have hcast : ((T - n.val : ℕ) : ZMod T) + n = ((T - n.val + n.val : ℕ) : ZMod T) := by
          push_cast; simp only [ZMod.natCast_zmod_val]
        rw [hcast, Nat.sub_add_cancel hn_lt.le, ZMod.natCast_self]
      change star (Zfull ((T - n.val : ℕ) : ZMod T)) = Zfull n
      rw [hneg, (ZMod.isHermitianFreq_iff Zfull).mp hZfull n, star_star]
  have hIFFT : coloredIFFT T Z = x := by
    ext t; apply Complex.ofReal_injective
    rw [← invDFT_hermitianExtend_eq_coloredIFFT Z h0 hHalf t, hExt]
    change ZMod.dft.symm (ZMod.dft xC) (t.val : ZMod T) = (x t : ℂ)
    rw [LinearEquiv.symm_apply_apply]
    have hidx : (⟨(t.val : ZMod T).val, ZMod.val_lt (t.val : ZMod T)⟩ : Fin T) = t :=
      Fin.ext (ZMod.val_natCast_of_lt t.isLt)
    change (x ⟨(t.val : ZMod T).val, ZMod.val_lt (t.val : ZMod T)⟩ : ℂ) = (x t : ℂ)
    rw [hidx]
  refine ⟨ZMod.packHermitianFreq T Z, ?_⟩
  rw [hermitianSynthMatrix_mulVec_eq_coloredIFFT, hIFFT]

/-- For every strictly positive frequency variance profile `v`, the circulant spectral covariance
matrix `ZMod.hermitianSpectralCovMatrix T v` is positive definite. -/
theorem posDef_hermitianSpectralCovMatrix (T : ℕ) {v : ℕ → ℝ} (hv : ∀ n, 0 < v n) :
    (ZMod.hermitianSpectralCovMatrix T v).PosDef := by
  have hd_pos : ∀ j, 0 < ZMod.packHermitianVar T v j := fun j ↦ by
    rw [ZMod.packHermitianVar_apply]
    rcases j with ⟨⟩ | (⟨k, _⟩ | ⟨⟩)
    · exact hv 0
    · exact hv ((k : ℕ) + 1)
    · exact hv (T / 2)
  have hinj : Function.Injective (ZMod.hermitianSynthMatrix T).vecMul := by
    intro x y hxy
    have hxy' : x ᵥ* ZMod.hermitianSynthMatrix T = y ᵥ* ZMod.hermitianSynthMatrix T := hxy
    have hzero : (ZMod.hermitianSynthMatrix T).vecMul (x - y) = 0 := by
      rw [Matrix.sub_vecMul, hxy', sub_self]
    obtain ⟨w, hw⟩ := hermitianSynthMatrix_mulVec_surjective T (x - y)
    have hdot : (x - y) ⬝ᵥ (x - y) = 0 := by
      calc (x - y) ⬝ᵥ (x - y)
        _ = (x - y) ⬝ᵥ (ZMod.hermitianSynthMatrix T).mulVec w := by rw [hw]
        _ = (ZMod.hermitianSynthMatrix T).vecMul (x - y) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
        _ = 0 := by rw [hzero, zero_dotProduct]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)
  rw [← ZMod.hermitianSynthMatrix_mul_diagonal_mul_transpose]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hd_pos).mul_mul_conjTranspose_same hinj

/-- Positive definiteness of the paper spectral covariance matrix when `0 < T` and `σ ≠ 0`. -/
theorem posDef_paperSpectralCovMatrix {T : ℕ} (hT : 0 < T) (γ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (ZMod.hermitianSpectralCovMatrix T (paperColoredFreqVar T γ σ)).PosDef :=
  posDef_hermitianSpectralCovMatrix T fun n ↦ paperColoredFreqVar_pos hT γ hσ n

/-- Positive definiteness of the exact colored spectral covariance matrix when `0 < T` and
`σ ≠ 0`. -/
theorem posDef_coloredSpectralCovMatrix {T : ℕ} (hT : 0 < T) (γ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (ZMod.hermitianSpectralCovMatrix T (exactColoredFreqVar T γ σ)).PosDef :=
  posDef_hermitianSpectralCovMatrix T fun n ↦ exactColoredFreqVar_pos hT γ hσ n

end Synthesis

/-! ### Colored Noise Probability Measures, Gaussianity, and Variance Analysis -/

section Probability

/-- Time-domain colored-noise probability measure generated by pushing forward a frequency-domain
Gaussian with variance profile `paperColoredFreqVar T γ σ` through the real iFFT synthesis map. -/
def paperColoredNoiseLaw (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin T)) :=
  (ProbabilityTheory.multivariateGaussian μ_freq
    (Matrix.diagonal (ZMod.packHermitianVar T (paperColoredFreqVar T γ σ)))).map
      (ZMod.hermitianSynthMatrix T).toEuclideanLin

/-- Definitional formula for `paperColoredNoiseLaw`. -/
theorem paperColoredNoiseLaw_def (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) :
    paperColoredNoiseLaw T μ_freq γ σ =
      (ProbabilityTheory.multivariateGaussian μ_freq
        (Matrix.diagonal (ZMod.packHermitianVar T (paperColoredFreqVar T γ σ)))).map
          (ZMod.hermitianSynthMatrix T).toEuclideanLin := by rfl

/-- Time-domain colored-noise probability measure generated with the parity-aware variance profile
`exactColoredFreqVar T γ σ`. -/
def exactColoredNoiseLaw (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin T)) :=
  (ProbabilityTheory.multivariateGaussian μ_freq
    (Matrix.diagonal (ZMod.packHermitianVar T (exactColoredFreqVar T γ σ)))).map
      (ZMod.hermitianSynthMatrix T).toEuclideanLin

/-- Definitional formula for `exactColoredNoiseLaw`. -/
theorem exactColoredNoiseLaw_def (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) :
    exactColoredNoiseLaw T μ_freq γ σ =
      (ProbabilityTheory.multivariateGaussian μ_freq
        (Matrix.diagonal (ZMod.packHermitianVar T (exactColoredFreqVar T γ σ)))).map
          (ZMod.hermitianSynthMatrix T).toEuclideanLin := by rfl

/-- `paperColoredNoiseLaw` is a Gaussian probability measure in the time domain. -/
instance isGaussian_paperColoredNoiseLaw (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) :
    ProbabilityTheory.IsGaussian (paperColoredNoiseLaw T μ_freq γ σ) :=
  ProbabilityTheory.isGaussian_hermitianSynth T μ_freq (paperColoredFreqVar_nonneg T γ σ)

/-- `exactColoredNoiseLaw` is a Gaussian probability measure in the time domain. -/
instance isGaussian_exactColoredNoiseLaw (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) :
    ProbabilityTheory.IsGaussian (exactColoredNoiseLaw T μ_freq γ σ) :=
  ProbabilityTheory.isGaussian_hermitianSynth T μ_freq (exactColoredFreqVar_nonneg T γ σ)

/-- `paperColoredNoiseLaw` equals the multivariate Gaussian on `EuclideanSpace ℝ (Fin T)` with
transformed mean and circulant covariance `ZMod.hermitianSpectralCovMatrix`. -/
theorem paperColoredNoiseLaw_eq_multivariateGaussian (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) :
    paperColoredNoiseLaw T μ_freq γ σ =
      ProbabilityTheory.multivariateGaussian
        ((ZMod.hermitianSynthMatrix T).toEuclideanLin μ_freq)
        (ZMod.hermitianSpectralCovMatrix T (paperColoredFreqVar T γ σ)) :=
  ProbabilityTheory.map_hermitianSynth_multivariateGaussian T μ_freq
    (paperColoredFreqVar_nonneg T γ σ)

/-- `exactColoredNoiseLaw` equals the multivariate Gaussian on `EuclideanSpace ℝ (Fin T)` with
transformed mean and circulant covariance `ZMod.hermitianSpectralCovMatrix`. -/
theorem exactColoredNoiseLaw_eq_multivariateGaussian (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) :
    exactColoredNoiseLaw T μ_freq γ σ =
      ProbabilityTheory.multivariateGaussian
        ((ZMod.hermitianSynthMatrix T).toEuclideanLin μ_freq)
        (ZMod.hermitianSpectralCovMatrix T (exactColoredFreqVar T γ σ)) :=
  ProbabilityTheory.map_hermitianSynth_multivariateGaussian T μ_freq
    (exactColoredFreqVar_nonneg T γ σ)

/-- Time-`t` marginal of `paperColoredNoiseLaw` is a real Gaussian with exact variance formula. -/
theorem measurePreserving_eval_paperColoredNoiseLaw (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) (t : Fin T) :
    MeasureTheory.MeasurePreserving (fun z : EuclideanSpace ℝ (Fin T) ↦ z t)
      (paperColoredNoiseLaw T μ_freq γ σ)
      (ProbabilityTheory.gaussianReal
        (((ZMod.hermitianSynthMatrix T).toEuclideanLin μ_freq) t)
        (ZMod.hermitianSpectralCov T (paperColoredFreqVar T γ σ) t t).toNNReal) :=
  ProbabilityTheory.measurePreserving_eval_hermitianSynth T μ_freq
    (paperColoredFreqVar_nonneg T γ σ) t

/-- Time-`t` marginal of `exactColoredNoiseLaw` is a real Gaussian with variance `σ ^ 2` when
`0 < T`. -/
theorem measurePreserving_eval_exactColoredNoiseLaw {T : ℕ} (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) (t : Fin T) :
    MeasureTheory.MeasurePreserving (fun z : EuclideanSpace ℝ (Fin T) ↦ z t)
      (exactColoredNoiseLaw T μ_freq γ σ)
      (ProbabilityTheory.gaussianReal
        (((ZMod.hermitianSynthMatrix T).toEuclideanLin μ_freq) t) (σ ^ 2).toNNReal) := by
  rw [exactColoredNoiseLaw_def]
  simpa only [hermitianSpectralCov_exactColoredFreqVar_diag hT γ σ t] using
    ProbabilityTheory.measurePreserving_eval_hermitianSynth T μ_freq
      (exactColoredFreqVar_nonneg T γ σ) t

/-- Exact time-domain coordinate variance under `paperColoredNoiseLaw`. -/
theorem variance_paperColoredNoiseLaw_eq {T : ℕ} (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) (t : Fin T) :
    ProbabilityTheory.variance (fun z : EuclideanSpace ℝ (Fin T) ↦ z t)
        (paperColoredNoiseLaw T μ_freq γ σ) = σ ^ 2 * (exactZeta T γ / paperZeta T γ) := by
  rw [paperColoredNoiseLaw_def,
    ProbabilityTheory.variance_eval_hermitianSynth T μ_freq (paperColoredFreqVar_nonneg T γ σ) t,
    hermitianSpectralCov_paperColoredFreqVar_diag hT γ σ t]

/-- Odd-horizon variance theorem: when `Odd T`, the paper normalization `paperZeta` matches
`exactZeta` and produces exact time-domain coordinate variance `σ ^ 2`. -/
theorem variance_paperColoredNoiseLaw_of_odd {T : ℕ} (hT : Odd T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) (t : Fin T) :
    ProbabilityTheory.variance (fun z : EuclideanSpace ℝ (Fin T) ↦ z t)
        (paperColoredNoiseLaw T μ_freq γ σ) = σ ^ 2 := by
  have hTpos : 0 < T := by obtain ⟨k, rfl⟩ := hT; omega
  rw [variance_paperColoredNoiseLaw_eq hTpos μ_freq γ σ t,
    paperZeta_eq_exactZeta_of_odd hT γ, div_self (exactZeta_pos hTpos γ).ne', mul_one]

/-- Repaired all-horizon variance theorem: for every `0 < T` (both even and odd),
`exactColoredNoiseLaw` achieves exact time-domain coordinate variance `σ ^ 2`. -/
theorem variance_exactColoredNoiseLaw {T : ℕ} (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) (t : Fin T) :
    ProbabilityTheory.variance (fun z : EuclideanSpace ℝ (Fin T) ↦ z t)
        (exactColoredNoiseLaw T μ_freq γ σ) = σ ^ 2 := by
  rw [exactColoredNoiseLaw_def,
    ProbabilityTheory.variance_eval_hermitianSynth T μ_freq (exactColoredFreqVar_nonneg T γ σ) t,
    hermitianSpectralCov_exactColoredFreqVar_diag hT γ σ t]

/-- Even-horizon shortfall theorem: for every positive even `T` and `σ ≠ 0`, the time-domain
coordinate variance under `paperColoredNoiseLaw` is strictly less than `σ ^ 2`. -/
theorem variance_paperColoredNoiseLaw_even_lt_sq {T : ℕ} (hTe : Even T) (hT : 0 < T)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (t : Fin T) :
    ProbabilityTheory.variance (fun z : EuclideanSpace ℝ (Fin T) ↦ z t)
        (paperColoredNoiseLaw T μ_freq γ σ) < σ ^ 2 := by
  rw [variance_paperColoredNoiseLaw_eq hT μ_freq γ σ t]
  have hratio : exactZeta T γ / paperZeta T γ < 1 :=
    (div_lt_one (paperZeta_pos hT γ)).mpr (exactZeta_lt_paperZeta_of_even hTe hT γ)
  simpa only [mul_one] using mul_lt_mul_of_pos_left hratio (sq_pos_of_ne_zero hσ)

/-- Concrete `T = 2, γ = 0, σ = 1` counterexample witness: `paperColoredNoiseLaw` produces exact
time-domain variance `2 / 5`, strictly below `1 ^ 2 = 1`. -/
theorem variance_paperColoredNoiseLaw_two_witness
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 2)) (t : Fin 2) :
    ProbabilityTheory.variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z t)
        (paperColoredNoiseLaw 2 μ_freq 0 1) = (2 / 5 : ℝ) ∧
      ProbabilityTheory.variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z t)
        (paperColoredNoiseLaw 2 μ_freq 0 1) < 1 := by
  have hIco1 : Finset.Ico 1 (numFreqSamples 2) = {1} := by decide
  have hIco2 : Finset.Ico 1 ((2 + 1) / 2) = ∅ := by decide
  have hpZ : paperZeta 2 0 = 5 / 4 := by rw [paperZeta_apply, hIco1]; simp; norm_num
  have heZ : exactZeta 2 0 = 1 / 2 := by
    rw [exactZeta_apply, hIco2]
    simp only [show Even 2 from ⟨1, rfl⟩, ite_true]
    simp; norm_num
  have hvar : ProbabilityTheory.variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z t)
      (paperColoredNoiseLaw 2 μ_freq 0 1) = (2 / 5 : ℝ) := by
    rw [variance_paperColoredNoiseLaw_eq (by decide) μ_freq 0 1 t, hpZ, heZ]
    norm_num
  exact ⟨hvar, by rw [hvar]; norm_num⟩

/-- Off-road hardware parameter counterexample (`T = 250, γ = 4, σ = 4 / 5`): `250` is even and
every coordinate variance under `paperZeta` is strictly below `(4 / 5) ^ 2`. -/
theorem counterexample_even_horizon_paperZeta_variance :
    Even 250 ∧
      ∀ t : Fin 250,
        ProbabilityTheory.variance (fun z : EuclideanSpace ℝ (Fin 250) ↦ z t)
          (paperColoredNoiseLaw 250 0 4 (4 / 5)) < (4 / 5 : ℝ) ^ 2 :=
  ⟨⟨125, rfl⟩,
    fun t ↦ variance_paperColoredNoiseLaw_even_lt_sq ⟨125, rfl⟩ (by decide) 0 4 (by norm_num) t⟩

end Probability

/-! ### Time-Domain Covariance and Time-Correlation Witnesses -/

section TimeCorrelation

/-- Covariance between time indices `s` and `t` under `paperColoredNoiseLaw`. -/
theorem covariance_paperColoredNoiseLaw (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) (s t : Fin T) :
    ProbabilityTheory.covariance (fun z : EuclideanSpace ℝ (Fin T) ↦ z s)
        (fun z : EuclideanSpace ℝ (Fin T) ↦ z t) (paperColoredNoiseLaw T μ_freq γ σ) =
      ZMod.hermitianSpectralCov T (paperColoredFreqVar T γ σ) s t := by
  rw [paperColoredNoiseLaw_def]
  exact ProbabilityTheory.covariance_eval_hermitianSynth T μ_freq
    (paperColoredFreqVar_nonneg T γ σ) s t

/-- Covariance between time indices `s` and `t` under `exactColoredNoiseLaw`. -/
theorem covariance_exactColoredNoiseLaw (T : ℕ)
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord T)) (γ σ : ℝ) (s t : Fin T) :
    ProbabilityTheory.covariance (fun z : EuclideanSpace ℝ (Fin T) ↦ z s)
        (fun z : EuclideanSpace ℝ (Fin T) ↦ z t) (exactColoredNoiseLaw T μ_freq γ σ) =
      ZMod.hermitianSpectralCov T (exactColoredFreqVar T γ σ) s t := by
  rw [exactColoredNoiseLaw_def]
  exact ProbabilityTheory.covariance_eval_hermitianSynth T μ_freq
    (exactColoredFreqVar_nonneg T γ σ) s t

private lemma exactZeta_three_eq (γ : ℝ) : exactZeta 3 γ = (5 / 9 : ℝ) * (2 : ℝ) ^ γ := by
  have hIco : Finset.Ico 1 ((3 + 1) / 2) = {1} := by decide
  have hOdd : ¬ Even 3 := by decide
  have hN : numFreqSamples 3 = 2 := rfl
  rw [exactZeta_apply, hIco, hN]
  simp only [hOdd, ite_false, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, add_zero]
  norm_num; ring

/-- For `T = 3`, the lag-1 time covariance under `exactColoredNoiseLaw` equals `-(1 / 5) * σ ^ 2`
for every colored exponent `γ`. -/
theorem covariance_exactColoredNoiseLaw_three_zero_one
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 3)) (γ σ : ℝ) :
    ProbabilityTheory.covariance (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0)
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) (exactColoredNoiseLaw 3 μ_freq γ σ) =
      -(1 / 5 : ℝ) * σ ^ 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
  have hv0 : exactColoredFreqVar 3 γ σ 0 = (9 / 5 : ℝ) * σ ^ 2 := by
    rw [exactColoredFreqVar_apply, unnormColoredVar_zero_freq, exactZeta_three_eq]
    change (2 : ℝ) ^ γ * (σ ^ 2 / ((5 / 9 : ℝ) * (2 : ℝ) ^ γ)) = (9 / 5 : ℝ) * σ ^ 2
    field_simp [h2pos.ne']
  have hv1 : exactColoredFreqVar 3 γ σ 1 = (9 / 5 : ℝ) * σ ^ 2 := by
    rw [exactColoredFreqVar_apply, unnormColoredVar_one_eq_zero_freq,
      ← exactColoredFreqVar_apply, hv0]
  rw [covariance_exactColoredNoiseLaw, ZMod.hermitianSpectralCov_three_zero_one, hv0, hv1]
  ring

/-- For `T = 3` and `σ ≠ 0`, `exactColoredNoiseLaw` has strictly negative (hence non-zero) lag-1
covariance, witnessing time correlation across samples. -/
theorem covariance_exactColoredNoiseLaw_three_zero_one_lt_zero
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 3)) (γ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ProbabilityTheory.covariance (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0)
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) (exactColoredNoiseLaw 3 μ_freq γ σ) < 0 := by
  rw [covariance_exactColoredNoiseLaw_three_zero_one]
  have hsq : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  linarith

private lemma hermitianSpectralCov_four_zero_one (v : ℕ → ℝ) :
    ZMod.hermitianSpectralCov 4 v 0 1 = (1 / 16 : ℝ) * (v 0 - v 2) := by
  have hIco : Finset.Ico 1 ((4 + 1) / 2) = {1} := by decide
  rw [ZMod.hermitianSpectralCov_apply, hIco, Finset.sum_singleton]
  simp only [show Even 4 from ⟨2, rfl⟩, ite_true]
  rw [show (1 : Fin 4).val = 1 from rfl, show (0 : Fin 4).val = 0 from rfl]
  push_cast
  rw [show (2 * Real.pi * 1 * (1 - 0) / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  norm_num; ring

private lemma hermitianSpectralCov_four_zero_two (v : ℕ → ℝ) :
    ZMod.hermitianSpectralCov 4 v 0 2 = (1 / 16 : ℝ) * (v 0 - 4 * v 1 + v 2) := by
  have hIco : Finset.Ico 1 ((4 + 1) / 2) = {1} := by decide
  rw [ZMod.hermitianSpectralCov_apply, hIco, Finset.sum_singleton]
  simp only [show Even 4 from ⟨2, rfl⟩, ite_true]
  rw [show (2 : Fin 4).val = 2 from rfl, show (0 : Fin 4).val = 0 from rfl]
  push_cast
  rw [show (2 * Real.pi * 1 * (2 - 0) / 4 : ℝ) = Real.pi by ring, Real.cos_pi]
  norm_num; ring

/-- Explicit lag-1 covariance formula at horizon `T = 4` under `exactColoredNoiseLaw`. -/
theorem covariance_exactColoredNoiseLaw_four_zero_one
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4)) (γ σ : ℝ) :
    ProbabilityTheory.covariance (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0)
        (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) (exactColoredNoiseLaw 4 μ_freq γ σ) =
      (1 / 16 : ℝ) * (3 : ℝ) ^ γ * (1 - (2 : ℝ) ^ (-γ)) * (σ ^ 2 / exactZeta 4 γ) := by
  rw [covariance_exactColoredNoiseLaw, hermitianSpectralCov_four_zero_one,
    exactColoredFreqVar_apply, exactColoredFreqVar_apply,
    unnormColoredVar_zero_freq, unnormColoredVar_pos_freq 4 γ (by decide)]
  rw [show numFreqSamples 4 = 3 from rfl]
  push_cast; ring

/-- For `T = 4`, `0 < γ`, and `σ ≠ 0`, `exactColoredNoiseLaw` exhibits strictly positive lag-1
covariance. -/
theorem covariance_exactColoredNoiseLaw_four_zero_one_pos
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4)) {γ : ℝ} (hγ : 0 < γ)
    {σ : ℝ} (hσ : σ ≠ 0) :
    0 < ProbabilityTheory.covariance (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0)
      (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) (exactColoredNoiseLaw 4 μ_freq γ σ) := by
  rw [covariance_exactColoredNoiseLaw_four_zero_one]
  have hpow : (2 : ℝ) ^ (-γ) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hγ)
  have hdiff : 0 < 1 - (2 : ℝ) ^ (-γ) := sub_pos.mpr hpow
  have h3 : (0 : ℝ) < (3 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
  have hscale : 0 < σ ^ 2 / exactZeta 4 γ :=
    div_pos (sq_pos_of_ne_zero hσ) (exactZeta_pos (by decide) γ)
  positivity

/-- For `T = 4`, `0 ≤ γ`, and `σ ≠ 0`, `exactColoredNoiseLaw` has strictly negative lag-2
covariance, showing that the distribution remains time-correlated even at `γ = 0`. -/
theorem covariance_exactColoredNoiseLaw_four_zero_two_neg
    (μ_freq : EuclideanSpace ℝ (ZMod.HermitianFreqCoord 4)) {γ : ℝ} (hγ : 0 ≤ γ)
    {σ : ℝ} (hσ : σ ≠ 0) :
    ProbabilityTheory.covariance (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0)
        (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 2) (exactColoredNoiseLaw 4 μ_freq γ σ) < 0 := by
  rw [covariance_exactColoredNoiseLaw, hermitianSpectralCov_four_zero_two]
  have hv0pos : 0 < exactColoredFreqVar 4 γ σ 0 := exactColoredFreqVar_pos (by decide) γ hσ 0
  have hv1 : exactColoredFreqVar 4 γ σ 1 = exactColoredFreqVar 4 γ σ 0 := by
    rw [exactColoredFreqVar_apply, exactColoredFreqVar_apply, unnormColoredVar_one_eq_zero_freq]
  have hv2 : exactColoredFreqVar 4 γ σ 2 ≤ exactColoredFreqVar 4 γ σ 0 := by
    rw [exactColoredFreqVar_apply, exactColoredFreqVar_apply]
    exact mul_le_mul_of_nonneg_right (unnormColoredVar_antitone_freq 4 hγ (by decide))
      (div_nonneg (sq_nonneg σ) (exactZeta_nonneg 4 γ))
  rw [hv1]
  linarith

end TimeCorrelation

end Papers.arxiv_2404_03094

end
