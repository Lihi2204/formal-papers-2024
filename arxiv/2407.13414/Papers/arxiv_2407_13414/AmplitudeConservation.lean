module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flávio Dalossa Freire, Isabel Gebauer
   Soares, "Conservation of the passband signal amplitude using a filter based on the Fast
   Fourier Transform algorithm", arXiv:2407.13414, https://arxiv.org/abs/2407.13414. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Papers.arxiv_2407_13414.RealSpectrum
public import Papers.arxiv_2407_13414.SpectralMasks

/-!
# Passband Amplitude Conservation, Orthogonal Projection, and RMSE Optimality

This module formalizes the mathematical foundations of the shifted-symmetric FFT passband filter
from Sections 1, 3, 6.1, and 6.2 of Freire and Soares (`arXiv:2407.13414`):

1. **Spectral mask filter operators**: `applySpectralMask`, `filterIntervalShifted`,
   `filterIntervalDC`, `filterPoint`, and `filterIntervalUnshifted`, together with Hermitian
   symmetry preservation, linearity, DC-mean restoration, and point-vs-interval equivalence.
2. **Exact passband amplitude conservation**: sinusoidal and multi-tone signal modes (`cosMode`,
   `sinMode`, `sinusoid`), explicit DFT formulas (`dft_stdAddChar_mul`, `dft_sinusoid`), exact
   reconstruction for passband sinusoids and multi-tone superpositions
   (`filterIntervalShifted_sinusoid_eq_self`, `filterPoint_sinusoid_eq_self`,
   `filterIntervalShifted_multiTone_eq_self`), stopband annihilation
   (`filterIntervalShifted_sinusoid_eq_zero_of_out`), and a concrete `ZMod 8` counterexample
   showing amplitude halving and imaginary distortion under unshifted masking
   (`erratum_unshifted_halves_cosine_fin8`).
3. **Orthogonal projection, Parseval energy splitting, and RMSE optimality**: `IsOrthogonalMask`,
   idempotence, self-adjointness, Pythagorean energy decomposition, `signalRMSE`, denoising
   reduction, and exact optimality of orthogonal passband projections among all Hermitian spectral
   multipliers (`signalRMSE_proj_le_multiplier_clean`, `signalRMSE_proj_le_multiplier_noisy`).
4. **Off-grid spectral leakage**: Dirichlet geometric-sum identity (`sum_exp_offGrid`) and
   non-vanishing across all `N` DFT bins for any non-integer-cycle complex exponential
   (`dft_offGrid_exp_ne_zero`).

## Main declarations

* `applySpectralMask`, `filterIntervalShifted`, `filterIntervalDC`, `filterPoint`,
  `filterIntervalUnshifted`, `filterLowPass`, `filterHighPass`, `filterBandStop`: spectral
  mask filtering operators on `ZMod N → ℝ`.
* `cosMode`, `sinMode`, `sinusoid`, `dft_sinusoid`, `filterIntervalShifted_sinusoid_eq_self`,
  `filterIntervalShifted_cutoff_sinusoid_eq_self`, `filterPoint_sinusoid_eq_self`,
  `filterIntervalShifted_multiTone_eq_self`, `filterIntervalShifted_add_filterBandStop`,
  `abs_filterIntervalShifted_sinusoid_le`, `filterIntervalShifted_cosMode_zero`: exact passband
  amplitude conservation and complementary band-stop decomposition.
* `erratum_unshifted_halves_cosine_fin8`: `ZMod 8` witness showing amplitude halving and spurious
  imaginary part under unshifted masking.
* `IsOrthogonalMask`, `applySpectralMask_idem`, `sum_mul_applySpectralMask_comm`,
  `sum_sq_eq_sum_sq_filter_add_residual`, `signalRMSE`, `signalRMSE_proj_le_multiplier_noisy`:
  orthogonal projection structure and RMSE optimality.
* `sum_exp_offGrid`, `dft_offGrid_exp_ne_zero`: off-grid spectral leakage across all DFT bins.

## Source correspondence

* Sections 1, 2, and 3 of `main.tex`: four frequency-interval filter
  types, three-step FFT/mask/IFFT algorithm, shifted-symmetric vs. unshifted masking, DC
  preservation, and off-grid spectral leakage.
* Sections 6.1 and 6.2 of `main.tex`: multi-tone amplitude
  conservation and RMSE comparison against linear frequency-domain filters.
-/

@[expose] public section

namespace Papers.arxiv_2407_13414

open scoped BigOperators InnerProductSpace ZMod

/-! ### Spectral Filter Operators -/

section FilterOperators

/-- Apply a real-valued spectral mask `M : ZMod N → ℝ` to a real-valued discrete signal
`y : ZMod N → ℝ` by transforming to the frequency domain, multiplying binwise by `M`, inverting
the DFT, and extracting the real part. -/
noncomputable def applySpectralMask {N : ℕ} [NeZero N]
    (M : ZMod N → ℝ) (y : ZMod N → ℝ) : ZMod N → ℝ :=
  complexReSignal (𝓕⁻ (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex y) k))

/-- Definitional unfolding for `applySpectralMask`. -/
theorem applySpectralMask_def {N : ℕ} [NeZero N] (M : ZMod N → ℝ) (y : ZMod N → ℝ) :
    applySpectralMask M y =
      complexReSignal (𝓕⁻ (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex y) k)) :=
  rfl

/-- Pointwise evaluation formula for `applySpectralMask`. -/
@[simp, grind =]
theorem applySpectralMask_apply {N : ℕ} [NeZero N]
    (M : ZMod N → ℝ) (y : ZMod N → ℝ) (n : ZMod N) :
    applySpectralMask M y n =
      (𝓕⁻ (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex y) k) n).re :=
  rfl

/-- Applying any spectral mask to the zero signal returns the zero signal. -/
@[simp]
theorem applySpectralMask_zero {N : ℕ} [NeZero N] (M : ZMod N → ℝ) :
    applySpectralMask M 0 = 0 := by
  have hfun : (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex (0 : ZMod N → ℝ)) k) = 0 := by
    ext k
    simp
  ext n
  rw [applySpectralMask_apply, hfun, map_zero, Pi.zero_apply, Complex.zero_re, Pi.zero_apply]

/-- Applying a spectral mask is additive in the input signal. -/
@[simp]
theorem applySpectralMask_add {N : ℕ} [NeZero N] (M : ZMod N → ℝ) (y₁ y₂ : ZMod N → ℝ) :
    applySpectralMask M (y₁ + y₂) = applySpectralMask M y₁ + applySpectralMask M y₂ := by
  have hfun : (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex (y₁ + y₂)) k) =
      (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex y₁) k) +
        (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex y₂) k) := by
    ext k
    simp [mul_add]
  ext n
  rw [applySpectralMask_apply, hfun, map_add, Pi.add_apply, Complex.add_re]
  rfl

/-- Applying a spectral mask is homogeneous with respect to real scalar multiplication. -/
@[simp]
theorem applySpectralMask_smul {N : ℕ} [NeZero N] (M : ZMod N → ℝ) (c : ℝ) (y : ZMod N → ℝ) :
    applySpectralMask M (c • y) = c • applySpectralMask M y := by
  have hfun : (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex (c • y)) k) =
      (c : ℂ) • (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex y) k) := by
    ext k
    rw [realToComplex_smul, ZMod.dft_const_smul]
    simp only [Pi.smul_apply, Complex.real_smul]
    ring
  ext n
  rw [applySpectralMask_apply, hfun, map_smul, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Applying the identically-one mask leaves any real signal unchanged. -/
@[simp]
theorem applySpectralMask_one {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    applySpectralMask 1 y = y := by
  ext n
  have hfun : (fun k ↦ ((1 : ZMod N → ℝ) k : ℂ) * 𝓕 (realToComplex y) k) =
      𝓕 (realToComplex y) := by
    ext k
    simp
  rw [applySpectralMask_apply, hfun, (ZMod.dft (N := N)).symm_apply_apply,
    realToComplex_apply, Complex.ofReal_re]

/-- Multiplying the DFT of a real signal by a conjugate-even real mask produces a Hermitian
spectrum. -/
theorem isHermitianSpectrum_mul_mask {N : ℕ} [NeZero N] {M : ZMod N → ℝ}
    (hM : ∀ k, M (-k) = M k) (y : ZMod N → ℝ) :
    IsHermitianSpectrum (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex y) k) := by
  rw [isHermitianSpectrum_iff]
  intro k
  simp [hM k, dft_realToComplex_neg]

/-- When `M` is conjugate-even, the complex inverse DFT of the masked spectrum has zero imaginary
part and equals `realToComplex (applySpectralMask M y)`. -/
theorem realToComplex_applySpectralMask {N : ℕ} [NeZero N] {M : ZMod N → ℝ}
    (hM : ∀ k, M (-k) = M k) (y : ZMod N → ℝ) :
    realToComplex (applySpectralMask M y) =
      𝓕⁻ (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex y) k) := by
  rw [applySpectralMask_def,
    ← invDFT_eq_realToComplex_of_isHermitianSpectrum (isHermitianSpectrum_mul_mask hM y)]

/-- Frequency-domain action of `applySpectralMask`: for a conjugate-even real mask `M`, the DFT
of the filtered signal equals `(M k : ℂ) * 𝓕 (realToComplex y) k`. -/
theorem dft_applySpectralMask {N : ℕ} [NeZero N] {M : ZMod N → ℝ}
    (hM : ∀ k, M (-k) = M k) (y : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (realToComplex (applySpectralMask M y)) k = (M k : ℂ) * 𝓕 (realToComplex y) k := by
  rw [realToComplex_applySpectralMask hM y, (ZMod.dft (N := N)).apply_symm_apply]

/-- Shifted-symmetric band-pass filter retaining discrete frequency bins in `[k₂, k₁]` and
their conjugate partners. -/
noncomputable def filterIntervalShifted (N k₂ k₁ : ℕ) [NeZero N]
    (y : ZMod N → ℝ) : ZMod N → ℝ :=
  applySpectralMask (shiftedIntervalMask N k₂ k₁) y

/-- Definitional unfolding for `filterIntervalShifted`. -/
theorem filterIntervalShifted_def (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) :
    filterIntervalShifted N k₂ k₁ y = applySpectralMask (shiftedIntervalMask N k₂ k₁) y :=
  rfl

/-- Pointwise evaluation formula for `filterIntervalShifted`. -/
@[simp]
theorem filterIntervalShifted_apply (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) (n : ZMod N) :
    filterIntervalShifted N k₂ k₁ y n =
      (𝓕⁻ (fun k ↦ (shiftedIntervalMaskNat N k₂ k₁ k.val : ℂ) *
        𝓕 (realToComplex y) k) n).re := by
  rw [filterIntervalShifted_def, applySpectralMask_apply]
  simp only [shiftedIntervalMask_apply]

/-- Frequency-domain characterization of `filterIntervalShifted`. -/
theorem dft_filterIntervalShifted (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (realToComplex (filterIntervalShifted N k₂ k₁ y)) k =
      (shiftedIntervalMask N k₂ k₁ k : ℂ) * 𝓕 (realToComplex y) k := by
  rw [filterIntervalShifted_def]
  exact dft_applySpectralMask (shiftedIntervalMask_neg N k₂ k₁) y k

/-- DC-preserving shifted-symmetric band-pass filter retaining bin `0` alongside `[k₂, k₁]` and
its conjugate partners. -/
noncomputable def filterIntervalDC (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) : ZMod N → ℝ :=
  applySpectralMask (dcPreservingShiftedMask N k₂ k₁) y

/-- Definitional unfolding for `filterIntervalDC`. -/
theorem filterIntervalDC_def (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) :
    filterIntervalDC N k₂ k₁ y = applySpectralMask (dcPreservingShiftedMask N k₂ k₁) y :=
  rfl

/-- Pointwise evaluation formula for `filterIntervalDC`. -/
@[simp]
theorem filterIntervalDC_apply (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) (n : ZMod N) :
    filterIntervalDC N k₂ k₁ y n =
      (𝓕⁻ (fun k ↦ (if k = 0 then (1 : ℂ) else (shiftedIntervalMaskNat N k₂ k₁ k.val : ℂ)) *
        𝓕 (realToComplex y) k) n).re := by
  rw [filterIntervalDC_def, applySpectralMask_apply]
  simp only [dcPreservingShiftedMask_apply, apply_ite Complex.ofReal, Complex.ofReal_one]

/-- Frequency-domain characterization of `filterIntervalDC`. -/
theorem dft_filterIntervalDC (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (realToComplex (filterIntervalDC N k₂ k₁ y)) k =
      (dcPreservingShiftedMask N k₂ k₁ k : ℂ) * 𝓕 (realToComplex y) k := by
  rw [filterIntervalDC_def]
  exact dft_applySpectralMask (dcPreservingShiftedMask_neg N k₂ k₁) y k

/-- When `0 < k₂`, preserving the DC bin adds the sample mean `signalMean y` to the
zero-DC shifted-symmetric filtered signal. -/
theorem filterIntervalDC_eq_filterIntervalShifted_add_mean {N k₂ k₁ : ℕ} [NeZero N]
    (hk₂ : 0 < k₂) (y : ZMod N → ℝ) :
    filterIntervalDC N k₂ k₁ y =
      fun n ↦ filterIntervalShifted N k₂ k₁ y n + signalMean y := by
  let X : ZMod N → ℂ := fun k ↦ (shiftedIntervalMask N k₂ k₁ k : ℂ) * 𝓕 (realToComplex y) k
  have h0 : X 0 = 0 := by
    have hm0 : shiftedIntervalMask N k₂ k₁ (0 : ℕ) = 0 :=
      shiftedIntervalMask_eq_zero_of_lt hk₂ (NeZero.pos N)
    simp only [X, Nat.cast_zero] at hm0 ⊢
    rw [hm0, Complex.ofReal_zero, zero_mul]
  have hspec : (fun k ↦ (dcPreservingShiftedMask N k₂ k₁ k : ℂ) * 𝓕 (realToComplex y) k) =
      updateZeroBin X (𝓕 (realToComplex y) 0) := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [dcPreservingShiftedMask_zero, Complex.ofReal_one, one_mul, updateZeroBin_zero]
    · rw [dcPreservingShiftedMask_def, ite_eq_right hk, updateZeroBin_of_ne_zero _ _ hk]
  ext n
  rw [filterIntervalDC_def, applySpectralMask_apply, hspec, invDFT_restoreDC_eq y X h0 n,
    Complex.add_re, Complex.ofReal_re, filterIntervalShifted_def, applySpectralMask_apply]

/-- Single-frequency filter retaining bin `i₀` and its conjugate partner `N - i₀`. -/
noncomputable def filterPoint (N i₀ : ℕ) [NeZero N] (y : ZMod N → ℝ) : ZMod N → ℝ :=
  applySpectralMask (pointFreqMask N i₀) y

/-- Definitional unfolding for `filterPoint`. -/
theorem filterPoint_def (N i₀ : ℕ) [NeZero N] (y : ZMod N → ℝ) :
    filterPoint N i₀ y = applySpectralMask (pointFreqMask N i₀) y :=
  rfl

/-- Pointwise evaluation formula for `filterPoint`. -/
@[simp]
theorem filterPoint_apply (N i₀ : ℕ) [NeZero N] (y : ZMod N → ℝ) (n : ZMod N) :
    filterPoint N i₀ y n =
      (𝓕⁻ (fun k ↦ (pointFreqMaskNat N i₀ k.val : ℂ) * 𝓕 (realToComplex y) k) n).re := by
  rw [filterPoint_def, applySpectralMask_apply]
  simp only [pointFreqMask_apply]

/-- Frequency-domain characterization of `filterPoint`. -/
theorem dft_filterPoint (N i₀ : ℕ) [NeZero N] (y : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (realToComplex (filterPoint N i₀ y)) k =
      (pointFreqMask N i₀ k : ℂ) * 𝓕 (realToComplex y) k := by
  rw [filterPoint_def]
  exact dft_applySpectralMask (pointFreqMask_neg N i₀) y k

/-- For `i₀ < N`, single-frequency filtering coincides with shifted-interval filtering on the
singleton interval `[min i₀ (N - i₀), min i₀ (N - i₀)]`. -/
theorem filterPoint_eq_filterIntervalShifted {N i₀ : ℕ} [NeZero N]
    (hi₀ : i₀ < N) (y : ZMod N → ℝ) :
    filterPoint N i₀ y =
      filterIntervalShifted N (min i₀ (N - i₀)) (min i₀ (N - i₀)) y := by
  rw [filterPoint_def, filterIntervalShifted_def]
  congr 1
  ext k
  exact pointFreqMask_eq_shiftedIntervalMask hi₀ k

/-- Below Nyquist (`2 * i₀ ≤ N`), single-frequency filtering at `i₀` coincides with
shifted-interval filtering on `[i₀, i₀]`. -/
theorem filterPoint_eq_filterIntervalShifted_of_le {N i₀ : ℕ} [NeZero N]
    (hNyq : 2 * i₀ ≤ N) (y : ZMod N → ℝ) :
    filterPoint N i₀ y = filterIntervalShifted N i₀ i₀ y := by
  rw [filterPoint_def, filterIntervalShifted_def]
  congr 1
  ext k
  exact pointFreqMask_eq_shiftedIntervalMask_of_le hNyq k

/-- Naive unshifted band-pass filter corresponding to `shift_sim = false`. -/
noncomputable def filterIntervalUnshifted (N k₂ k₁ : ℕ) [NeZero N]
    (y : ZMod N → ℝ) : ZMod N → ℝ :=
  applySpectralMask (unshiftedIntervalMask N k₂ k₁) y

/-- Definitional unfolding for `filterIntervalUnshifted`. -/
theorem filterIntervalUnshifted_def (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) :
    filterIntervalUnshifted N k₂ k₁ y = applySpectralMask (unshiftedIntervalMask N k₂ k₁) y :=
  rfl

/-- Pointwise evaluation formula for `filterIntervalUnshifted`. -/
@[simp]
theorem filterIntervalUnshifted_apply (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) (n : ZMod N) :
    filterIntervalUnshifted N k₂ k₁ y n =
      (𝓕⁻ (fun k ↦ (unshiftedIntervalMaskNat N k₂ k₁ k.val : ℂ) *
        𝓕 (realToComplex y) k) n).re := by
  rw [filterIntervalUnshifted_def, applySpectralMask_apply]
  simp only [unshiftedIntervalMask_apply]

end FilterOperators

/-! ### Sinusoidal Modes and Exact Passband Amplitude Conservation -/

section SinusoidalConservation

/-- Unit-amplitude discrete cosine mode at integer bin frequency `k₀` on `ZMod N`. -/
noncomputable def cosMode (N k₀ : ℕ) (n : ZMod N) : ℝ :=
  Real.cos (2 * Real.pi * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ))

/-- Definitional unfolding for `cosMode`. -/
theorem cosMode_def (N k₀ : ℕ) :
    cosMode N k₀ = fun n : ZMod N ↦ Real.cos (2 * Real.pi * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ)) :=
  rfl

/-- Pointwise evaluation formula for `cosMode`. -/
@[simp, grind =]
theorem cosMode_apply (N k₀ : ℕ) (n : ZMod N) :
    cosMode N k₀ n = Real.cos (2 * Real.pi * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ)) :=
  rfl

/-- Unit-amplitude discrete sine mode at integer bin frequency `k₀` on `ZMod N`. -/
noncomputable def sinMode (N k₀ : ℕ) (n : ZMod N) : ℝ :=
  Real.sin (2 * Real.pi * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ))

/-- Definitional unfolding for `sinMode`. -/
theorem sinMode_def (N k₀ : ℕ) :
    sinMode N k₀ = fun n : ZMod N ↦ Real.sin (2 * Real.pi * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ)) :=
  rfl

/-- Pointwise evaluation formula for `sinMode`. -/
@[simp, grind =]
theorem sinMode_apply (N k₀ : ℕ) (n : ZMod N) :
    sinMode N k₀ n = Real.sin (2 * Real.pi * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ)) :=
  rfl

/-- Discrete sinusoid of amplitude `A`, integer bin frequency `k₀`, and phase `φ` on `ZMod N`. -/
noncomputable def sinusoid (N k₀ : ℕ) (A φ : ℝ) (n : ZMod N) : ℝ :=
  A * Real.cos (2 * Real.pi * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ) + φ)

/-- Definitional unfolding for `sinusoid`. -/
theorem sinusoid_def (N k₀ : ℕ) (A φ : ℝ) :
    sinusoid N k₀ A φ =
      fun n : ZMod N ↦ A * Real.cos (2 * Real.pi * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ) + φ) :=
  rfl

/-- Pointwise evaluation formula for `sinusoid`. -/
@[simp, grind =]
theorem sinusoid_apply (N k₀ : ℕ) (A φ : ℝ) (n : ZMod N) :
    sinusoid N k₀ A φ n = A * Real.cos (2 * Real.pi * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ) + φ) :=
  rfl

/-- Zero-phase sinusoid reduces to `A • cosMode N k₀`. -/
theorem sinusoid_zero_phase (N k₀ : ℕ) (A : ℝ) :
    sinusoid N k₀ A 0 = A • cosMode N k₀ := by
  ext n
  simp [sinusoid_apply, cosMode_apply]

/-- Phase `-π / 2` sinusoid reduces to `A • sinMode N k₀`. -/
theorem sinusoid_neg_half_pi_phase (N k₀ : ℕ) (A : ℝ) :
    sinusoid N k₀ A (-Real.pi / 2) = A • sinMode N k₀ := by
  ext n
  simp only [sinusoid_apply, sinMode_apply, Pi.smul_apply, smul_eq_mul]
  rw [neg_div, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]

/-- The DFT of the character `n ↦ stdAddChar (n * k₀)` on `ZMod N` is concentrated at `k = k₀`
with value `N`. -/
theorem dft_stdAddChar_mul {N : ℕ} [NeZero N] (k₀ k : ZMod N) :
    𝓕 (fun n : ZMod N ↦ (ZMod.stdAddChar (n * k₀) : ℂ)) k =
      if k = k₀ then (N : ℂ) else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hfun : (fun n : ZMod N ↦ (ZMod.stdAddChar (n * k₀) : ℂ)) =
      𝓕⁻ (Pi.single k₀ (N : ℂ)) := by
    ext n
    rw [ZMod.invDFT_apply, Finset.sum_eq_single k₀]
    · simp only [Pi.single_eq_same, smul_eq_mul]
      rw [mul_comm k₀ n, mul_left_comm, inv_mul_cancel₀ hN, mul_one]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro h
      exact absurd (Finset.mem_univ k₀) h
  rw [hfun, (ZMod.dft (N := N)).apply_symm_apply, Pi.single_apply]

private lemma stdAddChar_natCast_mul {N : ℕ} [NeZero N] (k₀ : ℕ) (n : ZMod N) :
    (ZMod.stdAddChar (n * (k₀ : ZMod N)) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ)) := by
  have hcast : n * (k₀ : ZMod N) = (((n.val * k₀ : ℕ) : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

private lemma stdAddChar_natCast_mul_neg {N : ℕ} [NeZero N] (k₀ : ℕ) (n : ZMod N) :
    (ZMod.stdAddChar (n * -(k₀ : ZMod N)) : ℂ) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ))) := by
  have hcast : n * -(k₀ : ZMod N) = ((-(n.val * k₀ : ℕ) : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val, mul_neg]
  rw [hcast, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

/-- Explicit DFT of a discrete sinusoid of amplitude `A`, integer bin frequency `k₀`, and phase
`φ` on `ZMod N`. -/
theorem dft_sinusoid {N : ℕ} [NeZero N] (k₀ : ℕ) (A φ : ℝ) (k : ZMod N) :
    𝓕 (realToComplex (sinusoid N k₀ A φ)) k =
      (N : ℂ) * (((A : ℂ) / 2) * Complex.exp (Complex.I * φ) *
        (if k = (k₀ : ZMod N) then 1 else 0) +
        ((A : ℂ) / 2) * Complex.exp (-Complex.I * φ) *
        (if k = -(k₀ : ZMod N) then 1 else 0)) := by
  let c₁ : ℂ := ((A : ℂ) / 2) * Complex.exp (Complex.I * φ)
  let c₂ : ℂ := ((A : ℂ) / 2) * Complex.exp (-Complex.I * φ)
  have hdecomp : realToComplex (sinusoid N k₀ A φ) =
      (fun n : ZMod N ↦ c₁ * (ZMod.stdAddChar (n * (k₀ : ZMod N)) : ℂ)) +
        (fun n : ZMod N ↦ c₂ * (ZMod.stdAddChar (n * -(k₀ : ZMod N)) : ℂ)) := by
    ext n
    simp only [realToComplex_apply, sinusoid_apply, Pi.add_apply, c₁, c₂,
      stdAddChar_natCast_mul, stdAddChar_natCast_mul_neg]
    have h1 : Complex.exp (Complex.I * φ) *
        Complex.exp (2 * Real.pi * Complex.I * ((k₀ : ℂ) * (n.val : ℂ)) / (N : ℂ)) =
        Complex.exp (((2 * Real.pi * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ) + φ : ℝ) : ℂ) *
          Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Complex.exp (-Complex.I * φ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((k₀ : ℂ) * (n.val : ℂ)) / (N : ℂ))) =
        Complex.exp (-((2 * Real.pi * ((k₀ : ℝ) * (n.val : ℝ)) / (N : ℝ) + φ : ℝ) : ℂ) *
          Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, ← h1, ← h2]
    push_cast
    ring
  rw [hdecomp, map_add, Pi.add_apply, ZMod.dft_const_mul, ZMod.dft_const_mul]
  dsimp only
  rw [dft_stdAddChar_mul (k₀ : ZMod N) k, dft_stdAddChar_mul (-(k₀ : ZMod N)) k]
  simp only [c₁, c₂]
  split_ifs <;> ring

/-- If a spectral mask equals `1` on the entire frequency support of `y`, then filtering `y` by
`M` reproduces `y` identically. -/
theorem applySpectralMask_eq_self_of_eq_one {N : ℕ} [NeZero N]
    {M : ZMod N → ℝ} {y : ZMod N → ℝ}
    (hM : ∀ k, 𝓕 (realToComplex y) k ≠ 0 → M k = 1) :
    applySpectralMask M y = y := by
  have hspec : (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex y) k) = 𝓕 (realToComplex y) := by
    ext k
    rcases eq_or_ne (𝓕 (realToComplex y) k) 0 with hk | hk
    · rw [hk, mul_zero]
    · rw [hM k hk, Complex.ofReal_one, one_mul]
  ext n
  rw [applySpectralMask_apply, hspec, (ZMod.dft (N := N)).symm_apply_apply,
    realToComplex_apply, Complex.ofReal_re]

/-- Exact passband amplitude conservation for `filterIntervalShifted`: every sinusoid whose
integer bin frequency `k₀` lies in `[k₂, k₁]` with `2 * k₁ ≤ N` is reproduced identically. -/
theorem filterIntervalShifted_sinusoid_eq_self {N k₂ k₁ k₀ : ℕ} [NeZero N]
    (hk₂ : k₂ ≤ k₀) (hk₁ : k₀ ≤ k₁) (hNyq : 2 * k₁ ≤ N) (A φ : ℝ) :
    filterIntervalShifted N k₂ k₁ (sinusoid N k₀ A φ) = sinusoid N k₀ A φ := by
  rw [filterIntervalShifted_def]
  refine applySpectralMask_eq_self_of_eq_one fun k hk ↦ ?_
  have hmem : shiftedIntervalMask N k₂ k₁ (k₀ : ZMod N) = 1 :=
    shiftedIntervalMask_eq_one_of_mem_Icc hk₂ hk₁ hNyq
  by_cases h1 : k = (k₀ : ZMod N)
  · rwa [h1]
  · by_cases h2 : k = -(k₀ : ZMod N)
    · rw [h2, shiftedIntervalMask_neg N k₂ k₁ (k₀ : ZMod N), hmem]
    · exfalso
      apply hk
      rw [dft_sinusoid, ite_eq_right h1, ite_eq_right h2]
      ring

/-- Exact passband amplitude conservation for `filterPoint`: every sinusoid at integer bin
frequency `k₀ < N` is reproduced identically. -/
theorem filterPoint_sinusoid_eq_self {N k₀ : ℕ} [NeZero N]
    (hk₀ : k₀ < N) (A φ : ℝ) :
    filterPoint N k₀ (sinusoid N k₀ A φ) = sinusoid N k₀ A φ := by
  rw [filterPoint_def]
  refine applySpectralMask_eq_self_of_eq_one fun k hk ↦ ?_
  by_cases h1 : k = (k₀ : ZMod N)
  · rw [h1, pointFreqMask_self hk₀]
  · by_cases h2 : k = -(k₀ : ZMod N)
    · rw [h2, pointFreqMask_neg_self hk₀]
    · exfalso
      apply hk
      rw [dft_sinusoid, ite_eq_right h1, ite_eq_right h2]
      ring

/-- Complete stopband rejection for `filterIntervalShifted`: any sinusoid whose bin `k₀ < N`
lies outside the passband is annihilated identically. -/
theorem filterIntervalShifted_sinusoid_eq_zero_of_out {N k₂ k₁ k₀ : ℕ} [NeZero N]
    (hk₀ : k₀ < N) (hmask : shiftedIntervalMask N k₂ k₁ (k₀ : ZMod N) = 0) (A φ : ℝ) :
    filterIntervalShifted N k₂ k₁ (sinusoid N k₀ A φ) = 0 := by
  have hmask' : shiftedIntervalMaskNat N k₂ k₁ k₀ = 0 := by
    simpa [shiftedIntervalMask_apply, ZMod.val_cast_of_lt hk₀] using hmask
  have hmask_pos : shiftedIntervalMask N k₂ k₁ (k₀ : ZMod N) = 0 := by
    rw [shiftedIntervalMask_apply, ZMod.val_cast_of_lt hk₀, hmask']
  have hneg : shiftedIntervalMask N k₂ k₁ (-(k₀ : ZMod N)) = 0 := by
    rw [shiftedIntervalMask_neg, hmask_pos]
  have hspec : (fun k ↦ (shiftedIntervalMask N k₂ k₁ k : ℂ) *
      𝓕 (realToComplex (sinusoid N k₀ A φ)) k) = 0 := by
    ext k
    simp only [Pi.zero_apply]
    by_cases h1 : k = (k₀ : ZMod N)
    · rw [h1, hmask_pos, Complex.ofReal_zero, zero_mul]
    · by_cases h2 : k = -(k₀ : ZMod N)
      · rw [h2, hneg, Complex.ofReal_zero, zero_mul]
      · rw [dft_sinusoid, ite_eq_right h1, ite_eq_right h2]
        ring
  ext n
  rw [filterIntervalShifted_def, applySpectralMask_apply, hspec, map_zero,
    Pi.zero_apply, Complex.zero_re, Pi.zero_apply]

private lemma applySpectralMask_sum {N : ℕ} [NeZero N] (M : ZMod N → ℝ)
    {ι : Type*} (s : Finset ι) (g : ι → ZMod N → ℝ) :
    applySpectralMask M (∑ i ∈ s, g i) = ∑ i ∈ s, applySpectralMask M (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, applySpectralMask_add, ih, Finset.sum_insert hi]

/-- Exact passband conservation for finite multi-tone superpositions of sinusoids whose integer
bin frequencies all lie inside `[k₂, k₁]` below Nyquist (`2 * k₁ ≤ N`). -/
theorem filterIntervalShifted_multiTone_eq_self {N k₂ k₁ : ℕ} [NeZero N]
    {ι : Type*} [Fintype ι] (f : ι → ℕ) (A φ : ι → ℝ)
    (hf : ∀ i, k₂ ≤ f i ∧ f i ≤ k₁) (hNyq : 2 * k₁ ≤ N) :
    filterIntervalShifted N k₂ k₁ (fun n ↦ ∑ i, sinusoid N (f i) (A i) (φ i) n) =
      fun n ↦ ∑ i, sinusoid N (f i) (A i) (φ i) n := by
  have hsum : (fun n ↦ ∑ i, sinusoid N (f i) (A i) (φ i) n) =
      ∑ i : ι, sinusoid N (f i) (A i) (φ i) := by
    ext n
    simp
  rw [hsum, filterIntervalShifted_def, applySpectralMask_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← filterIntervalShifted_def]
  exact filterIntervalShifted_sinusoid_eq_self (hf i).1 (hf i).2 hNyq (A i) (φ i)

/-- Shifted-symmetric low-pass filter retaining bins `[0, k₁]` and `[N - k₁, N - 1]`. -/
noncomputable def filterLowPass (N k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) : ZMod N → ℝ :=
  applySpectralMask (lowPassMask N k₁) y

/-- Definitional unfolding for `filterLowPass`. -/
theorem filterLowPass_def (N k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) :
    filterLowPass N k₁ y = applySpectralMask (lowPassMask N k₁) y :=
  rfl

/-- Pointwise evaluation formula for `filterLowPass`. -/
@[simp]
theorem filterLowPass_apply (N k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) (n : ZMod N) :
    filterLowPass N k₁ y n =
      (𝓕⁻ (fun k ↦ (lowPassMask N k₁ k : ℂ) * 𝓕 (realToComplex y) k) n).re :=
  rfl

/-- `filterLowPass N k₁` coincides with `filterIntervalShifted N 0 k₁`. -/
theorem filterLowPass_eq_filterIntervalShifted (N k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) :
    filterLowPass N k₁ y = filterIntervalShifted N 0 k₁ y :=
  rfl

/-- Exact passband conservation for `filterLowPass`: every sinusoid with `k₀ ≤ k₁` and
`2 * k₁ ≤ N` is reproduced identically. -/
theorem filterLowPass_sinusoid_eq_self {N k₁ k₀ : ℕ} [NeZero N]
    (hk₁ : k₀ ≤ k₁) (hNyq : 2 * k₁ ≤ N) (A φ : ℝ) :
    filterLowPass N k₁ (sinusoid N k₀ A φ) = sinusoid N k₀ A φ :=
  filterIntervalShifted_sinusoid_eq_self (Nat.zero_le k₀) hk₁ hNyq A φ

/-- Shifted-symmetric high-pass filter retaining bins `[k₂, N / 2]` and
`[N - N / 2, N - k₂]`. -/
noncomputable def filterHighPass (N k₂ : ℕ) [NeZero N] (y : ZMod N → ℝ) : ZMod N → ℝ :=
  applySpectralMask (highPassMask N k₂) y

/-- Definitional unfolding for `filterHighPass`. -/
theorem filterHighPass_def (N k₂ : ℕ) [NeZero N] (y : ZMod N → ℝ) :
    filterHighPass N k₂ y = applySpectralMask (highPassMask N k₂) y :=
  rfl

/-- Pointwise evaluation formula for `filterHighPass`. -/
@[simp]
theorem filterHighPass_apply (N k₂ : ℕ) [NeZero N] (y : ZMod N → ℝ) (n : ZMod N) :
    filterHighPass N k₂ y n =
      (𝓕⁻ (fun k ↦ (highPassMask N k₂ k : ℂ) * 𝓕 (realToComplex y) k) n).re :=
  rfl

/-- `filterHighPass N k₂` coincides with `filterIntervalShifted N k₂ (N / 2)`. -/
theorem filterHighPass_eq_filterIntervalShifted (N k₂ : ℕ) [NeZero N] (y : ZMod N → ℝ) :
    filterHighPass N k₂ y = filterIntervalShifted N k₂ (N / 2) y :=
  rfl

/-- Exact passband conservation for `filterHighPass`: every sinusoid with `k₂ ≤ k₀ ≤ N / 2` is
reproduced identically. -/
theorem filterHighPass_sinusoid_eq_self {N k₂ k₀ : ℕ} [NeZero N]
    (hk₂ : k₂ ≤ k₀) (hk₀ : k₀ ≤ N / 2) (A φ : ℝ) :
    filterHighPass N k₂ (sinusoid N k₀ A φ) = sinusoid N k₀ A φ :=
  filterIntervalShifted_sinusoid_eq_self hk₂ hk₀ (Nat.mul_div_le N 2) A φ

/-- Shifted-symmetric band-stop filter attenuating bins `[k₂, k₁]` and their conjugate
partners while preserving all complementary frequencies. -/
noncomputable def filterBandStop (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) : ZMod N → ℝ :=
  applySpectralMask (bandStopMask N k₂ k₁) y

/-- Definitional unfolding for `filterBandStop`. -/
theorem filterBandStop_def (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) :
    filterBandStop N k₂ k₁ y = applySpectralMask (bandStopMask N k₂ k₁) y :=
  rfl

/-- Pointwise evaluation formula for `filterBandStop`. -/
@[simp]
theorem filterBandStop_apply (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) (n : ZMod N) :
    filterBandStop N k₂ k₁ y n =
      (𝓕⁻ (fun k ↦ (bandStopMask N k₂ k₁ k : ℂ) * 𝓕 (realToComplex y) k) n).re :=
  rfl

/-- Complementary band-pass and band-stop decomposition: for any real signal `y`,
`filterIntervalShifted N k₂ k₁ y + filterBandStop N k₂ k₁ y = y`. -/
theorem filterIntervalShifted_add_filterBandStop (N k₂ k₁ : ℕ) [NeZero N] (y : ZMod N → ℝ) :
    filterIntervalShifted N k₂ k₁ y + filterBandStop N k₂ k₁ y = y := by
  refine realToComplex_injective ?_
  rw [realToComplex_add, filterIntervalShifted_def, filterBandStop_def,
    realToComplex_applySpectralMask (shiftedIntervalMask_neg N k₂ k₁) y,
    realToComplex_applySpectralMask (bandStopMask_neg N k₂ k₁) y, ← map_add]
  have hspec :
      (fun k ↦ (shiftedIntervalMask N k₂ k₁ k : ℂ) * 𝓕 (realToComplex y) k) +
        (fun k ↦ (bandStopMask N k₂ k₁ k : ℂ) * 𝓕 (realToComplex y) k) =
        𝓕 (realToComplex y) := by
    ext k
    simp only [Pi.add_apply, ← add_mul, ← Complex.ofReal_add,
      shiftedIntervalMask_add_bandStopMask, Complex.ofReal_one, one_mul]
  rw [hspec, (ZMod.dft (N := N)).symm_apply_apply]

/-- Complete stopband rejection for `filterBandStop`: every sinusoid in `[k₂, k₁]` below
Nyquist (`2 * k₁ ≤ N`) is annihilated identically. -/
theorem filterBandStop_sinusoid_eq_zero {N k₂ k₁ k₀ : ℕ} [NeZero N]
    (hk₂ : k₂ ≤ k₀) (hk₁ : k₀ ≤ k₁) (hNyq : 2 * k₁ ≤ N) (A φ : ℝ) :
    filterBandStop N k₂ k₁ (sinusoid N k₀ A φ) = 0 := by
  have hsum := filterIntervalShifted_add_filterBandStop N k₂ k₁ (sinusoid N k₀ A φ)
  rw [filterIntervalShifted_sinusoid_eq_self hk₂ hk₁ hNyq A φ] at hsum
  exact add_eq_left.mp hsum

/-- Complete passband preservation for `filterBandStop`: any sinusoid with `k₀ < N` outside
`[k₂, k₁]` is reproduced identically. -/
theorem filterBandStop_sinusoid_eq_self {N k₂ k₁ k₀ : ℕ} [NeZero N]
    (hk₀ : k₀ < N) (hmask : shiftedIntervalMask N k₂ k₁ (k₀ : ZMod N) = 0) (A φ : ℝ) :
    filterBandStop N k₂ k₁ (sinusoid N k₀ A φ) = sinusoid N k₀ A φ := by
  have hsum := filterIntervalShifted_add_filterBandStop N k₂ k₁ (sinusoid N k₀ A φ)
  rw [filterIntervalShifted_sinusoid_eq_zero_of_out hk₀ hmask A φ, zero_add] at hsum
  exact hsum

private lemma two_mul_upperCutoffIdx_le {N : ℕ} {fs fHigh : ℝ} (hN : 0 < N) (hfs : 0 < fs)
    (hfHigh : 0 ≤ fHigh) (hNyq : fHigh ≤ fs / 2) :
    2 * upperCutoffIdx N fs fHigh ≤ N := by
  have hfreq : freqGrid N fs (upperCutoffIdx N fs fHigh) ≤ fs / 2 :=
    (freqGrid_upperCutoffIdx_le hN hfs hfHigh).trans hNyq
  rw [freqGrid_apply] at hfreq
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hreal : (2 * upperCutoffIdx N fs fHigh : ℝ) ≤ (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hfreq (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) / fs)
    have hfs0 : fs ≠ 0 := hfs.ne'
    have hN0 : (N : ℝ) ≠ 0 := hNR.ne'
    have hlhs : (2 * (N : ℝ) / fs) * (fs / (N : ℝ) * (upperCutoffIdx N fs fHigh : ℝ)) =
        (2 * upperCutoffIdx N fs fHigh : ℝ) := by
      field_simp
    have hrhs : (2 * (N : ℝ) / fs) * (fs / 2) = (N : ℝ) := by
      field_simp
    rwa [hlhs, hrhs] at hmul
  exact_mod_cast hreal

/-- End-to-end physical-frequency passband conservation: if `0 ≤ fLow ≤ fHigh ≤ fs / 2` and a
bin `k₀ < N` satisfies `fLow ≤ freqGrid N fs k₀ ≤ fHigh`, then filtering with the grid-selected
cutoffs `lowerCutoffIdx N fs fLow` and `upperCutoffIdx N fs fHigh` preserves `sinusoid N k₀ A φ`
identically. -/
theorem filterIntervalShifted_cutoff_sinusoid_eq_self {N k₀ : ℕ} {fs fLow fHigh : ℝ} [NeZero N]
    (hfs : 0 < fs) (hfLow : 0 ≤ fLow) (hLowHigh : fLow ≤ fHigh) (hNyq : fHigh ≤ fs / 2)
    (hfLowTop : fLow ≤ freqGrid N fs (N - 1)) (hk₀ : k₀ < N)
    (hLow : fLow ≤ freqGrid N fs k₀) (hHigh : freqGrid N fs k₀ ≤ fHigh) (A φ : ℝ) :
    filterIntervalShifted N (lowerCutoffIdx N fs fLow) (upperCutoffIdx N fs fHigh)
      (sinusoid N k₀ A φ) = sinusoid N k₀ A φ := by
  have hN : 0 < N := NeZero.pos N
  have hk₂ : lowerCutoffIdx N fs fLow ≤ k₀ :=
    (lowerCutoffIdx_le_iff hN hfs hfLowTop hk₀).mpr hLow
  have hk₁ : k₀ ≤ upperCutoffIdx N fs fHigh :=
    (le_upperCutoffIdx_iff hN hfs (hfLow.trans hLowHigh) hk₀).mpr hHigh
  have hNyqIdx : 2 * upperCutoffIdx N fs fHigh ≤ N :=
    two_mul_upperCutoffIdx_le hN hfs (hfLow.trans hLowHigh) hNyq
  exact filterIntervalShifted_sinusoid_eq_self hk₂ hk₁ hNyqIdx A φ

/-- End-to-end physical-frequency stopband rejection: if `0 ≤ fLow ≤ fHigh ≤ fs / 2` and a
sub-Nyquist bin `k₀ < N` (`2 * k₀ ≤ N`) has `freqGrid N fs k₀ < fLow` or
`fHigh < freqGrid N fs k₀`, then filtering with `lowerCutoffIdx N fs fLow` and
`upperCutoffIdx N fs fHigh` annihilates `sinusoid N k₀ A φ` identically. -/
theorem filterIntervalShifted_cutoff_sinusoid_eq_zero {N k₀ : ℕ} {fs fLow fHigh : ℝ} [NeZero N]
    (hfs : 0 < fs) (hfLow : 0 ≤ fLow) (hLowHigh : fLow ≤ fHigh)
    (hfLowTop : fLow ≤ freqGrid N fs (N - 1)) (hk₀ : k₀ < N) (hNyq₀ : 2 * k₀ ≤ N)
    (hout : freqGrid N fs k₀ < fLow ∨ fHigh < freqGrid N fs k₀) (A φ : ℝ) :
    filterIntervalShifted N (lowerCutoffIdx N fs fLow) (upperCutoffIdx N fs fHigh)
      (sinusoid N k₀ A φ) = 0 := by
  have hN : 0 < N := NeZero.pos N
  refine filterIntervalShifted_sinusoid_eq_zero_of_out hk₀ ?_ A φ
  rcases hout with hlt | hgt
  · have hk₂ : k₀ < lowerCutoffIdx N fs fLow := by
      by_contra hle
      push Not at hle
      exact absurd ((lowerCutoffIdx_le_iff hN hfs hfLowTop hk₀).mp hle) (not_le_of_gt hlt)
    exact shiftedIntervalMask_eq_zero_of_lt hk₂ hk₀
  · have hk₁ : upperCutoffIdx N fs fHigh < k₀ := by
      by_contra hle
      push Not at hle
      exact absurd ((le_upperCutoffIdx_iff hN hfs (hfLow.trans hLowHigh) hk₀).mp hle)
        (not_le_of_gt hgt)
    have hmid : k₀ < N - upperCutoffIdx N fs fHigh := by omega
    exact shiftedIntervalMask_eq_zero_of_mid hk₁ hmid

/-- Pointwise amplitude bound for passband-filtered sinusoids: for `k₂ ≤ k₀ ≤ k₁` and
`2 * k₁ ≤ N`, every sample of `filterIntervalShifted N k₂ k₁ (sinusoid N k₀ A φ)` has magnitude
at most `|A|`. -/
theorem abs_filterIntervalShifted_sinusoid_le {N k₂ k₁ k₀ : ℕ} [NeZero N]
    (hk₂ : k₂ ≤ k₀) (hk₁ : k₀ ≤ k₁) (hNyq : 2 * k₁ ≤ N) (A φ : ℝ) (n : ZMod N) :
    |filterIntervalShifted N k₂ k₁ (sinusoid N k₀ A φ) n| ≤ |A| := by
  rw [filterIntervalShifted_sinusoid_eq_self hk₂ hk₁ hNyq A φ, sinusoid_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one _)

/-- Exact peak amplitude conservation on cosine modes: for `k₂ ≤ k₀ ≤ k₁` and `2 * k₁ ≤ N`,
evaluating `filterIntervalShifted N k₂ k₁ (A • cosMode N k₀)` at `n = 0` recovers `A` exactly. -/
theorem filterIntervalShifted_cosMode_zero {N k₂ k₁ k₀ : ℕ} [NeZero N]
    (hk₂ : k₂ ≤ k₀) (hk₁ : k₀ ≤ k₁) (hNyq : 2 * k₁ ≤ N) (A : ℝ) :
    filterIntervalShifted N k₂ k₁ (A • cosMode N k₀) 0 = A := by
  rw [← sinusoid_zero_phase, filterIntervalShifted_sinusoid_eq_self hk₂ hk₁ hNyq A 0,
    sinusoid_apply]
  simp

/-- Concrete `ZMod 8` witness demonstrating why shifted conjugate symmetry is essential: for the
fundamental cosine mode `cosMode 8 1` and passband `[1, 1]`, `filterIntervalShifted` preserves
unit amplitude `1` at `n = 0`, whereas `filterIntervalUnshifted` drops bin `7 = -1` and halves
the amplitude to `1 / 2` at `n = 0` while introducing a spurious imaginary component `1 / 2` at
`n = 2`. -/
theorem erratum_unshifted_halves_cosine_fin8 :
    let y : ZMod 8 → ℝ := cosMode 8 1
    filterIntervalShifted 8 1 1 y 0 = 1 ∧
      filterIntervalUnshifted 8 1 1 y 0 = 1 / 2 ∧
      (𝓕⁻ (fun k ↦ (unshiftedIntervalMask 8 1 1 k : ℂ) * 𝓕 (realToComplex y) k)
        (2 : ZMod 8)).im = 1 / 2 := by
  intro y
  have hy_sin : y = sinusoid 8 1 1 0 := by
    ext n
    simp [y, cosMode_apply, sinusoid_apply]
  have hshifted : filterIntervalShifted 8 1 1 y 0 = 1 := by
    rw [hy_sin, filterIntervalShifted_sinusoid_eq_self le_rfl le_rfl (by omega) 1 0]
    simp [sinusoid_apply]
  have hdft : ∀ k : ZMod 8,
      (unshiftedIntervalMask 8 1 1 k : ℂ) * 𝓕 (realToComplex y) k =
        (Pi.single (1 : ZMod 8) (4 : ℂ) : ZMod 8 → ℂ) k := by
    intro k
    rw [hy_sin, dft_sinusoid]
    have hm1 : unshiftedIntervalMask 8 1 1 (1 : ZMod 8) = 1 := by
      rw [unshiftedIntervalMask_apply, unshiftedIntervalMaskNat_def]
      have hv : ((1 : ZMod 8)).val = 1 := by decide
      rw [hv]
      split_ifs with h
      · exfalso; omega
      · rfl
    have hm7 : unshiftedIntervalMask 8 1 1 (-(1 : ZMod 8)) = 0 := by
      rw [unshiftedIntervalMask_apply, unshiftedIntervalMaskNat_def]
      have hv : (-(1 : ZMod 8)).val = 7 := by decide
      rw [hv]
      split_ifs with h
      · rfl
      · exfalso; omega
    simp only [Nat.cast_one]
    by_cases h1 : k = (1 : ZMod 8)
    · subst h1
      have h17 : (1 : ZMod 8) ≠ -(1 : ZMod 8) := by decide
      rw [hm1, ite_eq_left rfl, ite_eq_right h17, Pi.single_eq_same]
      norm_num
    · rw [Pi.single_eq_of_ne h1]
      by_cases h7 : k = -(1 : ZMod 8)
      · subst h7
        rw [hm7]
        simp
      · rw [ite_eq_right h1, ite_eq_right h7]
        ring
  have hinv : ∀ n : ZMod 8,
      𝓕⁻ (fun k ↦ (unshiftedIntervalMask 8 1 1 k : ℂ) * 𝓕 (realToComplex y) k) n =
        (1 / 2 : ℂ) * ZMod.stdAddChar n := by
    intro n
    have hfun : (fun k ↦ (unshiftedIntervalMask 8 1 1 k : ℂ) * 𝓕 (realToComplex y) k) =
        Pi.single (1 : ZMod 8) (4 : ℂ) := funext hdft
    rw [hfun, ZMod.invDFT_apply, Finset.sum_eq_single (1 : ZMod 8)]
    · simp only [Pi.single_eq_same, smul_eq_mul, one_mul]
      ring
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro h
      exact absurd (Finset.mem_univ (1 : ZMod 8)) h
  refine ⟨hshifted, ?_, ?_⟩
  · rw [filterIntervalUnshifted_def, applySpectralMask_apply, hinv 0, AddChar.map_zero_eq_one,
      mul_one]
    norm_num
  · rw [hinv 2]
    have hchar2 : (ZMod.stdAddChar (2 : ZMod 8) : ℂ) = Complex.I := by
      have hcoe : (2 : ZMod 8) = ((2 : ℤ) : ZMod 8) := rfl
      rw [hcoe, ZMod.stdAddChar_coe]
      have hexp : 2 * ↑Real.pi * Complex.I * ((2 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) =
          (↑Real.pi / 2) * Complex.I := by
        push_cast
        ring
      rw [hexp, Complex.exp_pi_div_two_mul_I]
    rw [hchar2]
    norm_num

end SinusoidalConservation

/-! ### Orthogonal Projection, Parseval Energy Splitting, and RMSE Optimality -/

section OrthogonalProjectionAndRMSE

/-- Predicate characterizing real-valued spectral masks `M : ZMod N → ℝ` that induce orthogonal
projections on real signals: conjugate-even (`M (-k) = M k`) and binary-valued
(`M k ∈ {0, 1}`). -/
def IsOrthogonalMask {N : ℕ} (M : ZMod N → ℝ) : Prop :=
  (∀ k, M (-k) = M k) ∧ (∀ k, M k = 0 ∨ M k = 1)

/-- Definitional unfolding for `IsOrthogonalMask`. -/
theorem isOrthogonalMask_def {N : ℕ} (M : ZMod N → ℝ) :
    IsOrthogonalMask M = ((∀ k, M (-k) = M k) ∧ (∀ k, M k = 0 ∨ M k = 1)) :=
  rfl

/-- Logical equivalence unfolding for `IsOrthogonalMask`. -/
theorem isOrthogonalMask_iff {N : ℕ} (M : ZMod N → ℝ) :
    IsOrthogonalMask M ↔ (∀ k, M (-k) = M k) ∧ (∀ k, M k = 0 ∨ M k = 1) :=
  Iff.rfl

/-- `shiftedIntervalMask N k₂ k₁` is an orthogonal spectral mask for every `NeZero N`. -/
theorem isOrthogonalMask_shiftedIntervalMask (N k₂ k₁ : ℕ) [NeZero N] :
    IsOrthogonalMask (shiftedIntervalMask N k₂ k₁) :=
  ⟨shiftedIntervalMask_neg N k₂ k₁, shiftedIntervalMask_zero_or_one N k₂ k₁⟩

/-- `dcPreservingShiftedMask N k₂ k₁` is an orthogonal spectral mask for every `NeZero N`. -/
theorem isOrthogonalMask_dcPreservingShiftedMask (N k₂ k₁ : ℕ) [NeZero N] :
    IsOrthogonalMask (dcPreservingShiftedMask N k₂ k₁) :=
  ⟨dcPreservingShiftedMask_neg N k₂ k₁, dcPreservingShiftedMask_zero_or_one N k₂ k₁⟩

/-- `pointFreqMask N i₀` is an orthogonal spectral mask for every `NeZero N`. -/
theorem isOrthogonalMask_pointFreqMask (N i₀ : ℕ) [NeZero N] :
    IsOrthogonalMask (pointFreqMask N i₀) :=
  ⟨pointFreqMask_neg N i₀, pointFreqMask_zero_or_one N i₀⟩

/-- Filtering twice with an orthogonal mask is idempotent: `P (P y) = P y`. -/
theorem applySpectralMask_idem {N : ℕ} [NeZero N] {M : ZMod N → ℝ}
    (hM : IsOrthogonalMask M) (y : ZMod N → ℝ) :
    applySpectralMask M (applySpectralMask M y) = applySpectralMask M y := by
  have hfun : (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex (applySpectralMask M y)) k) =
      (fun k ↦ (M k : ℂ) * 𝓕 (realToComplex y) k) := by
    ext k
    rw [dft_applySpectralMask hM.1 y k]
    rcases hM.2 k with hk | hk <;> simp [hk]
  ext n
  rw [applySpectralMask_apply, hfun, ← applySpectralMask_apply]

/-- Self-adjointness of `applySpectralMask M` with respect to the standard Euclidean inner product
on `ZMod N → ℝ` for any conjugate-even real mask `M`. -/
theorem sum_mul_applySpectralMask_comm {N : ℕ} [NeZero N] {M : ZMod N → ℝ}
    (hM : ∀ k, M (-k) = M k) (x y : ZMod N → ℝ) :
    ∑ n : ZMod N, applySpectralMask M x n * y n =
      ∑ n : ZMod N, x n * applySpectralMask M y n := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinner : ∀ u v : ZMod N → ℝ,
      ∑ n : ZMod N, ⟪realToComplex u n, realToComplex v n⟫_ℂ =
        ((∑ n : ZMod N, u n * v n : ℝ) : ℂ) := by
    intro u v
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  have h1 := ZMod.sum_inner_dft_eq (realToComplex (applySpectralMask M x)) (realToComplex y)
  have h2 := ZMod.sum_inner_dft_eq (realToComplex x) (realToComplex (applySpectralMask M y))
  rw [hinner] at h1 h2
  have hfreq :
      ∑ k : ZMod N, ⟪𝓕 (realToComplex (applySpectralMask M x)) k, 𝓕 (realToComplex y) k⟫_ℂ =
        ∑ k : ZMod N, ⟪𝓕 (realToComplex x) k, 𝓕 (realToComplex (applySpectralMask M y)) k⟫_ℂ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dft_applySpectralMask hM x k, dft_applySpectralMask hM y k]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have hmul : (N : ℂ) * ((∑ n : ZMod N, applySpectralMask M x n * y n : ℝ) : ℂ) =
      (N : ℂ) * ((∑ n : ZMod N, x n * applySpectralMask M y n : ℝ) : ℂ) :=
    h1.symm.trans (hfreq.trans h2)
  exact Complex.ofReal_injective (mul_left_cancel₀ hN hmul)

/-- Orthogonality between the filtered projection `applySpectralMask M y` and the residual
`y - applySpectralMask M y` for any orthogonal mask `M`. -/
theorem sum_applySpectralMask_mul_sub_eq_zero {N : ℕ} [NeZero N] {M : ZMod N → ℝ}
    (hM : IsOrthogonalMask M) (y : ZMod N → ℝ) :
    ∑ n : ZMod N, applySpectralMask M y n * (y n - applySpectralMask M y n) = 0 := by
  have hsplit : ∑ n : ZMod N, applySpectralMask M y n * (y n - applySpectralMask M y n) =
      (∑ n : ZMod N, applySpectralMask M y n * y n) -
        ∑ n : ZMod N, applySpectralMask M y n * applySpectralMask M y n := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hproj : ∑ n : ZMod N, applySpectralMask M y n * applySpectralMask M y n =
      ∑ n : ZMod N, applySpectralMask M y n * y n := by
    calc
      ∑ n : ZMod N, applySpectralMask M y n * applySpectralMask M y n
          = ∑ n : ZMod N, y n * applySpectralMask M (applySpectralMask M y) n :=
        sum_mul_applySpectralMask_comm hM.1 y (applySpectralMask M y)
      _ = ∑ n : ZMod N, y n * applySpectralMask M y n := by
        rw [applySpectralMask_idem hM y]
      _ = ∑ n : ZMod N, applySpectralMask M y n * y n :=
        (sum_mul_applySpectralMask_comm hM.1 y y).symm
  rw [hsplit, hproj, sub_self]

/-- Parseval–Pythagorean energy decomposition for an orthogonal spectral mask: total signal energy
splits into filtered passband energy plus stopband residual energy. -/
theorem sum_sq_eq_sum_sq_filter_add_residual {N : ℕ} [NeZero N] {M : ZMod N → ℝ}
    (hM : IsOrthogonalMask M) (y : ZMod N → ℝ) :
    ∑ n : ZMod N, y n ^ 2 =
      ∑ n : ZMod N, applySpectralMask M y n ^ 2 +
        ∑ n : ZMod N, (y n - applySpectralMask M y n) ^ 2 := by
  have hpoint : ∀ n : ZMod N, y n ^ 2 =
      applySpectralMask M y n ^ 2 + (y n - applySpectralMask M y n) ^ 2 +
        2 * (applySpectralMask M y n * (y n - applySpectralMask M y n)) := by
    intro n
    ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_applySpectralMask_mul_sub_eq_zero hM y, mul_zero, add_zero]

/-- Root-mean-square error (RMSE) between two real-valued discrete signals on `ZMod N`. -/
noncomputable def signalRMSE {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ n : ZMod N, (u n - v n) ^ 2)

/-- Definitional unfolding for `signalRMSE`. -/
theorem signalRMSE_def {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) :
    signalRMSE u v = Real.sqrt ((N : ℝ)⁻¹ * ∑ n : ZMod N, (u n - v n) ^ 2) :=
  rfl

/-- Nonnegativity of `signalRMSE`. -/
theorem signalRMSE_nonneg {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) :
    0 ≤ signalRMSE u v :=
  Real.sqrt_nonneg _

/-- The RMSE of a signal relative to itself is zero. -/
@[simp]
theorem signalRMSE_self {N : ℕ} [NeZero N] (u : ZMod N → ℝ) :
    signalRMSE u u = 0 := by
  simp [signalRMSE_def]

/-- Symmetry of `signalRMSE`. -/
theorem signalRMSE_symm {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) :
    signalRMSE u v = signalRMSE v u := by
  rw [signalRMSE_def, signalRMSE_def]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- `signalRMSE u v = 0` if and only if `u = v`. -/
theorem signalRMSE_eq_zero_iff {N : ℕ} [NeZero N] (u v : ZMod N → ℝ) :
    signalRMSE u v = 0 ↔ u = v := by
  have hN : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hnonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ n : ZMod N, (u n - v n) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
  rw [signalRMSE_def, Real.sqrt_eq_zero hnonneg, mul_eq_zero, or_iff_right hN,
    Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ sq_nonneg _]
  constructor
  · intro h
    ext n
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h n (Finset.mem_univ n)))
  · rintro rfl n _
    simp

/-- Denoising performance of an orthogonal passband filter on `s + w` where `s` lies in the
passband (`applySpectralMask M s = s`): the reconstruction error equals the filtered-noise norm
and never exceeds the unfiltered noisy signal's RMSE. -/
theorem signalRMSE_filter_add_noise {N : ℕ} [NeZero N] {M : ZMod N → ℝ}
    (hM : IsOrthogonalMask M) {s : ZMod N → ℝ} (hs : applySpectralMask M s = s)
    (w : ZMod N → ℝ) :
    signalRMSE (applySpectralMask M (s + w)) s = signalRMSE (applySpectralMask M w) 0 ∧
      signalRMSE (applySpectralMask M (s + w)) s ≤ signalRMSE (s + w) s := by
  have herr :
      signalRMSE (applySpectralMask M (s + w)) s = signalRMSE (applySpectralMask M w) 0 := by
    rw [signalRMSE_def, signalRMSE_def]
    congr 2
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [applySpectralMask_add, hs]
    simp
  refine ⟨herr, ?_⟩
  rw [herr, signalRMSE_def, signalRMSE_def]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N)))
  have hsum_w : ∑ n : ZMod N, ((s + w) n - s n) ^ 2 = ∑ n : ZMod N, w n ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  have hsum_mw : ∑ n : ZMod N, (applySpectralMask M w n - (0 : ZMod N → ℝ) n) ^ 2 =
      ∑ n : ZMod N, applySpectralMask M w n ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  rw [hsum_w, hsum_mw, sum_sq_eq_sum_sq_filter_add_residual hM w]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)

/-- Strict RMSE improvement over the unfiltered noisy signal whenever the noise `w` has a nonzero
stopband component (`w - applySpectralMask M w ≠ 0`). -/
theorem signalRMSE_filter_add_noise_lt {N : ℕ} [NeZero N] {M : ZMod N → ℝ}
    (hM : IsOrthogonalMask M) {s : ZMod N → ℝ} (hs : applySpectralMask M s = s)
    {w : ZMod N → ℝ} (hw : w - applySpectralMask M w ≠ 0) :
    signalRMSE (applySpectralMask M (s + w)) s < signalRMSE (s + w) s := by
  rw [(signalRMSE_filter_add_noise hM hs w).1, signalRMSE_def, signalRMSE_def]
  have hinv_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  refine Real.sqrt_lt_sqrt (mul_nonneg hinv_pos.le (Finset.sum_nonneg fun n _ ↦ sq_nonneg _))
    (mul_lt_mul_of_pos_left ?_ hinv_pos)
  have hsum_w : ∑ n : ZMod N, ((s + w) n - s n) ^ 2 = ∑ n : ZMod N, w n ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  have hsum_mw : ∑ n : ZMod N, (applySpectralMask M w n - (0 : ZMod N → ℝ) n) ^ 2 =
      ∑ n : ZMod N, applySpectralMask M w n ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  rw [hsum_w, hsum_mw, sum_sq_eq_sum_sq_filter_add_residual hM w]
  have hex : ∃ n₀ : ZMod N, w n₀ - applySpectralMask M w n₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  obtain ⟨n₀, hn₀⟩ := hex
  have hres_pos : 0 < ∑ n : ZMod N, (w n - applySpectralMask M w n) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hn₀)
      (Finset.single_le_sum (f := fun n : ZMod N ↦ (w n - applySpectralMask M w n) ^ 2)
        (fun n _ ↦ sq_nonneg _) (Finset.mem_univ n₀))
  linarith

/-- Parseval frequency-domain formula for the squared RMSE of any conjugate-even real spectral
multiplier `H` applied to `s + w` relative to `s`. -/
theorem signalRMSE_sq_multiplier_eq {N : ℕ} [NeZero N] {H : ZMod N → ℝ}
    (hH : ∀ k, H (-k) = H k) (s w : ZMod N → ℝ) :
    signalRMSE (applySpectralMask H (s + w)) s ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * ∑ k : ZMod N,
        ‖((H k - 1 : ℝ) : ℂ) * 𝓕 (realToComplex s) k +
          (H k : ℂ) * 𝓕 (realToComplex w) k‖ ^ 2 := by
  have hnonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ n : ZMod N, (applySpectralMask H (s + w) n - s n) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
  rw [signalRMSE_def, Real.sq_sqrt hnonneg]
  have htime : ∑ n : ZMod N, (applySpectralMask H (s + w) n - s n) ^ 2 =
      ∑ n : ZMod N, ‖realToComplex (applySpectralMask H (s + w) - s) n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [realToComplex_apply, Pi.sub_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hplanch := ZMod.sum_norm_dft_sq_eq (realToComplex (applySpectralMask H (s + w) - s))
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have htime_freq : (N : ℝ)⁻¹ * ∑ n : ZMod N,
      ‖realToComplex (applySpectralMask H (s + w) - s) n‖ ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * ∑ k : ZMod N,
        ‖𝓕 (realToComplex (applySpectralMask H (s + w) - s)) k‖ ^ 2 := by
    rw [hplanch]
    field_simp
  rw [htime, htime_freq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : realToComplex (applySpectralMask H (s + w) - s) =
      realToComplex (applySpectralMask H (s + w)) - realToComplex s := by
    ext n
    simp
  rw [hsub, map_sub, Pi.sub_apply, dft_applySpectralMask hH (s + w) k, realToComplex_add,
    map_add, Pi.add_apply]
  congr 2
  rw [Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Clean-signal RMSE optimality: an orthogonal mask `M` preserving `s` achieves zero RMSE, which
is at most the RMSE of any conjugate-even spectral multiplier `H`. -/
theorem signalRMSE_proj_le_multiplier_clean {N : ℕ} [NeZero N] {M H : ZMod N → ℝ}
    (hM : IsOrthogonalMask M) (hH : ∀ k, H (-k) = H k)
    {s : ZMod N → ℝ} (hs : applySpectralMask M s = s) :
    signalRMSE (applySpectralMask M s) s ≤ signalRMSE (applySpectralMask H s) s := by
  have hs0 : s + (0 : ZMod N → ℝ) = s := add_zero s
  have hs_dft : ∀ k : ZMod N, (M k : ℂ) * 𝓕 (realToComplex s) k = 𝓕 (realToComplex s) k := by
    intro k
    rw [← dft_applySpectralMask hM.1 s k, hs]
  have hsq : signalRMSE (applySpectralMask M (s + 0)) s ^ 2 ≤
      signalRMSE (applySpectralMask H (s + 0)) s ^ 2 := by
    rw [signalRMSE_sq_multiplier_eq hM.1 s 0, signalRMSE_sq_multiplier_eq hH s 0]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (sq_nonneg _)
    rcases hM.2 k with hMk | hMk
    · have hSk : 𝓕 (realToComplex s) k = 0 := by
        have hk := hs_dft k
        rw [hMk, Complex.ofReal_zero, zero_mul] at hk
        exact hk.symm
      rw [hMk, hSk]
      simp
    · rw [hMk]
      simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, realToComplex_zero,
        map_zero, Pi.zero_apply, mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Complex.ofReal_sub, Complex.norm_mul]
      exact sq_nonneg _
  rw [hs0] at hsq
  exact le_of_sq_le_sq hsq (signalRMSE_nonneg _ _)

/-- Noisy-signal RMSE optimality: among all conjugate-even spectral multipliers `H` that preserve
the passband (`M k = 1 → H k = 1`), the orthogonal projection `applySpectralMask M` minimizes the
RMSE against any passband signal `s` corrupted by additive noise `w`. -/
theorem signalRMSE_proj_le_multiplier_noisy {N : ℕ} [NeZero N] {M H : ZMod N → ℝ}
    (hM : IsOrthogonalMask M) (hH : ∀ k, H (-k) = H k)
    (hpass : ∀ k, M k = 1 → H k = 1)
    {s : ZMod N → ℝ} (hs : applySpectralMask M s = s) (w : ZMod N → ℝ) :
    signalRMSE (applySpectralMask M (s + w)) s ≤ signalRMSE (applySpectralMask H (s + w)) s := by
  have hs_dft : ∀ k : ZMod N, (M k : ℂ) * 𝓕 (realToComplex s) k = 𝓕 (realToComplex s) k := by
    intro k
    rw [← dft_applySpectralMask hM.1 s k, hs]
  have hsq : signalRMSE (applySpectralMask M (s + w)) s ^ 2 ≤
      signalRMSE (applySpectralMask H (s + w)) s ^ 2 := by
    rw [signalRMSE_sq_multiplier_eq hM.1 s w, signalRMSE_sq_multiplier_eq hH s w]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (sq_nonneg _)
    rcases hM.2 k with hMk | hMk
    · have hSk : 𝓕 (realToComplex s) k = 0 := by
        have hk := hs_dft k
        rw [hMk, Complex.ofReal_zero, zero_mul] at hk
        exact hk.symm
      rw [hMk, hSk]
      simp [sq_nonneg]
    · have hHk : H k = 1 := hpass k hMk
      rw [hMk, hHk]
  exact le_of_sq_le_sq hsq (signalRMSE_nonneg _ _)

end OrthogonalProjectionAndRMSE

/-! ### Off-Grid Spectral Leakage (Dirichlet Kernel Identity) -/

section OffGridLeakage

/-- Dirichlet-kernel geometric-sum identity for an off-grid frequency `ν : ℝ` relative to integer
bin `k : ℕ` over `N` samples. -/
theorem sum_exp_offGrid (N : ℕ) (ν : ℝ) (k : ℕ)
    (hne : Complex.exp (2 * Real.pi * Complex.I * ((ν - k : ℝ) / (N : ℝ))) ≠ 1) :
    ∑ n ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * ((ν - k : ℝ) / (N : ℝ)) * (n : ℂ)) =
      (1 - Complex.exp (2 * Real.pi * Complex.I * (ν - k : ℝ))) /
        (1 - Complex.exp (2 * Real.pi * Complex.I * ((ν - k : ℝ) / (N : ℝ)))) := by
  have hN : N ≠ 0 := by
    rintro rfl
    apply hne
    simp
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hterm : ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((ν - k : ℝ) / (N : ℝ)) * (n : ℂ)) =
        (Complex.exp (2 * Real.pi * Complex.I * ((ν - k : ℝ) / (N : ℝ)))) ^ n := by
    intro n
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [geom_sum_eq hne N]
  have hzN : (Complex.exp (2 * Real.pi * Complex.I * ((ν - k : ℝ) / (N : ℝ)))) ^ N =
      Complex.exp (2 * Real.pi * Complex.I * (ν - k : ℝ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [hzN]
  generalize Complex.exp (2 * Real.pi * Complex.I * ((ν - k : ℝ) / (N : ℝ))) = z at hne ⊢
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hsub' : 1 - z ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp
  ring

/-- Off-grid spectral leakage across all DFT bins: if `ν : ℝ` is not an integer (`∀ m : ℤ, ν ≠ m`),
then the DFT of the non-integer-cycle complex exponential
`n ↦ exp (2 * π * I * ν * n.val / N)` is nonzero at every frequency bin `k : ZMod N`. -/
theorem dft_offGrid_exp_ne_zero {N : ℕ} [NeZero N] {ν : ℝ} (hν : ∀ m : ℤ, ν ≠ m)
    (k : ZMod N) :
    𝓕 (fun n : ZMod N ↦
      Complex.exp (2 * Real.pi * Complex.I * (ν * (n.val : ℝ) / (N : ℝ)))) k ≠ 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  let k₀ : ℕ := k.val
  have hk₀ : (k₀ : ZMod N) = k := ZMod.natCast_zmod_val k
  have hne : Complex.exp (2 * Real.pi * Complex.I * ((ν - k₀ : ℝ) / (N : ℝ))) ≠ 1 := by
    intro hexp
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨m, hm⟩ := hexp
    have hm1 : ((ν - k₀ : ℝ) : ℂ) / ((N : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2piI
      rw [hm, mul_comm]
    have hmR : (ν - k₀ : ℝ) / (N : ℝ) = (m : ℝ) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_div, Complex.ofReal_intCast]
      exact hm1
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hνeq : ν = ((m * (N : ℤ) + (k₀ : ℤ) : ℤ) : ℝ) := by
      push_cast
      field_simp at hmR
      linarith
    exact hν (m * (N : ℤ) + (k₀ : ℤ)) hνeq
  have hdft_eq :
      𝓕 (fun n : ZMod N ↦
        Complex.exp (2 * Real.pi * Complex.I * (ν * (n.val : ℝ) / (N : ℝ)))) k =
      ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * ((ν - k₀ : ℝ) / (N : ℝ)) * (n : ℂ)) := by
    rw [ZMod.dft_apply]
    have hfin :
        ∑ n : ZMod N,
          ZMod.stdAddChar (-(n * k)) •
            Complex.exp (2 * Real.pi * Complex.I * (ν * (n.val : ℝ) / (N : ℝ))) =
        ∑ n : Fin N,
          ZMod.stdAddChar (-(((n : ℕ) : ZMod N) * k)) *
            Complex.exp (2 * Real.pi * Complex.I * (ν * ((n : ℕ) : ℝ) / (N : ℝ))) := by
      refine (Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun n ↦ ?_).symm
      have hn : (ZMod.finEquiv N).toEquiv n = ((n : ℕ) : ZMod N) := by
        cases N with
        | zero => exact (NeZero.ne 0 rfl).elim
        | succ m => exact (Fin.cast_val_eq_self n).symm
      have hnval : (((n : ℕ) : ZMod N)).val = (n : ℕ) := ZMod.val_cast_of_lt n.isLt
      rw [hn, hnval, smul_eq_mul]
    rw [hfin, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
      ZMod.stdAddChar (-((n : ZMod N) * k)) *
        Complex.exp (2 * Real.pi * Complex.I * (ν * (n : ℝ) / (N : ℝ)))) N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have harg : -(((n : ZMod N) * k)) = (((-(n : ℤ) * (k₀ : ℤ) : ℤ)) : ZMod N) := by
      rw [← hk₀]
      push_cast
      ring
    rw [harg, ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [hdft_eq, sum_exp_offGrid N ν k₀ hne, div_ne_zero_iff]
  refine ⟨?_, sub_ne_zero.mpr hne.symm⟩
  intro hsub
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (ν - k₀ : ℝ)) = 1 :=
    (sub_eq_zero.mp hsub).symm
  rw [Complex.exp_eq_one_iff] at hexp
  obtain ⟨m, hm⟩ := hexp
  have hm1 : ((ν - k₀ : ℝ) : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ h2piI
    rw [hm, mul_comm]
  have hmR : (ν - k₀ : ℝ) = (m : ℝ) := Complex.ofReal_injective hm1
  have hνeq : ν = ((m + (k₀ : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact hν (m + (k₀ : ℤ)) hνeq

end OffGridLeakage

end Papers.arxiv_2407_13414

end
