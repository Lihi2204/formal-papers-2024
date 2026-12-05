module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio Dalossa Freire, Isabel Gebauer
   Soares, "Conservation of the passband signal amplitude using a filter based on the Fast
   Fourier Transform algorithm", arXiv:2407.13414, https://arxiv.org/abs/2407.13414. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Real-Signal Discrete Fourier Spectra and Conjugate Symmetry

This module formalizes the structural properties of discrete Fourier transforms (DFT) and
inverse discrete Fourier transforms (IDFT) of real-valued discrete signals on `ZMod N` from
Section 3 of Freire and Soares (`arXiv:2407.13414v1`).

## Main declarations

* Signal embeddings and means: `realToComplex`, `complexReSignal`, `signalMean`, and their
  algebraic API (`realToComplex_def`, `realToComplex_apply`, `realToComplex_zero`,
  `realToComplex_add`, `realToComplex_smul`, `realToComplex_injective`, `complexReSignal_def`,
  `complexReSignal_apply`, `complexReSignal_realToComplex`, `complexReSignal_add`,
  `complexReSignal_smul`, `signalMean_def`, `signalMean_eq_div`, `signalMean_const`,
  `signalMean_add`, `signalMean_smul`, `signalMean_sub_const`).
* Hermitian symmetry predicate: `IsHermitianSpectrum`, `isHermitianSpectrum_def`,
  `isHermitianSpectrum_iff`, `IsHermitianSpectrum.add`, `IsHermitianSpectrum.smul_real`,
  `IsHermitianSpectrum.mul_evenReal`.
* Conjugate symmetry of real-signal DFT: `dft_realToComplex_neg`,
  `isHermitianSpectrum_dft_realToComplex`, `dft_realToComplex_sub_natCast`,
  `dft_realToComplex_zero_eq`, `dft_realToComplex_zero_im`, `dft_realToComplex_zero_re`.
* Even- and odd-length self-conjugate bin structure: `neg_natCast_mid_even`,
  `dft_realToComplex_mid_even_im`, `dft_realToComplex_mid_even_eq`, `neg_eq_self_iff_zero_odd`.
* Converse characterization of real-valued IDFTs: `invDFT_neg_eq_star_of_isHermitianSpectrum`,
  `invDFT_im_eq_zero_of_isHermitianSpectrum`, `invDFT_eq_realToComplex_of_isHermitianSpectrum`,
  `isHermitianSpectrum_iff_invDFT_im_eq_zero`.
* DC bin modification and mean centering: `updateZeroBin`, `updateZeroBin_def`,
  `updateZeroBin_zero`, `updateZeroBin_of_ne_zero`, `invDFT_updateZeroBin`,
  `invDFT_zeroDC_eq_sub_mean`, `invDFT_restoreDC_eq`.
* Even/odd quadrature decomposition and imaginary-part scaling: `evenPart`, `evenPart_def`,
  `evenPart_apply`, `oddPart`, `oddPart_def`, `oddPart_apply`, `evenPart_add_oddPart`,
  `evenPart_neg`, `oddPart_neg`, `dft_evenPart_eq_re`, `dft_oddPart_eq_I_mul_im`,
  `scaleImagSpectrum`, `scaleImagSpectrum_def`, `scaleImagSpectrum_apply`,
  `invDFT_scaleImagSpectrum_dft_real`, `complexReSignal_invDFT_scaleImagSpectrum_two_odd`,
  `complexReSignal_invDFT_scaleImagSpectrum_even`, `erratum_scaleImag_two_cosine_fin4`.

## Source correspondence

* Conjugate symmetry and self-conjugate bins for even `N = 2 * M` and odd `N = 2 * M + 1`:
  Section 3 and Figures `fig: n_even` and `fig: n_odd` of `arXiv:2407.13414v1`.
* DC bin correspondence with the sample mean and zero-centering: Section 3.
* Even/odd quadrature decomposition of the real and imaginary DFT parts: Section 3.

## Formalization Notes

* Section 3 states that multiplying the imaginary components of a filtered FFT vector by `2`
  doubles the amplitude of the wave reconstructed by the inverse FFT. As shown by
  `invDFT_scaleImagSpectrum_dft_real`, scaling imaginary spectral parts by `α` leaves the even
  part `evenPart y` unchanged and scales only the odd part `oddPart y` by `α`. Thus doubling
  doubles purely odd (sine-phase) waves (`complexReSignal_invDFT_scaleImagSpectrum_two_odd`),
  leaves purely even (cosine-phase) waves invariant
  (`complexReSignal_invDFT_scaleImagSpectrum_even`), and fails for the unit cosine signal on
  `ZMod 4` (`erratum_scaleImag_two_cosine_fin4`).
-/

@[expose] public section

namespace Papers.arxiv_2407_13414

open scoped ZMod

section SignalMaps

/-- Embed a real-valued discrete signal on `ZMod N` into `ℂ`. -/
def realToComplex {N : ℕ} (y : ZMod N → ℝ) : ZMod N → ℂ := fun n ↦ (y n : ℂ)

lemma realToComplex_def {N : ℕ} (y : ZMod N → ℝ) :
    realToComplex y = fun n ↦ (y n : ℂ) :=
  rfl

@[simp, grind =]
lemma realToComplex_apply {N : ℕ} (y : ZMod N → ℝ) (n : ZMod N) :
    realToComplex y n = (y n : ℂ) :=
  rfl

@[simp]
lemma realToComplex_zero {N : ℕ} : realToComplex (0 : ZMod N → ℝ) = 0 := by
  ext n
  simp

@[simp]
lemma realToComplex_add {N : ℕ} (y₁ y₂ : ZMod N → ℝ) :
    realToComplex (y₁ + y₂) = realToComplex y₁ + realToComplex y₂ := by
  ext n
  simp

@[simp]
lemma realToComplex_smul {N : ℕ} (c : ℝ) (y : ZMod N → ℝ) :
    realToComplex (c • y) = c • realToComplex y := by
  ext n
  simp [Complex.real_smul]

/-- The real-to-complex signal embedding `realToComplex` is injective. -/
lemma realToComplex_injective {N : ℕ} : Function.Injective (realToComplex (N := N)) := by
  intro y₁ y₂ h
  ext n
  exact Complex.ofReal_injective (congr_fun h n)

/-- Extract the pointwise real part of a complex-valued discrete signal on `ZMod N`. -/
def complexReSignal {N : ℕ} (z : ZMod N → ℂ) : ZMod N → ℝ := fun n ↦ (z n).re

lemma complexReSignal_def {N : ℕ} (z : ZMod N → ℂ) :
    complexReSignal z = fun n ↦ (z n).re :=
  rfl

@[simp, grind =]
lemma complexReSignal_apply {N : ℕ} (z : ZMod N → ℂ) (n : ZMod N) :
    complexReSignal z n = (z n).re :=
  rfl

@[simp]
lemma complexReSignal_realToComplex {N : ℕ} (y : ZMod N → ℝ) :
    complexReSignal (realToComplex y) = y := by
  ext n
  simp

@[simp]
lemma complexReSignal_add {N : ℕ} (z₁ z₂ : ZMod N → ℂ) :
    complexReSignal (z₁ + z₂) = complexReSignal z₁ + complexReSignal z₂ := by
  ext n
  simp

@[simp]
lemma complexReSignal_smul {N : ℕ} (c : ℝ) (z : ZMod N → ℂ) :
    complexReSignal (c • z) = c • complexReSignal z := by
  ext n
  simp [Complex.real_smul]

/-- Arithmetic mean (DC average) of a real-valued discrete signal on `ZMod N`. -/
noncomputable def signalMean {N : ℕ} [NeZero N] (y : ZMod N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : ZMod N, y n

lemma signalMean_def {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    signalMean y = (N : ℝ)⁻¹ * ∑ n : ZMod N, y n :=
  rfl

lemma signalMean_eq_div {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    signalMean y = (∑ n : ZMod N, y n) / N := by
  rw [signalMean_def, div_eq_inv_mul]

@[simp]
lemma signalMean_const {N : ℕ} [NeZero N] (c : ℝ) :
    signalMean (fun _ : ZMod N ↦ c) = c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [signalMean_def, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

lemma signalMean_add {N : ℕ} [NeZero N] (y₁ y₂ : ZMod N → ℝ) :
    signalMean (y₁ + y₂) = signalMean y₁ + signalMean y₂ := by
  simp [signalMean_def, Finset.sum_add_distrib, mul_add]

lemma signalMean_smul {N : ℕ} [NeZero N] (c : ℝ) (y : ZMod N → ℝ) :
    signalMean (c • y) = c * signalMean y := by
  simp only [signalMean_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

lemma signalMean_sub_const {N : ℕ} [NeZero N] (y : ZMod N → ℝ) (c : ℝ) :
    signalMean (fun n ↦ y n - c) = signalMean y - c := by
  have h : (fun n : ZMod N ↦ y n - c) = y + fun _ : ZMod N ↦ -c := by
    ext n
    simp [sub_eq_add_neg]
  rw [h, signalMean_add, signalMean_const, sub_eq_add_neg]

end SignalMaps

section HermitianSpectrum

/-- Conjugate symmetry (Hermitian symmetry) of a discrete frequency spectrum on `ZMod N`:
`X (-k) = star (X k)` for all frequency bins `k`. -/
def IsHermitianSpectrum {N : ℕ} (X : ZMod N → ℂ) : Prop :=
  ∀ k : ZMod N, X (-k) = star (X k)

lemma isHermitianSpectrum_def {N : ℕ} (X : ZMod N → ℂ) :
    IsHermitianSpectrum X = ∀ k : ZMod N, X (-k) = star (X k) :=
  rfl

lemma isHermitianSpectrum_iff {N : ℕ} (X : ZMod N → ℂ) :
    IsHermitianSpectrum X ↔ ∀ k : ZMod N, X (-k) = star (X k) :=
  Iff.rfl

/-- The pointwise sum of two Hermitian spectra is Hermitian. -/
lemma IsHermitianSpectrum.add {N : ℕ} {X₁ X₂ : ZMod N → ℂ}
    (h₁ : IsHermitianSpectrum X₁) (h₂ : IsHermitianSpectrum X₂) :
    IsHermitianSpectrum (X₁ + X₂) := by
  intro k
  simp [h₁ k, h₂ k]

/-- Scaling a Hermitian spectrum by a real scalar preserves Hermitian symmetry. -/
lemma IsHermitianSpectrum.smul_real {N : ℕ} {X : ZMod N → ℂ}
    (hX : IsHermitianSpectrum X) (c : ℝ) :
    IsHermitianSpectrum (c • X) := by
  intro k
  simp [Complex.real_smul, hX k, mul_comm]

/-- Multiplying a Hermitian spectrum pointwise by an even real-valued mask preserves
Hermitian symmetry. -/
lemma IsHermitianSpectrum.mul_evenReal {N : ℕ} {X : ZMod N → ℂ} {M : ZMod N → ℝ}
    (hX : IsHermitianSpectrum X) (hM : ∀ k : ZMod N, M (-k) = M k) :
    IsHermitianSpectrum (realToComplex M * X) := by
  intro k
  simp [hM k, hX k, mul_comm]

end HermitianSpectrum

section RealSignalDFT

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, Complex.star_def,
    ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv]

/-- Conjugate symmetry of the discrete Fourier transform of a real-valued signal on `ZMod N`. -/
theorem dft_realToComplex_neg {N : ℕ} [NeZero N] (y : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (realToComplex y) (-k) = star (𝓕 (realToComplex y) k) := by
  rw [ZMod.dft_apply, ZMod.dft_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, realToComplex_apply, mul_neg, neg_neg, star_mul',
    star_stdAddChar, Complex.star_def, Complex.conj_ofReal, neg_neg, mul_comm]

/-- The discrete Fourier spectrum of any real-valued signal is Hermitian. -/
theorem isHermitianSpectrum_dft_realToComplex {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    IsHermitianSpectrum (𝓕 (realToComplex y)) :=
  dft_realToComplex_neg y

/-- Conjugate symmetry of the discrete Fourier transform of a real signal in natural-number bin
indexing: for `0 < k < N`, bin `N - k` is the complex conjugate of bin `k`. -/
theorem dft_realToComplex_sub_natCast {N : ℕ} [NeZero N] (y : ZMod N → ℝ)
    {k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    𝓕 (realToComplex y) (((N - k : ℕ) : ZMod N)) =
      star (𝓕 (realToComplex y) (k : ZMod N)) := by
  have hne : (k : ZMod N) ≠ 0 := by
    intro hk
    have hval := congrArg ZMod.val hk
    rw [ZMod.val_natCast_of_lt hkN, ZMod.val_zero] at hval
    exact hk0.ne' hval
  have hcast : (((N - k : ℕ) : ZMod N)) = -(k : ZMod N) := by
    rw [← ZMod.natCast_zmod_val (-(k : ZMod N)), ZMod.neg_val, ite_eq_right hne,
      ZMod.val_natCast_of_lt hkN]
  rw [hcast, dft_realToComplex_neg]

/-- The zero-frequency (DC) DFT bin of a real signal equals the real sample sum embedded in `ℂ`. -/
theorem dft_realToComplex_zero_eq {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    𝓕 (realToComplex y) 0 = ((∑ n : ZMod N, y n : ℝ) : ℂ) := by
  rw [ZMod.dft_apply_zero]
  simp

/-- The zero-frequency (DC) DFT bin of a real signal has zero imaginary part. -/
theorem dft_realToComplex_zero_im {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    (𝓕 (realToComplex y) 0).im = 0 := by
  rw [dft_realToComplex_zero_eq, Complex.ofReal_im]

/-- The real part of the zero-frequency (DC) DFT bin equals `N * signalMean y`. -/
theorem dft_realToComplex_zero_re {N : ℕ} [NeZero N] (y : ZMod N → ℝ) :
    (𝓕 (realToComplex y) 0).re = (N : ℝ) * signalMean y := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dft_realToComplex_zero_eq, Complex.ofReal_re, signalMean_def, ← mul_assoc,
    mul_inv_cancel₀ hN, one_mul]

end RealSignalDFT

section SelfConjugateBins

/-- For even signal length `2 * M`, the Nyquist bin index `M` equals its own additive inverse
in `ZMod (2 * M)`. -/
lemma neg_natCast_mid_even (M : ℕ) :
    -((M : ZMod (2 * M))) = (M : ZMod (2 * M)) := by
  apply add_eq_zero_iff_neg_eq.mp
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

/-- For even signal length `2 * M` (`M ≠ 0`), the Nyquist frequency bin `M` of a real-signal
DFT has zero imaginary part. -/
theorem dft_realToComplex_mid_even_im {M : ℕ} [NeZero M] (y : ZMod (2 * M) → ℝ) :
    (𝓕 (realToComplex y) (M : ZMod (2 * M))).im = 0 := by
  have hconj : star (𝓕 (realToComplex y) (M : ZMod (2 * M))) =
      𝓕 (realToComplex y) (M : ZMod (2 * M)) := by
    rw [← dft_realToComplex_neg, neg_natCast_mid_even]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma finEquiv_apply_eq_natCast {N : ℕ} [NeZero N] (n : Fin N) :
    ZMod.finEquiv N n = ((n : ℕ) : ZMod N) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact (Fin.cast_val_eq_self n).symm

/-- For even signal length `2 * M` (`M ≠ 0`), the Nyquist frequency bin `M` of a real-signal
DFT equals the alternating sum `∑ n : Fin (2 * M), (-1) ^ n * y n`. -/
theorem dft_realToComplex_mid_even_eq {M : ℕ} [NeZero M] (y : ZMod (2 * M) → ℝ) :
    𝓕 (realToComplex y) (M : ZMod (2 * M)) =
      ∑ n : Fin (2 * M), (-1 : ℂ) ^ (n : ℕ) * (y (n : ZMod (2 * M)) : ℂ) := by
  rw [ZMod.dft_apply]
  refine (Fintype.sum_equiv (ZMod.finEquiv (2 * M)).toEquiv _ _ fun n ↦ ?_).symm
  have hn : (ZMod.finEquiv (2 * M)).toEquiv n = ((n : ℕ) : ZMod (2 * M)) :=
    finEquiv_apply_eq_natCast n
  rw [hn, smul_eq_mul, realToComplex_apply]
  congr 1
  have harg : -(((n : ℕ) : ZMod (2 * M)) * (M : ZMod (2 * M))) =
      (((-(n : ℤ) * (M : ℤ) : ℤ)) : ZMod (2 * M)) := by
    push_cast
    ring
  rw [harg, ZMod.stdAddChar_coe]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hexp : 2 * Real.pi * Complex.I * ((-(n : ℤ) * (M : ℤ) : ℤ) : ℂ) /
      ((2 * M : ℕ) : ℂ) = (n : ℂ) * -(Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [hexp, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- For odd signal length `2 * M + 1`, the zero-frequency bin is the unique bin equal to its
own additive inverse in `ZMod (2 * M + 1)`. -/
lemma neg_eq_self_iff_zero_odd (M : ℕ) (k : ZMod (2 * M + 1)) : -k = k ↔ k = 0 := by
  constructor
  · intro hk
    have h2k : k + k = 0 := by
      nth_rw 1 [← hk]
      exact neg_add_cancel k
    have hmul : ((2 * (M + 1) : ℕ) : ZMod (2 * M + 1)) = 1 := by
      have hnat : 2 * (M + 1) = (2 * M + 1) + 1 := by ring
      rw [hnat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    calc
      k = 1 * k := (one_mul k).symm
      _ = ((2 * (M + 1) : ℕ) : ZMod (2 * M + 1)) * k := by rw [hmul]
      _ = ((M + 1 : ℕ) : ZMod (2 * M + 1)) * (k + k) := by
        push_cast
        ring
      _ = 0 := by rw [h2k, mul_zero]
  · rintro rfl
    exact neg_zero

end SelfConjugateBins

section HermitianConverse

/-- The inverse DFT of a Hermitian spectrum is invariant under complex conjugation at every
time sample. -/
theorem invDFT_neg_eq_star_of_isHermitianSpectrum {N : ℕ} [NeZero N]
    {X : ZMod N → ℂ} (hX : IsHermitianSpectrum X) (n : ZMod N) :
    star (𝓕⁻ X n) = 𝓕⁻ X n := by
  rw [ZMod.invDFT_apply, smul_eq_mul, star_mul', star_inv₀, star_natCast, star_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun k ↦ ?_
  simp only [Equiv.neg_apply, smul_eq_mul, star_mul', star_stdAddChar, hX k, mul_comm, mul_neg]

/-- Every time sample of the inverse DFT of a Hermitian spectrum has zero imaginary part. -/
theorem invDFT_im_eq_zero_of_isHermitianSpectrum {N : ℕ} [NeZero N]
    {X : ZMod N → ℂ} (hX : IsHermitianSpectrum X) (n : ZMod N) :
    (𝓕⁻ X n).im = 0 := by
  have him := congrArg Complex.im (invDFT_neg_eq_star_of_isHermitianSpectrum hX n)
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- The inverse DFT of a Hermitian spectrum equals the complex embedding of its real part. -/
theorem invDFT_eq_realToComplex_of_isHermitianSpectrum {N : ℕ} [NeZero N]
    {X : ZMod N → ℂ} (hX : IsHermitianSpectrum X) :
    𝓕⁻ X = realToComplex (complexReSignal (𝓕⁻ X)) := by
  ext n
  exact Complex.ext rfl (invDFT_im_eq_zero_of_isHermitianSpectrum hX n)

/-- A spectrum on `ZMod N` (`N ≠ 0`) is Hermitian if and only if its inverse DFT is purely real
at every sample. -/
theorem isHermitianSpectrum_iff_invDFT_im_eq_zero {N : ℕ} [NeZero N] (X : ZMod N → ℂ) :
    IsHermitianSpectrum X ↔ ∀ n : ZMod N, (𝓕⁻ X n).im = 0 := by
  refine ⟨invDFT_im_eq_zero_of_isHermitianSpectrum, fun him ↦ ?_⟩
  have hreal : 𝓕⁻ X = realToComplex (complexReSignal (𝓕⁻ X)) := by
    ext n
    exact Complex.ext rfl (him n)
  have hX : X = 𝓕 (realToComplex (complexReSignal (𝓕⁻ X))) :=
    ((ZMod.dft (N := N)).apply_symm_apply X).symm.trans (congrArg 𝓕 hreal)
  rw [hX]
  exact isHermitianSpectrum_dft_realToComplex _

end HermitianConverse

section ZeroBinDC

/-- Replace the zero-frequency (DC) bin of a discrete spectrum `X : ZMod N → ℂ` with `c`. -/
def updateZeroBin {N : ℕ} (X : ZMod N → ℂ) (c : ℂ) (k : ZMod N) : ℂ :=
  if k = 0 then c else X k

lemma updateZeroBin_def {N : ℕ} (X : ZMod N → ℂ) (c : ℂ) :
    updateZeroBin X c = fun k ↦ if k = 0 then c else X k :=
  rfl

@[simp]
lemma updateZeroBin_zero {N : ℕ} (X : ZMod N → ℂ) (c : ℂ) :
    updateZeroBin X c 0 = c := by
  simp [updateZeroBin]

@[simp]
lemma updateZeroBin_of_ne_zero {N : ℕ} (X : ZMod N → ℂ) (c : ℂ) {k : ZMod N} (hk : k ≠ 0) :
    updateZeroBin X c k = X k := by
  simp [updateZeroBin, hk]

/-- Replacing the zero-frequency bin of `X` with `c` shifts every time-domain sample of the
inverse DFT by `(N : ℂ)⁻¹ * (c - X 0)`. -/
theorem invDFT_updateZeroBin {N : ℕ} [NeZero N] (X : ZMod N → ℂ) (c : ℂ) (n : ZMod N) :
    𝓕⁻ (updateZeroBin X c) n = 𝓕⁻ X n + (N : ℂ)⁻¹ * (c - X 0) := by
  rw [ZMod.invDFT_apply, ZMod.invDFT_apply, smul_eq_mul, smul_eq_mul, ← mul_add]
  congr 1
  have hsplit : ∀ k : ZMod N,
      ZMod.stdAddChar (k * n) • updateZeroBin X c k =
        ZMod.stdAddChar (k * n) • X k +
          if k = 0 then ZMod.stdAddChar (k * n) * (c - X 0) else 0 := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [smul_eq_mul]
    · simp [hk, smul_eq_mul]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    zero_mul, AddChar.map_zero_eq_one, one_mul]

/-- Zeroing out the DC bin of a real signal's DFT subtracts the sample mean `signalMean y` from
every sample upon inverse transformation. -/
theorem invDFT_zeroDC_eq_sub_mean {N : ℕ} [NeZero N] (y : ZMod N → ℝ) (n : ZMod N) :
    𝓕⁻ (updateZeroBin (𝓕 (realToComplex y)) 0) n = ((y n - signalMean y : ℝ) : ℂ) := by
  rw [invDFT_updateZeroBin, (ZMod.dft (N := N)).symm_apply_apply, realToComplex_apply,
    dft_realToComplex_zero_eq, zero_sub, mul_neg, signalMean_def]
  push_cast
  ring

/-- Restoring the DC bin of a zero-DC spectrum `X` (`X 0 = 0`) to `𝓕 (realToComplex y) 0` adds
the sample mean `signalMean y` to every sample of `𝓕⁻ X`. -/
theorem invDFT_restoreDC_eq {N : ℕ} [NeZero N] (y : ZMod N → ℝ) (X : ZMod N → ℂ)
    (h0 : X 0 = 0) (n : ZMod N) :
    𝓕⁻ (updateZeroBin X (𝓕 (realToComplex y) 0)) n = 𝓕⁻ X n + (signalMean y : ℂ) := by
  rw [invDFT_updateZeroBin, h0, sub_zero, dft_realToComplex_zero_eq, signalMean_def]
  push_cast
  rfl

end ZeroBinDC

section QuadratureAndImagScaling

/-- Even part `(y n + y (-n)) / 2` of a real-valued signal on `ZMod N`. -/
noncomputable def evenPart {N : ℕ} (y : ZMod N → ℝ) (n : ZMod N) : ℝ := (y n + y (-n)) / 2

lemma evenPart_def {N : ℕ} (y : ZMod N → ℝ) :
    evenPart y = fun n ↦ (y n + y (-n)) / 2 :=
  rfl

@[simp, grind =]
lemma evenPart_apply {N : ℕ} (y : ZMod N → ℝ) (n : ZMod N) :
    evenPart y n = (y n + y (-n)) / 2 :=
  rfl

/-- Odd part `(y n - y (-n)) / 2` of a real-valued signal on `ZMod N`. -/
noncomputable def oddPart {N : ℕ} (y : ZMod N → ℝ) (n : ZMod N) : ℝ := (y n - y (-n)) / 2

lemma oddPart_def {N : ℕ} (y : ZMod N → ℝ) :
    oddPart y = fun n ↦ (y n - y (-n)) / 2 :=
  rfl

@[simp, grind =]
lemma oddPart_apply {N : ℕ} (y : ZMod N → ℝ) (n : ZMod N) :
    oddPart y n = (y n - y (-n)) / 2 :=
  rfl

lemma evenPart_add_oddPart {N : ℕ} (y : ZMod N → ℝ) (n : ZMod N) :
    evenPart y n + oddPart y n = y n := by
  simp only [evenPart_apply, oddPart_apply]
  ring

lemma evenPart_neg {N : ℕ} (y : ZMod N → ℝ) (n : ZMod N) :
    evenPart y (-n) = evenPart y n := by
  simp only [evenPart_apply, neg_neg]
  ring

lemma oddPart_neg {N : ℕ} (y : ZMod N → ℝ) (n : ZMod N) :
    oddPart y (-n) = -oddPart y n := by
  simp only [oddPart_apply, neg_neg]
  ring

/-- The discrete Fourier transform of the even part of a real signal equals the real part of its
discrete Fourier transform. -/
theorem dft_evenPart_eq_re {N : ℕ} [NeZero N] (y : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (realToComplex (evenPart y)) k = ((𝓕 (realToComplex y) k).re : ℂ) := by
  have hsplit : realToComplex (evenPart y) =
      (2 : ℂ)⁻¹ • (realToComplex y + fun n ↦ realToComplex y (-n)) := by
    ext n
    simp [smul_eq_mul]
    ring
  rw [hsplit, map_smul, map_add, ZMod.dft_comp_neg, Pi.smul_apply, Pi.add_apply,
    dft_realToComplex_neg, Complex.star_def, Complex.add_conj, smul_eq_mul]
  push_cast
  ring

/-- The discrete Fourier transform of the odd part of a real signal equals `I` times the imaginary
part of its discrete Fourier transform. -/
theorem dft_oddPart_eq_I_mul_im {N : ℕ} [NeZero N] (y : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (realToComplex (oddPart y)) k = ((𝓕 (realToComplex y) k).im : ℂ) * Complex.I := by
  have hsplit : realToComplex (oddPart y) =
      (2 : ℂ)⁻¹ • (realToComplex y - fun n ↦ realToComplex y (-n)) := by
    ext n
    simp [smul_eq_mul]
    ring
  rw [hsplit, map_smul, map_sub, ZMod.dft_comp_neg, Pi.smul_apply, Pi.sub_apply,
    dft_realToComplex_neg, Complex.star_def, Complex.sub_conj, smul_eq_mul]
  push_cast
  ring

/-- Scale the imaginary part of every frequency bin of `X : ZMod N → ℂ` by a real factor `α`,
leaving the real part unchanged. -/
def scaleImagSpectrum {N : ℕ} (α : ℝ) (X : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ((X k).re : ℂ) + (α : ℂ) * ((X k).im : ℂ) * Complex.I

lemma scaleImagSpectrum_def {N : ℕ} (α : ℝ) (X : ZMod N → ℂ) :
    scaleImagSpectrum α X =
      fun k ↦ ((X k).re : ℂ) + (α : ℂ) * ((X k).im : ℂ) * Complex.I :=
  rfl

@[simp, grind =]
lemma scaleImagSpectrum_apply {N : ℕ} (α : ℝ) (X : ZMod N → ℂ) (k : ZMod N) :
    scaleImagSpectrum α X k = ((X k).re : ℂ) + (α : ℂ) * ((X k).im : ℂ) * Complex.I :=
  rfl

/-- Scaling the imaginary part of a real signal's DFT by `α` and applying the inverse DFT
yields `evenPart y + α • oddPart y`. -/
theorem invDFT_scaleImagSpectrum_dft_real {N : ℕ} [NeZero N]
    (α : ℝ) (y : ZMod N → ℝ) (n : ZMod N) :
    𝓕⁻ (scaleImagSpectrum α (𝓕 (realToComplex y))) n =
      ((evenPart y n + α * oddPart y n : ℝ) : ℂ) := by
  have hspec : scaleImagSpectrum α (𝓕 (realToComplex y)) =
      𝓕 (realToComplex (evenPart y) + (α : ℂ) • realToComplex (oddPart y)) := by
    ext k
    simp only [scaleImagSpectrum_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, dft_evenPart_eq_re, dft_oddPart_eq_I_mul_im]
    ring
  rw [hspec, (ZMod.dft (N := N)).symm_apply_apply]
  simp

/-- For a purely odd real signal (`y (-n) = -y n`), doubling the imaginary components of its DFT
and inverting doubles the signal pointwise. -/
theorem complexReSignal_invDFT_scaleImagSpectrum_two_odd {N : ℕ} [NeZero N]
    {y : ZMod N → ℝ} (hy : ∀ n, y (-n) = -y n) (n : ZMod N) :
    complexReSignal (𝓕⁻ (scaleImagSpectrum 2 (𝓕 (realToComplex y)))) n = 2 * y n := by
  have heven : evenPart y n = 0 := by
    simp [evenPart_apply, hy n]
  have hodd : oddPart y n = y n := by
    simp only [oddPart_apply, hy n]
    ring
  rw [complexReSignal_apply, invDFT_scaleImagSpectrum_dft_real, heven, hodd, zero_add,
    Complex.ofReal_re]

/-- For a purely even real signal (`y (-n) = y n`), scaling the imaginary components of its DFT by
any real factor `α` and inverting leaves the signal unchanged. -/
theorem complexReSignal_invDFT_scaleImagSpectrum_even {N : ℕ} [NeZero N]
    {y : ZMod N → ℝ} (hy : ∀ n, y (-n) = y n) (α : ℝ) (n : ZMod N) :
    complexReSignal (𝓕⁻ (scaleImagSpectrum α (𝓕 (realToComplex y)))) n = y n := by
  have heven : evenPart y n = y n := by
    simp only [evenPart_apply, hy n]
    ring
  have hodd : oddPart y n = 0 := by
    simp [oddPart_apply, hy n]
  rw [complexReSignal_apply, invDFT_scaleImagSpectrum_dft_real, heven, hodd, mul_zero, add_zero,
    Complex.ofReal_re]

/-- Counterexample showing that doubling the imaginary components of a real signal's DFT does not
double the amplitude of a cosine wave: for `y n = cos (2 * π * n / 4)` on `ZMod 4`, we have
`y 0 = 1` and scaling the imaginary DFT components by `2` recovers `y` identically. -/
theorem erratum_scaleImag_two_cosine_fin4 :
    let y : ZMod 4 → ℝ := fun n ↦ Real.cos (2 * Real.pi * (n.val : ℝ) / 4)
    y 0 = 1 ∧ complexReSignal (𝓕⁻ (scaleImagSpectrum 2 (𝓕 (realToComplex y)))) = y := by
  intro y
  have hy0 : y 0 = 1 := by
    simp [y]
  have hy_even : ∀ n : ZMod 4, y (-n) = y n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hlt : n.val < 4 := ZMod.val_lt n
      have hval : (-n).val = 4 - n.val := by
        rw [ZMod.neg_val, ite_eq_right hn]
      simp only [y, hval, Nat.cast_sub hlt.le, Nat.cast_ofNat]
      have hangle : 2 * Real.pi * (4 - (n.val : ℝ)) / 4 =
          2 * Real.pi - 2 * Real.pi * (n.val : ℝ) / 4 := by
        ring
      rw [hangle, Real.cos_two_pi_sub]
  refine ⟨hy0, ?_⟩
  ext n
  exact complexReSignal_invDFT_scaleImagSpectrum_even hy_even 2 n

end QuadratureAndImagScaling

end Papers.arxiv_2407_13414
