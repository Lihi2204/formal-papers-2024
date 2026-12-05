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

public import Papers.arxiv_2407_13414.AmplitudeConservation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Equiripple FIR Filter Comparison and Five-Tone Benchmark Simulation

This module formalizes causal and cyclic finite impulse response (FIR) filters, equiripple
band-pass filter specifications, sinusoidal steady-state and cyclic frequency responses, RMSE
comparison against shifted-symmetric FFT filtering, and the five-tone simulation benchmark from
Freire and Soares (`arXiv:2407.13414`):

1. **Causal and cyclic FIR filters**: `FIRFilter`, `firConvolve`, `firCyclicConvolve`,
   `firFreqResponse`, steady-state sinusoidal response (`firConvolve_sinusoid_steadyState`,
   `firConvolve_sinusoid_steadyState_re`), cyclic sinusoidal response
   (`firCyclicConvolve_sinusoid`), and exact cyclic RMSE in terms of frequency-response deviation
   (`signalRMSE_sq_firCyclicConvolve_sinusoid`).
2. **Equiripple band-pass specifications and concrete witnesses**: `EquirippleBandpassSpec`,
   `IsEquirippleBandpass`, the benchmark band specifications `firSpec3to80` and `firSpec39to41`,
   the concrete 3-tap band-pass filter `bandpassNotchFIR` with its closed-form frequency response
   and non-vacuity witness `exists_isEquirippleBandpass`, and `fft_zero_rmse_vs_fir_pos_rmse`.
3. **Five-tone simulation benchmark and off-grid sample-count discrepancy**: `fiveToneFreqs`,
   `fiveToneSignal`, mode energy and orthogonality (`sum_sinMode_sq`, `sum_sinMode_mul_eq_zero`,
   `sum_fiveToneSignal_sq`), exact single-tone and broadband isolation
   (`filterIntervalShifted_fiveTone_3Hz`, `filterPoint_fiveTone_3Hz`,
   `filterIntervalShifted_fiveTone_10Hz`, `filterIntervalShifted_fiveTone_20Hz`,
   `filterIntervalShifted_fiveTone_40Hz`, `filterPoint_fiveTone_40Hz`,
   `filterIntervalShifted_fiveTone_80Hz`, `filterIntervalShifted_fiveTone_broad`), noisy RMSE
   improvement (`signalRMSE_fiveTone_broad_noisy`, `signalRMSE_fiveTone_40Hz_noisy`), and the
   1777-sample off-grid discrepancy (`erratum_fiveTone_1777_off_grid`).

## Main declarations

* `FIRFilter`, `firConvolve`, `firCyclicConvolve`, `firFreqResponse`,
  `firConvolve_sinusoid_steadyState`, `firCyclicConvolve_sinusoid`,
  `signalRMSE_sq_firCyclicConvolve_sinusoid`: FIR time- and frequency-domain operators and
  sinusoidal error analysis.
* `EquirippleBandpassSpec`, `IsEquirippleBandpass`, `firSpec3to80`, `firSpec39to41`,
  `bandpassNotchFIR`, `exists_isEquirippleBandpass`, `isEquirippleBandpass_passband_bounds`,
  `isEquirippleBandpass_rmse_ge`, `fft_zero_rmse_vs_fir_pos_rmse`: equiripple band-pass
  specifications, non-vacuity witness, and FFT-vs-FIR RMSE separation.
* `fiveToneFreqs`, `fiveToneSignal`, `sum_sinMode_sq`, `sum_sinMode_mul_eq_zero`,
  `sum_fiveToneSignal_sq`, `firSpec3to80_fiveTone_passband`, `firSpec39to41_fiveTone_split`,
  `erratum_fiveTone_1777_off_grid`: five-tone simulation benchmark, orthogonality, FIR
  bandpass comparison, and off-grid sample-count analysis.

## Source correspondence

* Sections 5, 6.1, 6.2, Table 1, and Section 7 of `main.tex`:
  five-tone simulation at `fs = 1770` Hz, equiripple FIR filter specifications on `3..80` Hz
  and `39..41` Hz, and RMSE comparison between shifted-symmetric FFT and equiripple FIR filters.

## Formalization Notes

* Section 6.1 describes sampling a 1-second five-tone signal (`3, 10, 20, 40, 80` Hz) at
  `fs = 1770` Hz to obtain `1777` measurements. With `N = 1777` and `fs = 1770` Hz, none of the
  five frequencies lies on the discrete frequency grid `freqGrid 1777 1770`, so
  `pointFreqIdx 1777 1770` returns `none` for all five tones, whereas `N = 1770` places all five
  tones on exact integer bins (`erratum_fiveTone_1777_off_grid`).
-/

@[expose] public section

namespace Papers.arxiv_2407_13414

open scoped BigOperators InnerProductSpace ZMod

/-! ### Causal and Cyclic FIR Filters -/

section FIRFilters

/-- Causal finite impulse response (FIR) filter of order `order` (having `order + 1` real taps)
operating at positive sampling frequency `fs` (in Hz). -/
@[ext]
structure FIRFilter (order : ℕ) where
  /-- Impulse-response coefficients `h[0], ..., h[order]`. -/
  taps : Fin (order + 1) → ℝ
  /-- Sampling frequency in Hz (`fs > 0`). -/
  fs : ℝ
  /-- Positivity of the sampling frequency. -/
  fs_pos : 0 < fs

/-- Causal linear convolution of a real-valued sequence `y : ℕ → ℝ` with an `M`-th order FIR
filter `h`, zero-padded for negative time indices. -/
def firConvolve {M : ℕ} (h : FIRFilter M) (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m : Fin (M + 1), h.taps m * (if m.val ≤ n then y (n - m.val) else 0)

/-- Definitional unfolding for `firConvolve`. -/
theorem firConvolve_def {M : ℕ} (h : FIRFilter M) (y : ℕ → ℝ) :
    firConvolve h y =
      fun n ↦ ∑ m : Fin (M + 1), h.taps m * (if m.val ≤ n then y (n - m.val) else 0) :=
  rfl

/-- Pointwise evaluation formula for `firConvolve`. -/
@[simp, grind =]
theorem firConvolve_apply {M : ℕ} (h : FIRFilter M) (y : ℕ → ℝ) (n : ℕ) :
    firConvolve h y n =
      ∑ m : Fin (M + 1), h.taps m * (if m.val ≤ n then y (n - m.val) else 0) :=
  rfl

/-- Cyclic (periodic) convolution of a discrete signal `y : ZMod N → ℝ` with an `M`-th order FIR
filter `h` on `ZMod N`. -/
def firCyclicConvolve {M N : ℕ} (h : FIRFilter M) (y : ZMod N → ℝ) (n : ZMod N) : ℝ :=
  ∑ m : Fin (M + 1), h.taps m * y (n - (m.val : ZMod N))

/-- Definitional unfolding for `firCyclicConvolve`. -/
theorem firCyclicConvolve_def {M N : ℕ} (h : FIRFilter M) (y : ZMod N → ℝ) :
    firCyclicConvolve h y = fun n ↦ ∑ m : Fin (M + 1), h.taps m * y (n - (m.val : ZMod N)) :=
  rfl

/-- Pointwise evaluation formula for `firCyclicConvolve`. -/
@[simp, grind =]
theorem firCyclicConvolve_apply {M N : ℕ} (h : FIRFilter M) (y : ZMod N → ℝ) (n : ZMod N) :
    firCyclicConvolve h y n = ∑ m : Fin (M + 1), h.taps m * y (n - (m.val : ZMod N)) :=
  rfl

/-- Discrete-time frequency response `H(f) = ∑ m, h[m] * exp (-2 * π * I * (f / fs) * m)` of an
`M`-th order FIR filter `h` evaluated at analog frequency `f` (in Hz). -/
noncomputable def firFreqResponse {M : ℕ} (h : FIRFilter M) (f : ℝ) : ℂ :=
  ∑ m : Fin (M + 1),
    (h.taps m : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((f / h.fs : ℝ) : ℂ) * (m.val : ℂ))

/-- Definitional unfolding for `firFreqResponse`. -/
theorem firFreqResponse_def {M : ℕ} (h : FIRFilter M) :
    firFreqResponse h = fun f : ℝ ↦
      ∑ m : Fin (M + 1),
        (h.taps m : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((f / h.fs : ℝ) : ℂ) * (m.val : ℂ)) :=
  rfl

/-- Pointwise evaluation formula for `firFreqResponse`. -/
@[simp, grind =]
theorem firFreqResponse_apply {M : ℕ} (h : FIRFilter M) (f : ℝ) :
    firFreqResponse h f =
      ∑ m : Fin (M + 1),
        (h.taps m : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((f / h.fs : ℝ) : ℂ) * (m.val : ℂ)) :=
  rfl

private lemma re_ofReal_mul_exp_ofReal_mul_I (c θ : ℝ) :
    ((c : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = c * Real.cos θ := by
  rw [Complex.exp_mul_I, Complex.mul_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Steady-state sinusoidal response of a causal `M`-th order FIR filter `h` (real-valued form):
for `M ≤ n`, causal convolution of `t ↦ A * cos (2 * π * (f / fs) * t + φ)` equals the real part
of `A * exp (I * φ) * firFreqResponse h f * exp (2 * π * I * (f / fs) * n)`. -/
theorem firConvolve_sinusoid_steadyState_re {M : ℕ} (h : FIRFilter M) (A f φ : ℝ) {n : ℕ}
    (hn : M ≤ n) :
    firConvolve h (fun t ↦ A * Real.cos (2 * Real.pi * (f / h.fs) * (t : ℝ) + φ)) n =
      ((A : ℂ) * Complex.exp (Complex.I * φ) * firFreqResponse h f *
        Complex.exp (2 * Real.pi * Complex.I * (f / h.fs) * (n : ℂ))).re := by
  rw [firConvolve_apply, firFreqResponse_apply, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmn : m.val ≤ n := (Nat.lt_succ_iff.mp m.isLt).trans hn
  rw [ite_eq_left hmn, Nat.cast_sub hmn]
  let θ : ℝ := 2 * Real.pi * (f / h.fs) * ((n : ℝ) - (m.val : ℝ)) + φ
  have hprod :
      (A : ℂ) * Complex.exp (Complex.I * φ) *
        ((h.taps m : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((f / h.fs : ℝ) : ℂ) * (m.val : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (f / h.fs) * (n : ℂ)) =
        ((h.taps m * A : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    have hexp :
        Complex.exp (Complex.I * φ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((f / h.fs : ℝ) : ℂ) * (m.val : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (f / h.fs) * (n : ℂ)) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [θ]
      push_cast
      ring
    rw [← hexp]
    push_cast
    ring
  rw [hprod, re_ofReal_mul_exp_ofReal_mul_I]
  ring

/-- Steady-state sinusoidal response of a causal `M`-th order FIR filter `h` (complex-embedded
form). -/
theorem firConvolve_sinusoid_steadyState {M : ℕ} (h : FIRFilter M) (A f φ : ℝ) {n : ℕ}
    (hn : M ≤ n) :
    (firConvolve h (fun t ↦ A * Real.cos (2 * Real.pi * (f / h.fs) * (t : ℝ) + φ)) n : ℂ) =
      (((A : ℂ) * Complex.exp (Complex.I * φ) * firFreqResponse h f *
        Complex.exp (2 * Real.pi * Complex.I * (f / h.fs) * (n : ℂ))).re : ℂ) :=
  congrArg Complex.ofReal (firConvolve_sinusoid_steadyState_re h A f φ hn)

private lemma sinusoid_eq_re_mul_stdAddChar {N k₀ : ℕ} [NeZero N] (A φ : ℝ) (x : ZMod N) :
    sinusoid N k₀ A φ x =
      ((A : ℂ) * Complex.exp (Complex.I * φ) * ZMod.stdAddChar (x * (k₀ : ZMod N))).re := by
  have hcast : x * (k₀ : ZMod N) = (((x.val * k₀ : ℕ) : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]
  let θ : ℝ := 2 * Real.pi * ((k₀ : ℝ) * (x.val : ℝ)) / (N : ℝ) + φ
  have hprod :
      (A : ℂ) * Complex.exp (Complex.I * φ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x.val * k₀ : ℕ) : ℤ) : ℂ) / (N : ℂ)) =
        (A : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [θ]
    push_cast
    ring
  rw [hprod, re_ofReal_mul_exp_ofReal_mul_I, sinusoid_apply]

/-- Cyclic sinusoidal response of an `M`-th order FIR filter `h` on `ZMod N`: convolving `h`
cyclically with `sinusoid N k₀ A φ` multiplies the complex phasor by
`firFreqResponse h (freqGrid N h.fs k₀)`. -/
theorem firCyclicConvolve_sinusoid {M N k₀ : ℕ} [NeZero N] (h : FIRFilter M) (A φ : ℝ)
    (n : ZMod N) :
    firCyclicConvolve h (sinusoid N k₀ A φ) n =
      ((A : ℂ) * Complex.exp (Complex.I * φ) * firFreqResponse h (freqGrid N h.fs k₀) *
        ZMod.stdAddChar (n * (k₀ : ZMod N))).re := by
  have hfs : (h.fs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.fs_pos.ne'
  have hdiv : ((freqGrid N h.fs k₀ / h.fs : ℝ) : ℂ) = (k₀ : ℂ) / (N : ℂ) := by
    rw [freqGrid_apply]
    push_cast
    field_simp
  rw [firCyclicConvolve_apply, firFreqResponse_apply, Finset.mul_sum, Finset.sum_mul,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sinusoid_eq_re_mul_stdAddChar A φ (n - (m.val : ZMod N))]
  have harg : (n - (m.val : ZMod N)) * (k₀ : ZMod N) =
      n * (k₀ : ZMod N) + (((-(m.val : ℤ) * (k₀ : ℤ) : ℤ)) : ZMod N) := by
    push_cast
    ring
  have hchar :
      (ZMod.stdAddChar ((n - (m.val : ZMod N)) * (k₀ : ZMod N)) : ℂ) =
        ZMod.stdAddChar (n * (k₀ : ZMod N)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((freqGrid N h.fs k₀ / h.fs : ℝ) : ℂ) *
            (m.val : ℂ)) := by
    rw [harg, AddChar.map_add_eq_mul, ZMod.stdAddChar_coe, hdiv]
    congr 1
    push_cast
    ring_nf
  have hterm :
      (A : ℂ) * Complex.exp (Complex.I * φ) *
        ((h.taps m : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((freqGrid N h.fs k₀ / h.fs : ℝ) : ℂ) *
            (m.val : ℂ))) *
        ZMod.stdAddChar (n * (k₀ : ZMod N)) =
        ((h.taps m : ℂ) * ((A : ℂ) * Complex.exp (Complex.I * φ) *
          ZMod.stdAddChar ((n - (m.val : ZMod N)) * (k₀ : ZMod N)))) := by
    rw [hchar]
    ring
  rw [hterm, Complex.re_ofReal_mul]

private lemma natCast_ne_neg_natCast {N k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hNyq : 2 * k₀ < N) :
    (k₀ : ZMod N) ≠ -(k₀ : ZMod N) := by
  intro heq
  have hzero : ((2 * k₀ : ℕ) : ZMod N) = 0 := by
    push_cast
    rw [two_mul]
    nth_rw 1 [heq]
    rw [neg_add_cancel]
  have hdvd : N ∣ 2 * k₀ := (ZMod.natCast_eq_zero_iff (2 * k₀) N).mp hzero
  have hle : N ≤ 2 * k₀ := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma norm_exp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

/-- Total energy of any discrete sinusoid `sinusoid N k₀ A φ` on `ZMod N` when `1 ≤ k₀` and
`2 * k₀ < N` equals `(N : ℝ) * A ^ 2 / 2`. -/
theorem sum_sinusoid_sq {N k₀ : ℕ} [NeZero N] (hk₀ : 1 ≤ k₀) (hNyq : 2 * k₀ < N) (A φ : ℝ) :
    ∑ n : ZMod N, sinusoid N k₀ A φ n ^ 2 = (N : ℝ) * A ^ 2 / 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hk₀_ne : (k₀ : ZMod N) ≠ -(k₀ : ZMod N) := natCast_ne_neg_natCast hk₀ hNyq
  have hplanch := ZMod.sum_norm_dft_sq_eq (realToComplex (sinusoid N k₀ A φ))
  have htime :
      ∑ n : ZMod N, ‖realToComplex (sinusoid N k₀ A φ) n‖ ^ 2 =
        ∑ n : ZMod N, sinusoid N k₀ A φ n ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [realToComplex_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hfreq_term : ∀ k : ZMod N,
      ‖𝓕 (realToComplex (sinusoid N k₀ A φ)) k‖ ^ 2 =
        (if k = (k₀ : ZMod N) then (N : ℝ) ^ 2 * A ^ 2 / 4 else 0) +
          (if k = -(k₀ : ZMod N) then (N : ℝ) ^ 2 * A ^ 2 / 4 else 0) := by
    intro k
    rw [dft_sinusoid]
    by_cases h1 : k = (k₀ : ZMod N)
    · rw [ite_eq_left h1, ite_eq_right (h1 ▸ hk₀_ne), ite_eq_left h1,
        ite_eq_right (h1 ▸ hk₀_ne)]
      simp only [mul_one, mul_zero, add_zero, norm_mul, Complex.norm_natCast, norm_div,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, norm_exp_I_mul_ofReal]
      rw [mul_pow, div_pow, sq_abs]
      ring
    · by_cases h2 : k = -(k₀ : ZMod N)
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
        have hexp_neg : ‖Complex.exp (-Complex.I * (φ : ℂ))‖ = 1 := by
          have heq : -Complex.I * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) := by
            push_cast
            ring
          rw [heq, norm_exp_I_mul_ofReal]
        simp only [mul_zero, zero_add, mul_one, norm_mul, Complex.norm_natCast, norm_div,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, hexp_neg]
        rw [mul_pow, div_pow, sq_abs]
        ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
        simp
  have hfreq :
      ∑ k : ZMod N, ‖𝓕 (realToComplex (sinusoid N k₀ A φ)) k‖ ^ 2 =
        (N : ℝ) * ((N : ℝ) * A ^ 2 / 2) := by
    simp_rw [hfreq_term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [htime, hfreq] at hplanch
  exact (mul_left_cancel₀ hN0 hplanch).symm

/-- Exact squared RMSE of cyclic FIR filtering on a discrete sinusoid `sinusoid N k₀ A φ`
(`1 ≤ k₀`, `2 * k₀ < N`), expressed in terms of `‖firFreqResponse h (freqGrid N h.fs k₀) - 1‖`. -/
theorem signalRMSE_sq_firCyclicConvolve_sinusoid {M N k₀ : ℕ} [NeZero N] (h : FIRFilter M)
    (hk₀ : 1 ≤ k₀) (hNyq : 2 * k₀ < N) (A φ : ℝ) :
    signalRMSE (firCyclicConvolve h (sinusoid N k₀ A φ)) (sinusoid N k₀ A φ) ^ 2 =
      (1 / 2 : ℝ) * A ^ 2 * ‖firFreqResponse h (freqGrid N h.fs k₀) - 1‖ ^ 2 := by
  let z : ℂ := (A : ℂ) * Complex.exp (Complex.I * φ)
  let H : ℂ := firFreqResponse h (freqGrid N h.fs k₀)
  let w : ℂ := z * (H - 1)
  have hw_polar : w = (‖w‖ : ℂ) * Complex.exp (Complex.I * Complex.arg w) := by
    rw [mul_comm (Complex.I : ℂ)]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm
  have hdiff : ∀ n : ZMod N,
      firCyclicConvolve h (sinusoid N k₀ A φ) n - sinusoid N k₀ A φ n =
        sinusoid N k₀ ‖w‖ (Complex.arg w) n := by
    intro n
    rw [firCyclicConvolve_sinusoid, sinusoid_eq_re_mul_stdAddChar A φ n,
      sinusoid_eq_re_mul_stdAddChar ‖w‖ (Complex.arg w) n, ← hw_polar, ← Complex.sub_re]
    congr 1
    simp only [w, z, H]
    ring
  have hnonneg :
      0 ≤ (N : ℝ)⁻¹ *
        ∑ n : ZMod N, (firCyclicConvolve h (sinusoid N k₀ A φ) n - sinusoid N k₀ A φ n) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
  rw [signalRMSE_def, Real.sq_sqrt hnonneg]
  simp_rw [hdiff]
  rw [sum_sinusoid_sq hk₀ hNyq ‖w‖ (Complex.arg w)]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hw_norm : ‖w‖ ^ 2 = A ^ 2 * ‖H - 1‖ ^ 2 := by
    simp only [w, z, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_ofReal, mul_one,
      mul_pow, sq_abs]
  rw [hw_norm]
  have hcancel : (N : ℝ)⁻¹ * ((N : ℝ) * (A ^ 2 * ‖H - 1‖ ^ 2) / 2) =
      (1 / 2 : ℝ) * A ^ 2 * ‖H - 1‖ ^ 2 := by
    field_simp
  exact hcancel

end FIRFilters

/-! ### Equiripple Band-Pass Filter Specifications and Concrete Witnesses -/

section EquirippleSpecifications

/-- Design specification for an equiripple band-pass FIR filter with sampling rate `fs`, lower
stopband `[0, Fstop1]` (attenuation `Dstop1`), passband `[Fpass1, Fpass2]` (ripple `Dpass < 1`),
and upper stopband `[Fstop2, fs / 2]` (attenuation `Dstop2`). -/
@[ext]
structure EquirippleBandpassSpec where
  /-- Sampling frequency in Hz. -/
  fs : ℝ
  /-- Upper edge of the lower stopband in Hz. -/
  Fstop1 : ℝ
  /-- Lower edge of the passband in Hz. -/
  Fpass1 : ℝ
  /-- Upper edge of the passband in Hz. -/
  Fpass2 : ℝ
  /-- Lower edge of the upper stopband in Hz. -/
  Fstop2 : ℝ
  /-- Maximum stopband ripple on `[0, Fstop1]`. -/
  Dstop1 : ℝ
  /-- Maximum passband ripple around unit gain on `[Fpass1, Fpass2]`. -/
  Dpass : ℝ
  /-- Maximum stopband ripple on `[Fstop2, fs / 2]`. -/
  Dstop2 : ℝ
  /-- Positivity of `Fstop1`. -/
  Fstop1_pos : 0 < Fstop1
  /-- Strict separation between lower stopband and passband (`Fstop1 < Fpass1`). -/
  Fstop1_lt_Fpass1 : Fstop1 < Fpass1
  /-- Non-degeneracy of passband (`Fpass1 < Fpass2`). -/
  Fpass1_lt_Fpass2 : Fpass1 < Fpass2
  /-- Strict separation between passband and upper stopband (`Fpass2 < Fstop2`). -/
  Fpass2_lt_Fstop2 : Fpass2 < Fstop2
  /-- Upper stopband edge strictly below Nyquist (`Fstop2 < fs / 2`). -/
  Fstop2_lt_nyquist : Fstop2 < fs / 2
  /-- Positivity of `Dstop1`. -/
  Dstop1_pos : 0 < Dstop1
  /-- Positivity of `Dpass`. -/
  Dpass_pos : 0 < Dpass
  /-- Passband ripple strictly less than `1`. -/
  Dpass_lt_one : Dpass < 1
  /-- Positivity of `Dstop2`. -/
  Dstop2_pos : 0 < Dstop2

/-- Predicate stating that an `M`-th order FIR filter `h` meets the equiripple band-pass
frequency-domain specification `spec`. -/
def IsEquirippleBandpass {M : ℕ} (h : FIRFilter M) (spec : EquirippleBandpassSpec) : Prop :=
  h.fs = spec.fs ∧
    (∀ f ∈ Set.Icc spec.Fpass1 spec.Fpass2, |‖firFreqResponse h f‖ - 1| ≤ spec.Dpass) ∧
    (∀ f ∈ Set.Icc 0 spec.Fstop1, ‖firFreqResponse h f‖ ≤ spec.Dstop1) ∧
    (∀ f ∈ Set.Icc spec.Fstop2 (spec.fs / 2), ‖firFreqResponse h f‖ ≤ spec.Dstop2)

/-- Definitional unfolding for `IsEquirippleBandpass`. -/
theorem isEquirippleBandpass_def {M : ℕ} (h : FIRFilter M) (spec : EquirippleBandpassSpec) :
    IsEquirippleBandpass h spec =
      (h.fs = spec.fs ∧
        (∀ f ∈ Set.Icc spec.Fpass1 spec.Fpass2, |‖firFreqResponse h f‖ - 1| ≤ spec.Dpass) ∧
        (∀ f ∈ Set.Icc 0 spec.Fstop1, ‖firFreqResponse h f‖ ≤ spec.Dstop1) ∧
        (∀ f ∈ Set.Icc spec.Fstop2 (spec.fs / 2), ‖firFreqResponse h f‖ ≤ spec.Dstop2)) :=
  rfl

/-- Logical equivalence unfolding for `IsEquirippleBandpass`. -/
theorem isEquirippleBandpass_iff {M : ℕ} (h : FIRFilter M) (spec : EquirippleBandpassSpec) :
    IsEquirippleBandpass h spec ↔
      h.fs = spec.fs ∧
        (∀ f ∈ Set.Icc spec.Fpass1 spec.Fpass2, |‖firFreqResponse h f‖ - 1| ≤ spec.Dpass) ∧
        (∀ f ∈ Set.Icc 0 spec.Fstop1, ‖firFreqResponse h f‖ ≤ spec.Dstop1) ∧
        (∀ f ∈ Set.Icc spec.Fstop2 (spec.fs / 2), ‖firFreqResponse h f‖ ≤ spec.Dstop2) :=
  Iff.rfl

/-- Benchmark equiripple band-pass filter specification for the `3` to `80` Hz passband at
`fs = 2000` Hz. -/
def firSpec3to80 : EquirippleBandpassSpec where
  fs := 2000
  Fstop1 := 2.5
  Fpass1 := 3
  Fpass2 := 80
  Fstop2 := 80.5
  Dstop1 := 0.001
  Dpass := 0.057501127785
  Dstop2 := 0.0001
  Fstop1_pos := by norm_num
  Fstop1_lt_Fpass1 := by norm_num
  Fpass1_lt_Fpass2 := by norm_num
  Fpass2_lt_Fstop2 := by norm_num
  Fstop2_lt_nyquist := by norm_num
  Dstop1_pos := by norm_num
  Dpass_pos := by norm_num
  Dpass_lt_one := by norm_num
  Dstop2_pos := by norm_num

/-- Benchmark equiripple band-pass filter specification for the `39` to `41` Hz passband at
`fs = 2000` Hz. -/
def firSpec39to41 : EquirippleBandpassSpec where
  fs := 2000
  Fstop1 := 38.5
  Fpass1 := 39
  Fpass2 := 41
  Fstop2 := 41.5
  Dstop1 := 0.001
  Dpass := 0.057501127785
  Dstop2 := 0.001
  Fstop1_pos := by norm_num
  Fstop1_lt_Fpass1 := by norm_num
  Fpass1_lt_Fpass2 := by norm_num
  Fpass2_lt_Fstop2 := by norm_num
  Fstop2_lt_nyquist := by norm_num
  Dstop1_pos := by norm_num
  Dpass_pos := by norm_num
  Dpass_lt_one := by norm_num
  Dstop2_pos := by norm_num

/-- Concrete 3-tap band-pass FIR filter with taps `![-1 / 2, 0, 1 / 2]` at sampling rate
`fs = 4` Hz, having zeros at DC (`0` Hz) and Nyquist (`2` Hz) and unit gain at `1` Hz. -/
noncomputable def bandpassNotchFIR : FIRFilter 2 where
  taps := ![-1 / 2, 0, 1 / 2]
  fs := 4
  fs_pos := by norm_num

/-- Closed-form frequency response of `bandpassNotchFIR` at frequency `f` (in Hz). -/
theorem firFreqResponse_bandpassNotchFIR (f : ℝ) :
    firFreqResponse bandpassNotchFIR f =
      -Complex.I * Real.sin (2 * Real.pi * (f / 4)) *
        Complex.exp (-2 * Real.pi * Complex.I * (f / 4)) := by
  rw [firFreqResponse_apply, Fin.sum_univ_three]
  simp only [bandpassNotchFIR, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.ofReal_zero, zero_mul, add_zero]
  let θ : ℂ := ((2 * Real.pi * (f / 4) : ℝ) : ℂ)
  have h0 : (-2 : ℂ) * ↑Real.pi * Complex.I * ↑(f / 4) * ↑((0 : Fin 3).val) = 0 := by simp
  have h2 : (-2 : ℂ) * ↑Real.pi * Complex.I * ↑(f / 4) * ↑((2 : Fin 3).val) =
      -2 * (θ * Complex.I) := by
    simp only [θ, Fin.val_two]
    push_cast
    ring
  have hθ : (-2 : ℂ) * ↑Real.pi * Complex.I * (↑f / 4) = -(θ * Complex.I) := by
    simp only [θ]
    push_cast
    ring
  have hsin : (Real.sin (2 * Real.pi * (f / 4)) : ℂ) =
      (Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) * Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    simp only [θ]
    push_cast
    ring_nf
  rw [h0, Complex.exp_zero, mul_one, h2, hθ, hsin]
  have hexp_mul :
      Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp_sq :
      Complex.exp (-(θ * Complex.I)) * Complex.exp (-(θ * Complex.I)) =
        Complex.exp (-2 * (θ * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    ((-1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.exp (-2 * (θ * Complex.I))
        = -(1 / 2 : ℂ) * (1 - Complex.exp (-2 * (θ * Complex.I))) := by push_cast; ring
    _ = -(1 / 2 : ℂ) *
          (Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) -
            Complex.exp (-(θ * Complex.I)) * Complex.exp (-(θ * Complex.I))) := by
        rw [hexp_mul, hexp_sq]
    _ = -Complex.I *
          ((Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) * Complex.I / 2) *
          Complex.exp (-(θ * Complex.I)) := by
        have hIsq : -Complex.I * Complex.I = (1 : ℂ) := by
          rw [neg_mul, Complex.I_mul_I, neg_neg]
        calc
          -(1 / 2 : ℂ) *
              (Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) -
                Complex.exp (-(θ * Complex.I)) * Complex.exp (-(θ * Complex.I)))
              = (1 : ℂ) *
                  ((Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) / 2) *
                  Complex.exp (-(θ * Complex.I)) := by ring
          _ = (-Complex.I * Complex.I) *
                  ((Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) / 2) *
                  Complex.exp (-(θ * Complex.I)) := by rw [hIsq]
          _ = -Complex.I *
                  ((Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) * Complex.I / 2) *
                  Complex.exp (-(θ * Complex.I)) := by ring

private lemma norm_firFreqResponse_bandpassNotchFIR (f : ℝ) :
    ‖firFreqResponse bandpassNotchFIR f‖ = |Real.sin (2 * Real.pi * (f / 4))| := by
  rw [firFreqResponse_bandpassNotchFIR]
  have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (f / 4))‖ = 1 := by
    have heq : -2 * Real.pi * Complex.I * (f / 4) =
        Complex.I * ((-2 * Real.pi * (f / 4) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, norm_exp_I_mul_ofReal]
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    hexp, mul_one]

/-- Non-vacuity witness for `IsEquirippleBandpass`: `bandpassNotchFIR` satisfies an explicit
`EquirippleBandpassSpec` on `[0.9, 1.1]` Hz with stopbands `[0, 0.1]` Hz and `[1.9, 2.0]` Hz. -/
theorem exists_isEquirippleBandpass :
    ∃ (spec : EquirippleBandpassSpec), IsEquirippleBandpass bandpassNotchFIR spec := by
  refine ⟨{
    fs := 4
    Fstop1 := 0.1
    Fpass1 := 0.9
    Fpass2 := 1.1
    Fstop2 := 1.9
    Dstop1 := 0.2
    Dpass := 0.05
    Dstop2 := 0.2
    Fstop1_pos := by norm_num
    Fstop1_lt_Fpass1 := by norm_num
    Fpass1_lt_Fpass2 := by norm_num
    Fpass2_lt_Fstop2 := by norm_num
    Fstop2_lt_nyquist := by norm_num
    Dstop1_pos := by norm_num
    Dpass_pos := by norm_num
    Dpass_lt_one := by norm_num
    Dstop2_pos := by norm_num }, ?_⟩
  rw [isEquirippleBandpass_iff]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro f ⟨hf1, hf2⟩
    dsimp only at hf1 hf2 ⊢
    rw [norm_firFreqResponse_bandpassNotchFIR]
    let u : ℝ := 2 * Real.pi * (f / 4) - Real.pi / 2
    have hsin_eq : Real.sin (2 * Real.pi * (f / 4)) = Real.cos u := by
      have harg : 2 * Real.pi * (f / 4) = u + Real.pi / 2 := by ring
      rw [harg, Real.sin_add_pi_div_two]
    have hu_abs : |u| < 0.2 := by
      rw [abs_lt]
      dsimp only [u]
      constructor <;> nlinarith
    have hu_sq : u ^ 2 < 0.04 := by
      have h1 : |u| ^ 2 < 0.2 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg u]) hu_abs
      rw [sq_abs] at h1
      linarith
    have hcos_lower : 0.95 ≤ Real.cos u := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
    have hcos_upper : Real.cos u ≤ 1 := Real.cos_le_one u
    have habs : |Real.cos u| = Real.cos u := abs_of_nonneg (by linarith)
    rw [hsin_eq, habs, abs_sub_le_iff]
    constructor <;> linarith
  · intro f ⟨hf0, hf1⟩
    dsimp only at hf0 hf1 ⊢
    rw [norm_firFreqResponse_bandpassNotchFIR]
    have hx_nonneg : 0 ≤ 2 * Real.pi * (f / 4) := by positivity
    have hx_le : 2 * Real.pi * (f / 4) ≤ Real.pi := by nlinarith
    have habs : |Real.sin (2 * Real.pi * (f / 4))| = Real.sin (2 * Real.pi * (f / 4)) :=
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx_nonneg hx_le)
    rw [habs]
    exact (Real.sin_le hx_nonneg).trans (by nlinarith)
  · intro f ⟨hf1, hf2⟩
    dsimp only at hf1 hf2 ⊢
    rw [norm_firFreqResponse_bandpassNotchFIR]
    let v : ℝ := Real.pi - 2 * Real.pi * (f / 4)
    have hsin_eq : Real.sin (2 * Real.pi * (f / 4)) = Real.sin v := by
      have harg : 2 * Real.pi * (f / 4) = Real.pi - v := by ring
      rw [harg, Real.sin_pi_sub]
    have hv_nonneg : 0 ≤ v := by dsimp [v]; nlinarith
    have hv_le : v ≤ Real.pi := by dsimp [v]; nlinarith
    have habs : |Real.sin v| = Real.sin v :=
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv_nonneg hv_le)
    rw [hsin_eq, habs]
    exact (Real.sin_le hv_nonneg).trans (by dsimp [v]; nlinarith)

/-- On any nonzero passband tone `y = sinusoid N k₀ A φ` (`1 ≤ k₀`, `2 * k₀ < N`, `k₂ ≤ k₀ ≤ k₁`,
`2 * k₁ ≤ N`, `A ≠ 0`), the shifted-symmetric FFT filter achieves zero RMSE, whereas any FIR
filter `h` whose frequency response at `freqGrid N h.fs k₀` differs from `1` incurs strictly
positive RMSE. -/
theorem fft_zero_rmse_vs_fir_pos_rmse {M N k₂ k₁ k₀ : ℕ} [NeZero N] (h : FIRFilter M)
    (hk₀ : 1 ≤ k₀) (hNyq₀ : 2 * k₀ < N) (hk₂ : k₂ ≤ k₀) (hk₁ : k₀ ≤ k₁) (hNyq₁ : 2 * k₁ ≤ N)
    {A : ℝ} (hA : A ≠ 0) (φ : ℝ)
    (hresp : firFreqResponse h (freqGrid N h.fs k₀) ≠ 1) :
    let y := sinusoid N k₀ A φ
    signalRMSE (filterIntervalShifted N k₂ k₁ y) y = 0 ∧
      0 < signalRMSE (firCyclicConvolve h y) y := by
  intro y
  refine ⟨?_, ?_⟩
  · rw [filterIntervalShifted_sinusoid_eq_self hk₂ hk₁ hNyq₁ A φ, signalRMSE_self]
  · have hsq : signalRMSE (firCyclicConvolve h y) y ^ 2 =
        (1 / 2 : ℝ) * A ^ 2 * ‖firFreqResponse h (freqGrid N h.fs k₀) - 1‖ ^ 2 :=
      signalRMSE_sq_firCyclicConvolve_sinusoid h hk₀ hNyq₀ A φ
    have hnorm_pos : 0 < ‖firFreqResponse h (freqGrid N h.fs k₀) - 1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hresp)
    have hsq_pos : 0 < signalRMSE (firCyclicConvolve h y) y ^ 2 := by
      rw [hsq]
      positivity
    exact lt_of_pow_lt_pow_left₀ 2 (signalRMSE_nonneg _ _) (by simpa using hsq_pos)

end EquirippleSpecifications

/-! ### Five-Tone Simulation Benchmark and Off-Grid Sample-Count Discrepancy -/

section FiveToneSimulation

/-- The five sinusoidal component frequencies `{3, 10, 20, 40, 80}` (in Hz / bin index at
`fs = 1770` Hz, `N = 1770` samples) of the simulation benchmark. -/
def fiveToneFreqs : Fin 5 → ℕ := ![3, 10, 20, 40, 80]

/-- Definitional unfolding for `fiveToneFreqs`. -/
theorem fiveToneFreqs_def : fiveToneFreqs = ![3, 10, 20, 40, 80] :=
  rfl

/-- Pointwise evaluation formula for `fiveToneFreqs`. -/
@[simp, grind =]
theorem fiveToneFreqs_apply (m : Fin 5) :
    fiveToneFreqs m = (![3, 10, 20, 40, 80] : Fin 5 → ℕ) m :=
  rfl

/-- Superposition of the five unit-amplitude sine modes `3, 10, 20, 40, 80` on `ZMod 1770`. -/
noncomputable def fiveToneSignal (n : ZMod 1770) : ℝ :=
  ∑ m : Fin 5, sinMode 1770 (fiveToneFreqs m) n

/-- Definitional unfolding for `fiveToneSignal`. -/
theorem fiveToneSignal_def :
    fiveToneSignal = fun n : ZMod 1770 ↦ ∑ m : Fin 5, sinMode 1770 (fiveToneFreqs m) n :=
  rfl

/-- Pointwise evaluation formula for `fiveToneSignal`. -/
@[simp, grind =]
theorem fiveToneSignal_apply (n : ZMod 1770) :
    fiveToneSignal n = ∑ m : Fin 5, sinMode 1770 (fiveToneFreqs m) n :=
  rfl

/-- Strict monotonicity of the five simulation frequencies `3 < 10 < 20 < 40 < 80`. -/
theorem fiveToneFreqs_strictMono : StrictMono fiveToneFreqs := by
  intro a b hab
  revert a b hab
  decide

/-- Every simulation frequency lies strictly below Nyquist (`2 * fiveToneFreqs m < 1770`). -/
theorem two_mul_fiveToneFreqs_lt : ∀ m : Fin 5, 2 * fiveToneFreqs m < 1770 := by
  decide

private lemma sinMode_eq_sinusoid (N k₀ : ℕ) :
    sinMode N k₀ = sinusoid N k₀ 1 (-Real.pi / 2) := by
  have h := sinusoid_neg_half_pi_phase N k₀ 1
  rw [one_smul] at h
  exact h.symm

/-- Energy of a unit-amplitude discrete sine mode `sinMode N k₀` below Nyquist (`1 ≤ k₀`,
`2 * k₀ < N`) equals `N / 2`. -/
theorem sum_sinMode_sq {N k₀ : ℕ} [NeZero N] (hk₀ : 1 ≤ k₀) (hNyq : 2 * k₀ < N) :
    ∑ n : ZMod N, sinMode N k₀ n ^ 2 = (N : ℝ) / 2 := by
  rw [sinMode_eq_sinusoid, sum_sinusoid_sq hk₀ hNyq 1 (-Real.pi / 2)]
  ring

private lemma natCast_ne_natCast_of_ne {N k₁ k₂ : ℕ} (hne : k₁ ≠ k₂)
    (hk₁ : k₁ < N) (hk₂ : k₂ < N) :
    (k₁ : ZMod N) ≠ (k₂ : ZMod N) := by
  intro heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at hval
  exact hne hval

private lemma natCast_ne_neg_natCast_of_lt {N k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hNyq₁ : 2 * k₁ < N) (hNyq₂ : 2 * k₂ < N) :
    (k₁ : ZMod N) ≠ -(k₂ : ZMod N) := by
  intro heq
  have hzero : ((k₁ + k₂ : ℕ) : ZMod N) = 0 := by
    push_cast
    rw [heq, neg_add_cancel]
  have hdvd : N ∣ k₁ + k₂ := (ZMod.natCast_eq_zero_iff (k₁ + k₂) N).mp hzero
  have hle : N ≤ k₁ + k₂ := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Discrete orthogonality of distinct sine modes `sinMode N k₁` and `sinMode N k₂` below
Nyquist (`1 ≤ k₁, k₂`, `k₁ ≠ k₂`, `2 * k₁ < N`, `2 * k₂ < N`). -/
theorem sum_sinMode_mul_eq_zero {N k₁ k₂ : ℕ} [NeZero N] (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hne : k₁ ≠ k₂) (hNyq₁ : 2 * k₁ < N) (hNyq₂ : 2 * k₂ < N) :
    ∑ n : ZMod N, sinMode N k₁ n * sinMode N k₂ n = 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hplanch :=
    ZMod.sum_inner_dft_eq (realToComplex (sinMode N k₁)) (realToComplex (sinMode N k₂))
  have htime :
      ∑ n : ZMod N, ⟪realToComplex (sinMode N k₁) n, realToComplex (sinMode N k₂) n⟫_ℂ =
        ((∑ n : ZMod N, sinMode N k₁ n * sinMode N k₂ n : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [realToComplex_apply, realToComplex_apply, RCLike.inner_apply, Complex.conj_ofReal,
      ← Complex.ofReal_mul, mul_comm, Complex.ofReal_mul]
  have h11 : (k₁ : ZMod N) ≠ (k₂ : ZMod N) :=
    natCast_ne_natCast_of_ne hne (by omega) (by omega)
  have h12 : (k₁ : ZMod N) ≠ -(k₂ : ZMod N) :=
    natCast_ne_neg_natCast_of_lt hk₁ hk₂ hNyq₁ hNyq₂
  have h21 : -(k₁ : ZMod N) ≠ (k₂ : ZMod N) := by
    intro h
    exact (natCast_ne_neg_natCast_of_lt hk₂ hk₁ hNyq₂ hNyq₁) h.symm
  have h22 : -(k₁ : ZMod N) ≠ -(k₂ : ZMod N) := by
    intro h
    exact h11 (neg_inj.mp h)
  have hfreq :
      ∑ k : ZMod N,
        ⟪𝓕 (realToComplex (sinMode N k₁)) k, 𝓕 (realToComplex (sinMode N k₂)) k⟫_ℂ = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [sinMode_eq_sinusoid N k₁, sinMode_eq_sinusoid N k₂, dft_sinusoid, dft_sinusoid]
    by_cases ha : k = (k₁ : ZMod N)
    · subst ha
      rw [ite_eq_right h11, ite_eq_right h12]
      simp
    · by_cases hb : k = -(k₁ : ZMod N)
      · subst hb
        rw [ite_eq_right h21, ite_eq_right h22]
        simp
      · rw [ite_eq_right ha, ite_eq_right hb]
        simp
  rw [htime, hfreq, ← mul_zero (N : ℂ)] at hplanch
  exact Complex.ofReal_injective (mul_left_cancel₀ hN0 hplanch.symm)

/-- Total discrete energy of `fiveToneSignal` over one 1770-sample period equals
`5 * (1770 / 2) = 4425`. -/
theorem sum_fiveToneSignal_sq :
    ∑ n : ZMod 1770, fiveToneSignal n ^ 2 = 4425 := by
  have hsq : ∀ n : ZMod 1770,
      fiveToneSignal n ^ 2 =
        ∑ m₁ : Fin 5, ∑ m₂ : Fin 5,
          sinMode 1770 (fiveToneFreqs m₁) n * sinMode 1770 (fiveToneFreqs m₂) n := by
    intro n
    rw [fiveToneSignal_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap : ∀ m₁ : Fin 5,
      (∑ n : ZMod 1770, ∑ m₂ : Fin 5,
        sinMode 1770 (fiveToneFreqs m₁) n * sinMode 1770 (fiveToneFreqs m₂) n) =
        ∑ m₂ : Fin 5, ∑ n : ZMod 1770,
          sinMode 1770 (fiveToneFreqs m₁) n * sinMode 1770 (fiveToneFreqs m₂) n :=
    fun m₁ ↦ Finset.sum_comm
  simp_rw [hswap]
  have hge1 : ∀ m : Fin 5, 1 ≤ fiveToneFreqs m := by decide
  have hltNyq : ∀ m : Fin 5, 2 * fiveToneFreqs m < 1770 := two_mul_fiveToneFreqs_lt
  have hinner : ∀ m₁ m₂ : Fin 5,
      (∑ n : ZMod 1770, sinMode 1770 (fiveToneFreqs m₁) n * sinMode 1770 (fiveToneFreqs m₂) n) =
        if m₁ = m₂ then 885 else 0 := by
    intro m₁ m₂
    rcases eq_or_ne m₁ m₂ with rfl | hm
    · rw [ite_eq_left rfl]
      simp_rw [← sq]
      rw [sum_sinMode_sq (hge1 m₁) (hltNyq m₁)]
      norm_num
    · rw [ite_eq_right hm]
      exact sum_sinMode_mul_eq_zero (hge1 m₁) (hge1 m₂)
        (fiveToneFreqs_strictMono.injective.ne hm) (hltNyq m₁) (hltNyq m₂)
  simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma filterIntervalShifted_sinMode_eq_self {N k₂ k₁ k₀ : ℕ} [NeZero N]
    (hk₂ : k₂ ≤ k₀) (hk₁ : k₀ ≤ k₁) (hNyq : 2 * k₁ ≤ N) :
    filterIntervalShifted N k₂ k₁ (sinMode N k₀) = sinMode N k₀ := by
  rw [sinMode_eq_sinusoid, filterIntervalShifted_sinusoid_eq_self hk₂ hk₁ hNyq 1 (-Real.pi / 2)]

private lemma filterIntervalShifted_sinMode_eq_zero_of_lt {N k₂ k₁ k₀ : ℕ} [NeZero N]
    (hk₂ : k₀ < k₂) (hkN : k₀ < N) :
    filterIntervalShifted N k₂ k₁ (sinMode N k₀) = 0 := by
  rw [sinMode_eq_sinusoid]
  exact filterIntervalShifted_sinusoid_eq_zero_of_out hkN
    (shiftedIntervalMask_eq_zero_of_lt hk₂ hkN) 1 (-Real.pi / 2)

private lemma filterIntervalShifted_sinMode_eq_zero_of_mid {N k₂ k₁ k₀ : ℕ} [NeZero N]
    (hk₁ : k₁ < k₀) (hkN : k₀ < N - k₁) :
    filterIntervalShifted N k₂ k₁ (sinMode N k₀) = 0 := by
  rw [sinMode_eq_sinusoid]
  exact filterIntervalShifted_sinusoid_eq_zero_of_out (by omega)
    (shiftedIntervalMask_eq_zero_of_mid hk₁ hkN) 1 (-Real.pi / 2)

private lemma filterIntervalShifted_fiveToneSignal_expand (k₂ k₁ : ℕ) :
    filterIntervalShifted 1770 k₂ k₁ fiveToneSignal =
      filterIntervalShifted 1770 k₂ k₁ (sinMode 1770 3) +
        filterIntervalShifted 1770 k₂ k₁ (sinMode 1770 10) +
        filterIntervalShifted 1770 k₂ k₁ (sinMode 1770 20) +
        filterIntervalShifted 1770 k₂ k₁ (sinMode 1770 40) +
        filterIntervalShifted 1770 k₂ k₁ (sinMode 1770 80) := by
  have hfun : fiveToneSignal =
      sinMode 1770 3 + sinMode 1770 10 + sinMode 1770 20 + sinMode 1770 40 + sinMode 1770 80 := by
    ext n
    rw [fiveToneSignal_apply, Fin.sum_univ_five]
    simp only [fiveToneFreqs_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.add_apply]
  rw [hfun, filterIntervalShifted_def, applySpectralMask_add, applySpectralMask_add,
    applySpectralMask_add, applySpectralMask_add]
  rfl

/-- Exact isolation of the 3 Hz component of `fiveToneSignal` by the shifted-symmetric band-pass
filter on `[2, 4]` Hz. -/
theorem filterIntervalShifted_fiveTone_3Hz :
    filterIntervalShifted 1770 2 4 fiveToneSignal = sinMode 1770 3 := by
  rw [filterIntervalShifted_fiveToneSignal_expand]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  simp

/-- Exact isolation of the 3 Hz component of `fiveToneSignal` by the single-frequency filter at
bin `3`. -/
theorem filterPoint_fiveTone_3Hz :
    filterPoint 1770 3 fiveToneSignal = sinMode 1770 3 := by
  rw [filterPoint_eq_filterIntervalShifted_of_le (by omega),
    filterIntervalShifted_fiveToneSignal_expand]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  simp

/-- Exact isolation of the 10 Hz component of `fiveToneSignal` by the shifted-symmetric band-pass
filter on `[9, 11]` Hz. -/
theorem filterIntervalShifted_fiveTone_10Hz :
    filterIntervalShifted 1770 9 11 fiveToneSignal = sinMode 1770 10 := by
  rw [filterIntervalShifted_fiveToneSignal_expand]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  simp

/-- Exact isolation of the 20 Hz component of `fiveToneSignal` by the shifted-symmetric band-pass
filter on `[19, 21]` Hz. -/
theorem filterIntervalShifted_fiveTone_20Hz :
    filterIntervalShifted 1770 19 21 fiveToneSignal = sinMode 1770 20 := by
  rw [filterIntervalShifted_fiveToneSignal_expand]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  simp

/-- Exact isolation of the 40 Hz component of `fiveToneSignal` by the shifted-symmetric band-pass
filter on `[39, 41]` Hz. -/
theorem filterIntervalShifted_fiveTone_40Hz :
    filterIntervalShifted 1770 39 41 fiveToneSignal = sinMode 1770 40 := by
  rw [filterIntervalShifted_fiveToneSignal_expand]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  simp

/-- Exact isolation of the 40 Hz component of `fiveToneSignal` by the single-frequency filter at
bin `40`. -/
theorem filterPoint_fiveTone_40Hz :
    filterPoint 1770 40 fiveToneSignal = sinMode 1770 40 := by
  rw [filterPoint_eq_filterIntervalShifted_of_le (by omega),
    filterIntervalShifted_fiveToneSignal_expand]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_mid (by omega) (by omega)]
  simp

/-- Exact isolation of the 80 Hz component of `fiveToneSignal` by the shifted-symmetric band-pass
filter on `[79, 81]` Hz. -/
theorem filterIntervalShifted_fiveTone_80Hz :
    filterIntervalShifted 1770 79 81 fiveToneSignal = sinMode 1770 80 := by
  rw [filterIntervalShifted_fiveToneSignal_expand]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_zero_of_lt (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  simp

/-- Exact broadband preservation of `fiveToneSignal` by the shifted-symmetric band-pass filter on
`[3, 80]` Hz. -/
theorem filterIntervalShifted_fiveTone_broad :
    filterIntervalShifted 1770 3 80 fiveToneSignal = fiveToneSignal := by
  rw [filterIntervalShifted_fiveToneSignal_expand]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  rw [filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)]
  ext n
  rw [fiveToneSignal_apply, Fin.sum_univ_five]
  simp only [fiveToneFreqs_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.add_apply]

/-- Broadband denoising RMSE bound: for any additive noise `w : ZMod 1770 → ℝ`, the `[3, 80]` Hz
shifted-symmetric FFT filter never increases RMSE relative to `fiveToneSignal`. -/
theorem signalRMSE_fiveTone_broad_noisy (w : ZMod 1770 → ℝ) :
    signalRMSE (filterIntervalShifted 1770 3 80 (fiveToneSignal + w)) fiveToneSignal ≤
      signalRMSE (fiveToneSignal + w) fiveToneSignal := by
  rw [filterIntervalShifted_def]
  exact (signalRMSE_filter_add_noise (isOrthogonalMask_shiftedIntervalMask 1770 3 80)
    filterIntervalShifted_fiveTone_broad w).2

/-- Narrowband 40 Hz extraction RMSE bound: for any additive noise `w : ZMod 1770 → ℝ`, the
`[39, 41]` Hz shifted-symmetric FFT filter applied to `fiveToneSignal + w` achieves RMSE at most
that of the unfiltered noisy signal relative to `sinMode 1770 40`. -/
theorem signalRMSE_fiveTone_40Hz_noisy (w : ZMod 1770 → ℝ) :
    signalRMSE (filterIntervalShifted 1770 39 41 (fiveToneSignal + w)) (sinMode 1770 40) ≤
      signalRMSE (fiveToneSignal + w) (sinMode 1770 40) := by
  have hs : applySpectralMask (shiftedIntervalMask 1770 39 41) (sinMode 1770 40) =
      sinMode 1770 40 :=
    filterIntervalShifted_sinMode_eq_self (by omega) (by omega) (by omega)
  have hdecomp : fiveToneSignal + w =
      sinMode 1770 40 + ((fiveToneSignal - sinMode 1770 40) + w) := by
    ring
  rw [filterIntervalShifted_def, hdecomp]
  exact (signalRMSE_filter_add_noise (isOrthogonalMask_shiftedIntervalMask 1770 39 41) hs
    ((fiveToneSignal - sinMode 1770 40) + w)).2

/-- Off-grid sample-count discrepancy for the five-tone simulation: at `N = 1777` samples and
`fs = 1770` Hz, none of the five simulation frequencies `{3, 10, 20, 40, 80}` Hz lies on the DFT
frequency grid `freqGrid 1777 1770` (`pointFreqIdx 1777 1770` returns `none` for every tone),
whereas at `N = 1770` samples and `fs = 1770` Hz each tone matches its exact integer bin. -/
theorem erratum_fiveTone_1777_off_grid :
    (∀ m : Fin 5, pointFreqIdx 1777 1770 (fiveToneFreqs m : ℝ) = none) ∧
      (∀ m : Fin 5, pointFreqIdx 1770 1770 (fiveToneFreqs m : ℝ) = some (fiveToneFreqs m)) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [pointFreqIdx_def]
    split_ifs with h
    · exfalso
      obtain ⟨k, _, hfk⟩ := h
      rw [freqGrid_apply] at hfk
      field_simp at hfk
      have hnat : 1770 * k = 1777 * fiveToneFreqs m := by exact_mod_cast hfk
      have hm_le : fiveToneFreqs m ≤ 80 := by
        fin_cases m <;> decide
      have hk_lt : k < 81 := by omega
      have hno : ¬ ∃ m : Fin 5, ∃ k < 81, 1770 * k = 1777 * fiveToneFreqs m := by decide
      exact hno ⟨m, k, hk_lt, hnat⟩
    · rfl
  · rw [pointFreqIdx_eq_some_iff (by omega) (by norm_num)]
    refine ⟨?_, ?_⟩
    · fin_cases m <;> decide
    · rw [freqGrid_apply]
      norm_num

/-- Any FIR filter satisfying `IsEquirippleBandpass h spec` has passband gain bounded between
`1 - spec.Dpass` and `1 + spec.Dpass` throughout `[spec.Fpass1, spec.Fpass2]`. -/
theorem isEquirippleBandpass_passband_bounds {M : ℕ} {h : FIRFilter M}
    {spec : EquirippleBandpassSpec} (hspec : IsEquirippleBandpass h spec)
    {f : ℝ} (hf : f ∈ Set.Icc spec.Fpass1 spec.Fpass2) :
    1 - spec.Dpass ≤ ‖firFreqResponse h f‖ ∧ ‖firFreqResponse h f‖ ≤ 1 + spec.Dpass := by
  have hrip := ((isEquirippleBandpass_iff h spec).mp hspec).2.1 f hf
  rw [abs_sub_le_iff] at hrip
  constructor <;> linarith

/-- Lower bound on cyclic FIR sinusoidal RMSE in terms of magnitude ripple: for `1 ≤ k₀` and
`2 * k₀ < N`, `signalRMSE (firCyclicConvolve h (sinusoid N k₀ A φ)) (sinusoid N k₀ A φ) ^ 2`
is at least `(1 / 2) * A ^ 2 * (‖firFreqResponse h (freqGrid N h.fs k₀)‖ - 1) ^ 2`. -/
theorem isEquirippleBandpass_rmse_ge {M N k₀ : ℕ} [NeZero N] (h : FIRFilter M)
    (hk₀ : 1 ≤ k₀) (hNyq : 2 * k₀ < N) (A φ : ℝ) :
    (1 / 2 : ℝ) * A ^ 2 * (‖firFreqResponse h (freqGrid N h.fs k₀)‖ - 1) ^ 2 ≤
      signalRMSE (firCyclicConvolve h (sinusoid N k₀ A φ)) (sinusoid N k₀ A φ) ^ 2 := by
  rw [signalRMSE_sq_firCyclicConvolve_sinusoid h hk₀ hNyq A φ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hrev : |‖firFreqResponse h (freqGrid N h.fs k₀)‖ - 1| ≤
      ‖firFreqResponse h (freqGrid N h.fs k₀) - 1‖ := by
    simpa [Real.norm_eq_abs] using
      abs_norm_sub_norm_le (firFreqResponse h (freqGrid N h.fs k₀)) (1 : ℂ)
  have hsq :=
    sq_le_sq' (by linarith [abs_nonneg (‖firFreqResponse h (freqGrid N h.fs k₀)‖ - 1)]) hrev
  simpa [sq_abs] using hsq

/-- On the `2000`-sample grid at `fs = 2000` Hz, all five simulation tones `{3, 10, 20, 40, 80}` Hz
lie in the passband `[3, 80]` of `firSpec3to80`: the shifted-symmetric FFT filter preserves
every tone with zero RMSE, while any FIR filter `h` meeting `firSpec3to80` exhibits passband
gain within `±0.057501127785` of `1`. -/
theorem firSpec3to80_fiveTone_passband {M : ℕ} {h : FIRFilter M}
    (hspec : IsEquirippleBandpass h firSpec3to80) (m : Fin 5) (A φ : ℝ) :
    let k₀ := fiveToneFreqs m
    freqGrid 2000 h.fs k₀ ∈ Set.Icc firSpec3to80.Fpass1 firSpec3to80.Fpass2 ∧
      signalRMSE (filterIntervalShifted 2000 3 80 (sinusoid 2000 k₀ A φ))
        (sinusoid 2000 k₀ A φ) = 0 ∧
      |‖firFreqResponse h (freqGrid 2000 h.fs k₀)‖ - 1| ≤ 0.057501127785 := by
  have hfs : h.fs = 2000 := hspec.1
  have hmem : freqGrid 2000 h.fs (fiveToneFreqs m) ∈
      Set.Icc firSpec3to80.Fpass1 firSpec3to80.Fpass2 := by
    rw [hfs, freqGrid_apply]
    fin_cases m <;> simp [firSpec3to80] <;> norm_num
  refine ⟨hmem, ?_, hspec.2.1 _ hmem⟩
  have hk₂ : 3 ≤ fiveToneFreqs m := by fin_cases m <;> decide
  have hk₁ : fiveToneFreqs m ≤ 80 := by fin_cases m <;> decide
  rw [filterIntervalShifted_sinusoid_eq_self hk₂ hk₁ (by omega) A φ, signalRMSE_self]

/-- On the `2000`-sample grid at `fs = 2000` Hz, `firSpec39to41` places `40` Hz (`m = 3`) in the
passband `[39, 41]`, `{3, 10, 20}` Hz (`m = 0, 1, 2`) in the lower stopband `[0, 38.5]`, and
`80` Hz (`m = 4`) in the upper stopband `[41.5, 1000]`; `filterIntervalShifted 2000 39 41`
reconstructs the `40` Hz mode with zero RMSE and annihilates the four out-of-band modes,
whereas any `h` with `IsEquirippleBandpass h firSpec39to41` has stopband gain at most `0.001`. -/
theorem firSpec39to41_fiveTone_split {M : ℕ} {h : FIRFilter M}
    (hspec : IsEquirippleBandpass h firSpec39to41) (A φ : ℝ) :
    signalRMSE (filterIntervalShifted 2000 39 41 (sinusoid 2000 40 A φ))
      (sinusoid 2000 40 A φ) = 0 ∧
      |‖firFreqResponse h (freqGrid 2000 h.fs 40)‖ - 1| ≤ 0.057501127785 ∧
      (∀ m : Fin 5, m ≠ 3 →
        filterIntervalShifted 2000 39 41 (sinusoid 2000 (fiveToneFreqs m) A φ) = 0 ∧
          ‖firFreqResponse h (freqGrid 2000 h.fs (fiveToneFreqs m))‖ ≤ 0.001) := by
  have hfs : h.fs = 2000 := hspec.1
  have hpass : freqGrid 2000 h.fs 40 ∈ Set.Icc firSpec39to41.Fpass1 firSpec39to41.Fpass2 := by
    rw [hfs, freqGrid_apply]
    simp [firSpec39to41]
    norm_num
  refine ⟨?_, hspec.2.1 _ hpass, fun m hm ↦ ⟨?_, ?_⟩⟩
  · rw [filterIntervalShifted_sinusoid_eq_self (by omega) (by omega) (by omega) A φ,
      signalRMSE_self]
  · refine filterIntervalShifted_sinusoid_eq_zero_of_out (by fin_cases m <;> decide) ?_ A φ
    fin_cases m
    · exact shiftedIntervalMask_eq_zero_of_lt (by decide) (by decide)
    · exact shiftedIntervalMask_eq_zero_of_lt (by decide) (by decide)
    · exact shiftedIntervalMask_eq_zero_of_lt (by decide) (by decide)
    · exact absurd rfl hm
    · exact shiftedIntervalMask_eq_zero_of_mid (by decide) (by decide)
  · rw [hfs, freqGrid_apply]
    fin_cases m
    · exact hspec.2.2.1 _ (by simp [firSpec39to41]; norm_num)
    · exact hspec.2.2.1 _ (by simp [firSpec39to41]; norm_num)
    · exact hspec.2.2.1 _ (by simp [firSpec39to41]; norm_num)
    · exact absurd rfl hm
    · exact hspec.2.2.2 _ (by simp [firSpec39to41]; norm_num)

end FiveToneSimulation

end Papers.arxiv_2407_13414

end
