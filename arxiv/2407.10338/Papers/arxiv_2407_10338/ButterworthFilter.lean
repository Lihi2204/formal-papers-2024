module

/- Source paper provenance (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiazhong Mei and J. Nathan Kutz,
   "Long Sequence Decoder Network for Mobile Sensing", arXiv:2407.10338 (v1),
   https://arxiv.org/abs/2407.10338v1. Dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   definitions, statements, and proofs formalized in Lean 4; no endorsement by the original
   authors is implied.
-/

public import PaperLib.Optimization.Control.TransferFunction

import Mathlib.LinearAlgebra.Lagrange

/-!
# Butterworth Low-Pass Filters and Diagonal S4D-BW Realization

Formalization of the $N$-th order Butterworth low-pass filter, its pole geometry and Hurwitz
stability, exact magnitude-squared frequency response, passband maximal flatness and roll-off
properties, and exact diagonal state-space (S4D-BW) partial-fraction realization via
`Matrix.sisoTransferFun`.

## Main declarations

- **S4D-BW and Butterworth poles**: `MobileSensing.s4dBWPoleAngle`, `MobileSensing.s4dBWPole`,
  `MobileSensing.butterworthPole`, circle radius (`MobileSensing.norm_s4dBWPole`,
  `MobileSensing.norm_butterworthPole_of_nonneg`), strict left-half-plane stability
  (`MobileSensing.s4dBWPole_re_neg`, `MobileSensing.butterworthPole_re_neg`), angular spacing
  (`MobileSensing.s4dBWPole_succ`), pairwise distinctness (`MobileSensing.s4dBWPole_injective`,
  `MobileSensing.butterworthPole_injective`), conjugate symmetry (`MobileSensing.star_s4dBWPole`,
  `MobileSensing.star_butterworthPole`), $2N$-th root property
  (`MobileSensing.s4dBWPole_pow_two_mul`, `MobileSensing.butterworthPole_pow_two_mul`), and pole
  product (`MobileSensing.prod_s4dBWPole`).
- **Butterworth polynomials and transfer functions**: `MobileSensing.butterworthPoly`,
  `MobileSensing.butterworthTransferFun`, cutoff scaling
  (`MobileSensing.butterworthTransferFun_scale`), and unit DC gain
  (`MobileSensing.butterworthTransferFun_zero`).
- **Frequency response, passband flatness, and stopband roll-off**: polynomial factorization
  (`MobileSensing.butterworthPoly_mul_antipodal`), exact magnitude-squared response
  (`MobileSensing.norm_sq_butterworthTransferFun_imagAxis`), $-3\text{ dB}$ cutoff gain
  (`MobileSensing.norm_sq_butterworthTransferFun_cutoff`), strict low-pass monotonicity
  (`MobileSensing.norm_butterworthTransferFun_imagAxis_lt`), maximal passband flatness
  (`MobileSensing.iteratedDeriv_norm_sq_butterworthTransferFun_zero`,
  `MobileSensing.one_sub_norm_sq_butterworthTransferFun_le`), and order-monotone passband
  flatness and stopband roll-off (`MobileSensing.norm_butterworthTransferFun_passband_lt`,
  `MobileSensing.norm_butterworthTransferFun_stopband_lt`).
- **Diagonal S4D transfer function and S4D-BW partial-fraction realization**:
  `MobileSensing.sisoDenomPoly_diagonal`, `MobileSensing.sisoTransferFun_diagonal`,
  `MobileSensing.butterworthResidue`, `MobileSensing.star_butterworthResidue`,
  `MobileSensing.sisoTransferFun_diagonal_butterworthPole`,
  `MobileSensing.sisoTransferFun_diagonal_s4dBWPole`, and
  `MobileSensing.sisoTransferFun_diagonal_butterworthPole_imagAxis`.
- **Concrete low-order checks and joint non-vacuity**: `MobileSensing.s4dBWPole_one_zero`,
  `MobileSensing.butterworthTransferFun_one`, `MobileSensing.butterworthPoly_two`,
  `MobileSensing.butterworthTransferFun_two`, and
  `MobileSensing.exists_butterworth_order_two_witness`.

## Source correspondence

From `arXiv:2407.10338v1`:
- `2-method.tex`, Section 2.3 (`Robust S4D and S4D-BW layer`, lines 118--150):
  - Eq. (6) (line 126) and pole description (line 129): `MobileSensing.s4dBWPole`,
    `MobileSensing.butterworthPole`, `MobileSensing.butterworthTransferFun`, pole geometry,
    stability, root characterization, and frequency-response theorems.
  - Eq. (7) (line 136): `MobileSensing.sisoTransferFun_diagonal` and the S4D-BW partial-fraction
    realization theorems `MobileSensing.sisoTransferFun_diagonal_butterworthPole` and
    `MobileSensing.sisoTransferFun_diagonal_s4dBWPole`.
  - Cutoff control via discrete step-size scaling (line 141):
    `MobileSensing.butterworthTransferFun_scale` and
    `MobileSensing.sisoTransferFun_diagonal_s4dBWPole`.
  - Eq. (8) (line 144): `MobileSensing.s4dBWPole` (unit-radius S4D-BW initialization).
- `3-results.tex`, Section 3.1 (`Double Gyre`, line 74): passband flatness and sharper stopband
  roll-off with increasing Butterworth order
  (`MobileSensing.norm_butterworthTransferFun_passband_lt`,
  `MobileSensing.norm_butterworthTransferFun_stopband_lt`).

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial

namespace MobileSensing

/-! ### 1. S4D-BW and Butterworth poles -/

section Poles

/-- The polar angle $\frac{(2k + N + 1)\pi}{2N}$ of the $k$-th (0-indexed) $N$-th order
Butterworth pole. -/
noncomputable def s4dBWPoleAngle (N : ℕ) (k : Fin N) : ℝ :=
  (2 * (k : ℕ) + N + 1 : ℝ) * Real.pi / (2 * N)

theorem s4dBWPoleAngle_def (N : ℕ) (k : Fin N) :
    s4dBWPoleAngle N k = (2 * (k : ℕ) + N + 1 : ℝ) * Real.pi / (2 * N) := rfl

/-- The $k$-th (0-indexed) unit-radius S4D-BW pole
$\exp\bigl(i \frac{(2k + N + 1)\pi}{2N}\bigr)$. -/
noncomputable def s4dBWPole (N : ℕ) (k : Fin N) : ℂ :=
  Complex.exp (Complex.I * ((2 * (k : ℕ) + N + 1 : ℂ) * Real.pi / (2 * (N : ℂ))))

theorem s4dBWPole_def (N : ℕ) (k : Fin N) :
    s4dBWPole N k =
      Complex.exp (Complex.I * ((2 * (k : ℕ) + N + 1 : ℂ) * Real.pi / (2 * (N : ℂ)))) := rfl

/-- Expression of `MobileSensing.s4dBWPole` in terms of `MobileSensing.s4dBWPoleAngle`. -/
theorem s4dBWPole_eq_exp_ofReal (N : ℕ) (k : Fin N) :
    s4dBWPole N k = Complex.exp (Complex.I * (s4dBWPoleAngle N k : ℂ)) := by
  simp only [s4dBWPole_def, s4dBWPoleAngle_def, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]

/-- The $k$-th (0-indexed) pole $\omega_c \exp\bigl(i \frac{(2k + N + 1)\pi}{2N}\bigr)$ of the
$N$-th order Butterworth low-pass filter with cutoff frequency $\omega_c$. -/
noncomputable def butterworthPole (N : ℕ) (ωc : ℝ) (k : Fin N) : ℂ :=
  (ωc : ℂ) * s4dBWPole N k

theorem butterworthPole_def (N : ℕ) (ωc : ℝ) (k : Fin N) :
    butterworthPole N ωc k = (ωc : ℂ) * s4dBWPole N k := rfl

@[simp, grind =]
lemma butterworthPole_one (N : ℕ) (k : Fin N) : butterworthPole N 1 k = s4dBWPole N k := by
  simp [butterworthPole]

@[simp, grind =]
lemma butterworthPole_zero (N : ℕ) (k : Fin N) : butterworthPole N 0 k = 0 := by
  simp [butterworthPole]

/-- Every unit-radius S4D-BW pole lies on the unit circle. -/
@[simp, grind =]
theorem norm_s4dBWPole (N : ℕ) (k : Fin N) : ‖s4dBWPole N k‖ = 1 := by
  rw [s4dBWPole_eq_exp_ofReal, Complex.norm_exp_I_mul_ofReal]

/-- Every Butterworth pole with cutoff $\omega_c$ has norm $|\omega_c|$. -/
@[simp, grind =]
theorem norm_butterworthPole (N : ℕ) (ωc : ℝ) (k : Fin N) : ‖butterworthPole N ωc k‖ = |ωc| := by
  rw [butterworthPole_def, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_s4dBWPole,
    mul_one]

/-- For $\omega_c \ge 0$, every Butterworth pole lies on the circle of radius $\omega_c$. -/
theorem norm_butterworthPole_of_nonneg (N : ℕ) {ωc : ℝ} (hωc : 0 ≤ ωc) (k : Fin N) :
    ‖butterworthPole N ωc k‖ = ωc := by
  rw [norm_butterworthPole, abs_of_nonneg hωc]

/-- Every S4D-BW pole angle strictly exceeds $\pi / 2$. -/
theorem pi_div_two_lt_s4dBWPoleAngle (N : ℕ) (k : Fin N) :
    Real.pi / 2 < s4dBWPoleAngle N k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  rw [s4dBWPoleAngle_def, div_lt_div_iff₀ two_pos (by positivity)]
  nlinarith [Real.pi_pos]

/-- Every S4D-BW pole angle is strictly less than $3\pi / 2$. -/
theorem s4dBWPoleAngle_lt_three_pi_div_two (N : ℕ) (k : Fin N) :
    s4dBWPoleAngle N k < 3 * Real.pi / 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  rw [s4dBWPoleAngle_def, div_lt_div_iff₀ (by positivity) two_pos]
  nlinarith [Real.pi_pos]

/-- Real part of `MobileSensing.s4dBWPole` in terms of `Real.cos`. -/
theorem s4dBWPole_re_eq_cos (N : ℕ) (k : Fin N) :
    (s4dBWPole N k).re = Real.cos (s4dBWPoleAngle N k) := by
  rw [s4dBWPole_eq_exp_ofReal, mul_comm, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of `MobileSensing.s4dBWPole` in terms of `Real.sin`. -/
theorem s4dBWPole_im_eq_sin (N : ℕ) (k : Fin N) :
    (s4dBWPole N k).im = Real.sin (s4dBWPoleAngle N k) := by
  rw [s4dBWPole_eq_exp_ofReal, mul_comm, Complex.exp_ofReal_mul_I_im]

/-- Every unit-radius S4D-BW pole lies strictly in the open left half-plane (Hurwitz stability). -/
theorem s4dBWPole_re_neg (N : ℕ) (k : Fin N) : (s4dBWPole N k).re < 0 := by
  rw [s4dBWPole_re_eq_cos]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (pi_div_two_lt_s4dBWPoleAngle N k)
    (by linarith [s4dBWPoleAngle_lt_three_pi_div_two N k])

/-- For $\omega_c > 0$, every Butterworth pole lies strictly in the open left half-plane. -/
theorem butterworthPole_re_neg (N : ℕ) {ωc : ℝ} (hωc : 0 < ωc) (k : Fin N) :
    (butterworthPole N ωc k).re < 0 := by
  rw [butterworthPole_def, Complex.re_ofReal_mul]
  exact mul_neg_of_pos_of_neg hωc (s4dBWPole_re_neg N k)

/-- No unit-radius S4D-BW pole equals the negative of another. -/
theorem s4dBWPole_ne_neg (N : ℕ) (j k : Fin N) : s4dBWPole N j ≠ -s4dBWPole N k := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.neg_re] at hre
  linarith [s4dBWPole_re_neg N j, s4dBWPole_re_neg N k]

/-- No Butterworth pole lies on the imaginary axis when $\omega_c \ne 0$. -/
theorem imagAxis_ne_butterworthPole (N : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0) (ω : ℝ) (k : Fin N) :
    Complex.I * (ω : ℂ) ≠ butterworthPole N ωc k := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, sub_zero, butterworthPole_def] at hre
  exact (mul_ne_zero hωc (s4dBWPole_re_neg N k).ne) hre.symm

/-- Adjacent S4D-BW pole angles differ by $\pi / N$. -/
theorem s4dBWPoleAngle_succ (N : ℕ) (k : ℕ) (hk : k + 1 < N) :
    s4dBWPoleAngle N ⟨k + 1, hk⟩ = Real.pi / N + s4dBWPoleAngle N ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hk).ne'
  simp only [s4dBWPoleAngle_def, Nat.cast_add, Nat.cast_one]
  field_simp [hN]
  ring

/-- Adjacent S4D-BW poles are separated by a constant rotation of $\pi / N$ radians. -/
theorem s4dBWPole_succ (N : ℕ) (k : ℕ) (hk : k + 1 < N) :
    s4dBWPole N ⟨k + 1, hk⟩ =
      Complex.exp (Complex.I * (Real.pi / N)) * s4dBWPole N ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  rw [s4dBWPole_eq_exp_ofReal, s4dBWPole_eq_exp_ofReal, s4dBWPoleAngle_succ N k hk,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast, mul_add, Complex.exp_add]

/-- Adjacent Butterworth poles are separated by a constant rotation of $\pi / N$ radians. -/
theorem butterworthPole_succ (N : ℕ) (ωc : ℝ) (k : ℕ) (hk : k + 1 < N) :
    butterworthPole N ωc ⟨k + 1, hk⟩ =
      Complex.exp (Complex.I * (Real.pi / N)) * butterworthPole N ωc ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  rw [butterworthPole_def, butterworthPole_def, s4dBWPole_succ N k hk]
  ring

/-- The unit-radius S4D-BW poles are pairwise distinct. -/
theorem s4dBWPole_injective (N : ℕ) : Function.Injective (s4dBWPole N) := by
  intro j k hjk
  rw [s4dBWPole_eq_exp_ofReal, s4dBWPole_eq_exp_ofReal, Complex.exp_eq_exp_iff_exists_int] at hjk
  rcases hjk with ⟨m, hm⟩
  have him : s4dBWPoleAngle N j = s4dBWPoleAngle N k + m * (2 * Real.pi) := by
    have h := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at h
    linarith
  have hj1 := pi_div_two_lt_s4dBWPoleAngle N j
  have hj2 := s4dBWPoleAngle_lt_three_pi_div_two N j
  have hk1 := pi_div_two_lt_s4dBWPoleAngle N k
  have hk2 := s4dBWPoleAngle_lt_three_pi_div_two N k
  have hm0 : m = 0 := by
    have h1 : m < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) < 1)
    have h2 : (-1 : ℤ) < m := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < m)
    omega
  subst hm0
  have hang : s4dBWPoleAngle N j = s4dBWPoleAngle N k := by
    simpa only [Int.cast_zero, zero_mul, add_zero] using him
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  simp only [s4dBWPoleAngle_def] at hang
  have hmul := congrArg (fun x ↦ x * (2 * (N : ℝ)) / Real.pi) hang
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hN, hpi] at hmul
  exact Fin.ext (by exact_mod_cast (by linarith : ((j : ℕ) : ℝ) = ((k : ℕ) : ℝ)))

/-- For $\omega_c \ne 0$, the Butterworth poles are pairwise distinct. -/
theorem butterworthPole_injective (N : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0) :
    Function.Injective (butterworthPole N ωc) := by
  intro j k hjk
  apply s4dBWPole_injective N
  rw [butterworthPole_def, butterworthPole_def] at hjk
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hωc) hjk

/-- Reversing the pole index complements the polar angle relative to $2\pi$. -/
theorem s4dBWPoleAngle_rev (N : ℕ) (k : Fin N) :
    s4dBWPoleAngle N k.rev = 2 * Real.pi - s4dBWPoleAngle N k := by
  have hk : (k : ℕ) + 1 ≤ N := k.isLt
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  simp only [s4dBWPoleAngle_def, Fin.val_rev]
  have hcast : ((N - ((k : ℕ) + 1) : ℕ) : ℝ) = (N : ℝ) - ((k : ℕ) + 1) := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  rw [hcast]
  field_simp [hN]
  ring

/-- Conjugate symmetry of S4D-BW poles: $\overline{s_k} = s_{N - 1 - k}$. -/
theorem star_s4dBWPole (N : ℕ) (k : Fin N) : star (s4dBWPole N k) = s4dBWPole N k.rev := by
  rw [s4dBWPole_eq_exp_ofReal, s4dBWPole_eq_exp_ofReal, s4dBWPoleAngle_rev,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_sub,
    Complex.exp_sub, show Complex.I * (2 * ↑Real.pi) = 2 * ↑Real.pi * Complex.I by ring,
    Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj]
  simp

/-- Conjugate symmetry of Butterworth poles: $\overline{s_k} = s_{N - 1 - k}$. -/
theorem star_butterworthPole (N : ℕ) (ωc : ℝ) (k : Fin N) :
    star (butterworthPole N ωc k) = butterworthPole N ωc k.rev := by
  rw [butterworthPole_def, butterworthPole_def, star_mul', star_s4dBWPole,
    Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- Every unit-radius S4D-BW pole is a $2N$-th root of $(-1)^{N+1}$. -/
theorem s4dBWPole_pow_two_mul (N : ℕ) (k : Fin N) :
    s4dBWPole N k ^ (2 * N) = (-1 : ℂ) ^ (N + 1) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  rw [s4dBWPole_def, ← Complex.exp_nat_mul]
  have hexp :
      ((2 * N : ℕ) : ℂ) * (Complex.I * ((2 * (k : ℕ) + N + 1 : ℂ) * Real.pi / (2 * (N : ℂ)))) =
        ((2 * (k : ℕ) + N + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    field_simp [hN]
  rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [show 2 * (k : ℕ) + N + 1 = 2 * (k : ℕ) + (N + 1) by omega, pow_add, pow_mul]
  norm_num

/-- Every Butterworth pole satisfies $s_k^{2N} = (-1)^{N+1} \omega_c^{2N}$. -/
theorem butterworthPole_pow_two_mul (N : ℕ) (ωc : ℝ) (k : Fin N) :
    butterworthPole N ωc k ^ (2 * N) = (-1 : ℂ) ^ (N + 1) * (ωc : ℂ) ^ (2 * N) := by
  rw [butterworthPole_def, mul_pow, s4dBWPole_pow_two_mul, mul_comm]

/-- Sum of the $N$ unit-radius S4D-BW pole angles equals $N \pi$. -/
private theorem sum_s4dBWPoleAngle (N : ℕ) (hN : 1 ≤ N) :
    ∑ k : Fin N, s4dBWPoleAngle N k = N * Real.pi := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp only [s4dBWPoleAngle_def, ← Finset.sum_div, ← Finset.sum_mul]
  have hnat (m : ℕ) : ∑ k ∈ Finset.range m, (2 * k + m + 1) = 2 * m ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,
        show ∑ k ∈ Finset.range m, (2 * k + (m + 1) + 1) =
            (∑ k ∈ Finset.range m, (2 * k + m + 1)) + ∑ _ ∈ Finset.range m, 1 by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring,
        Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, ih]
      ring
  have hsum : ∑ k : Fin N, (2 * ((k : ℕ) : ℝ) + N + 1) = 2 * (N : ℝ) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ 2 * (k : ℝ) + (N : ℝ) + 1)]
    exact_mod_cast hnat N
  rw [hsum]
  field_simp [hN0]

/-- Product of all unit-radius S4D-BW poles equals $(-1)^N$. -/
theorem prod_s4dBWPole (N : ℕ) : ∏ k : Fin N, s4dBWPole N k = (-1 : ℂ) ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp_rw [s4dBWPole_eq_exp_ofReal]
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    have hsum : ∑ k : Fin N, (s4dBWPoleAngle N k : ℂ) = (N : ℂ) * Real.pi := by
      have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (sum_s4dBWPoleAngle N hN)
      simpa using h
    rw [hsum, show Complex.I * ((N : ℂ) * Real.pi) = (N : ℂ) * (Real.pi * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- Product of all Butterworth poles with cutoff $\omega_c$ equals $(-1)^N \omega_c^N$. -/
theorem prod_butterworthPole (N : ℕ) (ωc : ℝ) :
    ∏ k : Fin N, butterworthPole N ωc k = (-1 : ℂ) ^ N * (ωc : ℂ) ^ N := by
  simp_rw [butterworthPole_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, prod_s4dBWPole, mul_comm]

end Poles

/-! ### 2. Butterworth polynomials and transfer functions -/

section TransferFunction

/-- The normalized monic $N$-th order Butterworth polynomial $\prod_{k=0}^{N-1} (X - s_k)$. -/
noncomputable def butterworthPoly (N : ℕ) : ℂ[X] :=
  ∏ k : Fin N, (X - C (s4dBWPole N k))

theorem butterworthPoly_def (N : ℕ) :
    butterworthPoly N = ∏ k : Fin N, (X - C (s4dBWPole N k)) := rfl

@[simp, grind =]
lemma butterworthPoly_eval (N : ℕ) (s : ℂ) :
    (butterworthPoly N).eval s = ∏ k : Fin N, (s - s4dBWPole N k) := by
  simp [butterworthPoly_def, eval_prod]

@[simp, grind =]
lemma butterworthPoly_zero : butterworthPoly 0 = 1 := by
  simp [butterworthPoly_def]

/-- `MobileSensing.butterworthPoly N` is monic. -/
theorem butterworthPoly_monic (N : ℕ) : (butterworthPoly N).Monic :=
  monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (s4dBWPole N k)

/-- `MobileSensing.butterworthPoly N` has natural degree $N$. -/
@[simp, grind =]
theorem butterworthPoly_natDegree (N : ℕ) : (butterworthPoly N).natDegree = N := by
  rw [butterworthPoly_def,
    natDegree_prod_of_monic (s := Finset.univ) (f := fun k : Fin N ↦ X - C (s4dBWPole N k))
      fun k _ ↦ monic_X_sub_C _]
  simp

/-- The constant term $(B_N)(0)$ of the normalized Butterworth polynomial equals $1$. -/
@[grind =]
theorem butterworthPoly_eval_zero (N : ℕ) : (butterworthPoly N).eval 0 = 1 := by
  rw [butterworthPoly_eval]
  have hfac : ∀ k : Fin N, (0 - s4dBWPole N k) = (-1 : ℂ) * s4dBWPole N k := fun k ↦ by ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_s4dBWPole, ← mul_pow]
  norm_num

/-- `MobileSensing.butterworthPoly N` has no zeros in the closed right half-plane $\Re s \ge 0$. -/
theorem butterworthPoly_eval_ne_zero_of_nonneg_re (N : ℕ) {s : ℂ} (hs : 0 ≤ s.re) :
    (butterworthPoly N).eval s ≠ 0 := by
  rw [butterworthPoly_eval, Finset.prod_ne_zero_iff]
  intro k _ hzero
  have hre := congrArg Complex.re hzero
  rw [Complex.sub_re, Complex.zero_re] at hre
  linarith [s4dBWPole_re_neg N k]

/-- The transfer function $G_{BW_N}(s) = \prod_{k=0}^{N-1} \frac{\omega_c}{s - s_k}$ of the
$N$-th order Butterworth low-pass filter with cutoff frequency $\omega_c$. -/
noncomputable def butterworthTransferFun (N : ℕ) (ωc : ℝ) (s : ℂ) : ℂ :=
  ∏ k : Fin N, ((ωc : ℂ) / (s - butterworthPole N ωc k))

theorem butterworthTransferFun_def (N : ℕ) (ωc : ℝ) (s : ℂ) :
    butterworthTransferFun N ωc s = ∏ k : Fin N, ((ωc : ℂ) / (s - butterworthPole N ωc k)) := rfl

@[simp, grind =]
lemma butterworthTransferFun_zero_order (ωc : ℝ) (s : ℂ) :
    butterworthTransferFun 0 ωc s = 1 := by
  simp [butterworthTransferFun_def]

/-- Rational form $G_{BW_N}(s) = \omega_c^N / \prod_{k=0}^{N-1} (s - s_k)$. -/
theorem butterworthTransferFun_eq_div_prod (N : ℕ) (ωc : ℝ) (s : ℂ) :
    butterworthTransferFun N ωc s = (ωc : ℂ) ^ N / ∏ k : Fin N, (s - butterworthPole N ωc k) := by
  rw [butterworthTransferFun_def, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Cutoff frequency scaling equivalence: $G_{BW_N}(s; \omega_c) = G_{BW_N}(s / \omega_c; 1)$
whenever $\omega_c \ne 0$. -/
theorem butterworthTransferFun_scale (N : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0) (s : ℂ) :
    butterworthTransferFun N ωc s = butterworthTransferFun N 1 (s / ωc) := by
  have hωc' : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc
  simp only [butterworthTransferFun_def, Complex.ofReal_one]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [butterworthPole_one, butterworthPole_def,
    show s / (ωc : ℂ) - s4dBWPole N k = (s - (ωc : ℂ) * s4dBWPole N k) / (ωc : ℂ) by
      field_simp [hωc'],
    div_div_eq_mul_div, one_mul]

/-- Unit-cutoff Butterworth transfer function as the inverse of `MobileSensing.butterworthPoly`. -/
theorem butterworthTransferFun_one_eq_inv_butterworthPoly (N : ℕ) (s : ℂ) :
    butterworthTransferFun N 1 s = ((butterworthPoly N).eval s)⁻¹ := by
  rw [butterworthTransferFun_eq_div_prod, Complex.ofReal_one, one_pow, one_div,
    butterworthPoly_eval]
  simp

/-- Butterworth transfer function via `MobileSensing.butterworthPoly` for $\omega_c \ne 0$. -/
theorem butterworthTransferFun_eq_div_butterworthPoly (N : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0) (s : ℂ) :
    butterworthTransferFun N ωc s = 1 / (butterworthPoly N).eval (s / ωc) := by
  rw [butterworthTransferFun_scale N hωc, butterworthTransferFun_one_eq_inv_butterworthPoly,
    one_div]

/-- Exact unit DC gain: $G_{BW_N}(0) = 1$ whenever $\omega_c \ne 0$. -/
theorem butterworthTransferFun_zero (N : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0) :
    butterworthTransferFun N ωc 0 = 1 := by
  rw [butterworthTransferFun_eq_div_butterworthPoly N hωc, zero_div, butterworthPoly_eval_zero,
    div_one]

end TransferFunction

/-! ### 3. Exact frequency response, passband flatness, and roll-off -/

section FrequencyResponse

private lemma even_pow_nonneg (x : ℝ) (N : ℕ) : 0 ≤ x ^ (2 * N) := by
  rw [mul_comm, pow_mul]
  exact sq_nonneg (x ^ N)

private lemma abs_pow_two_mul (x : ℝ) (N : ℕ) : |x| ^ (2 * N) = x ^ (2 * N) := by
  rw [pow_mul, pow_mul, sq_abs]

/-- Polynomial factorization $B_N(X) B_N(-X) (-1)^N = X^{2N} + (-1)^N$ in the form
$\prod_k (X - s_k)(X + s_k) = X^{2N} + (-1)^N$ for $N \ge 1$. -/
theorem butterworthPoly_mul_antipodal (N : ℕ) (hN : 1 ≤ N) :
    butterworthPoly N * (∏ k : Fin N, (X + C (s4dBWPole N k))) =
      X ^ (2 * N) + C ((-1 : ℂ) ^ N) := by
  let P : ℂ[X] := butterworthPoly N * ∏ k : Fin N, (X + C (s4dBWPole N k))
  let Q : ℂ[X] := X ^ (2 * N) + C ((-1 : ℂ) ^ N)
  let v : Fin N ⊕ Fin N → ℂ := Sum.elim (s4dBWPole N) (fun k ↦ -s4dBWPole N k)
  have hv : Function.Injective v := by
    rintro (j | j) (k | k) h
    · exact congrArg Sum.inl (s4dBWPole_injective N h)
    · exact absurd h (s4dBWPole_ne_neg N j k)
    · exact absurd h.symm (s4dBWPole_ne_neg N k j)
    · exact congrArg Sum.inr (s4dBWPole_injective N (neg_inj.mp h))
  have h_eq : (∏ k : Fin N, (X + C (s4dBWPole N k))) =
      ∏ k : Fin N, (X - C (-s4dBWPole N k)) :=
    Finset.prod_congr rfl fun k _ ↦ by simp [sub_eq_add_neg]
  have h2_monic : (∏ k : Fin N, (X + C (s4dBWPole N k))).Monic := by
    rw [h_eq]
    exact monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _
  have hP_monic : P.Monic := (butterworthPoly_monic N).mul h2_monic
  have hQ_monic : Q.Monic := monic_X_pow_add_C ((-1 : ℂ) ^ N) (by omega : 2 * N ≠ 0)
  have hP_deg : P.natDegree = 2 * N := by
    have h1 : (∏ k : Fin N, (X + C (s4dBWPole N k))).natDegree = N := by
      rw [h_eq, natDegree_prod_of_monic (s := Finset.univ)
        (f := fun k : Fin N ↦ X - C (-s4dBWPole N k)) fun k _ ↦ monic_X_sub_C _]
      simp
    rw [natDegree_mul (butterworthPoly_monic N).ne_zero h2_monic.ne_zero,
      butterworthPoly_natDegree, h1]
    omega
  have hQ_deg : Q.natDegree = 2 * N := by
    rw [natDegree_add_eq_left_of_degree_lt]
    · simp
    · rw [degree_X_pow]
      exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < 2 * N))
  refine eq_of_degree_le_of_eval_index_eq Finset.univ hv.injOn ?_ ?_ ?_ ?_
  · rw [degree_eq_natDegree hP_monic.ne_zero, hP_deg, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin]
    exact_mod_cast (by omega : 2 * N ≤ N + N)
  · rw [degree_eq_natDegree hP_monic.ne_zero, degree_eq_natDegree hQ_monic.ne_zero, hP_deg, hQ_deg]
  · rw [hP_monic.leadingCoeff, hQ_monic.leadingCoeff]
  · intro i _
    rcases i with k | k
    · dsimp only [v, Sum.elim_inl]
      have hPk : P.eval (s4dBWPole N k) = 0 := by
        rw [eval_mul, butterworthPoly_eval,
          Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _), zero_mul]
      have hQk : Q.eval (s4dBWPole N k) = 0 := by
        simp only [Q, eval_add, eval_pow, eval_X, eval_C, s4dBWPole_pow_two_mul]
        rw [pow_succ, mul_neg_one, neg_add_cancel]
      exact hPk.trans hQk.symm
    · dsimp only [v, Sum.elim_inr]
      have hPk : P.eval (-s4dBWPole N k) = 0 := by
        rw [eval_mul, eval_prod,
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [neg_add_cancel]), mul_zero]
      have hQk : Q.eval (-s4dBWPole N k) = 0 := by
        simp only [Q, eval_add, eval_pow, eval_X, eval_C]
        rw [show (-s4dBWPole N k) ^ (2 * N) = (s4dBWPole N k) ^ (2 * N) by
          rw [pow_mul, neg_sq, ← pow_mul], s4dBWPole_pow_two_mul, pow_succ, mul_neg_one,
          neg_add_cancel]
      exact hPk.trans hQk.symm

/-- Exact squared magnitude of the unit-cutoff Butterworth polynomial along the imaginary axis:
$\|B_N(i x)\|^2 = 1 + x^{2N}$ for $N \ge 1$ and $x \in \mathbb{R}$. -/
theorem norm_sq_butterworthPoly_imagAxis (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    ‖(butterworthPoly N).eval (Complex.I * x)‖ ^ 2 = 1 + x ^ (2 * N) := by
  have hfac := congrArg (eval (Complex.I * (x : ℂ))) (butterworthPoly_mul_antipodal N hN)
  simp only [eval_mul, eval_prod, eval_add, eval_pow, eval_X, eval_C] at hfac
  have hconj : ‖∏ k : Fin N, (Complex.I * (x : ℂ) + s4dBWPole N k)‖ =
      ‖(butterworthPoly N).eval (Complex.I * (x : ℂ))‖ := by
    rw [butterworthPoly_eval, norm_prod, norm_prod]
    refine Finset.prod_bijective Fin.rev Fin.rev_involutive.bijective (by simp) fun k _ ↦ ?_
    have hstar : star (Complex.I * (x : ℂ) + s4dBWPole N k) =
        -(Complex.I * (x : ℂ) - s4dBWPole N k.rev) := by
      rw [star_add, star_mul', star_s4dBWPole, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    rw [← norm_star, hstar, norm_neg]
  have hnorm := congrArg norm hfac
  rw [norm_mul, hconj, ← sq] at hnorm
  have hrhs : (Complex.I * (x : ℂ)) ^ (2 * N) + (-1 : ℂ) ^ N =
      (-1 : ℂ) ^ N * ((1 + x ^ (2 * N) : ℝ) : ℂ) := by
    rw [pow_mul, mul_pow, Complex.I_sq, neg_one_mul, ← neg_one_mul ((x : ℂ) ^ 2), mul_pow,
      ← pow_mul]
    push_cast
    ring
  have hpos : 0 < 1 + x ^ (2 * N) := by linarith [even_pow_nonneg x N]
  rw [hrhs, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpos] at hnorm
  exact hnorm

/-- Exact Butterworth magnitude-squared frequency response:
$\|G_{BW_N}(i \omega)\|^2 = \frac{1}{1 + (\omega / \omega_c)^{2N}}$ for $N \ge 1$ and
$\omega_c \ne 0$. -/
theorem norm_sq_butterworthTransferFun_imagAxis (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ} (hωc : ωc ≠ 0)
    (ω : ℝ) :
    ‖butterworthTransferFun N ωc (Complex.I * ω)‖ ^ 2 = 1 / (1 + (ω / ωc) ^ (2 * N)) := by
  rw [butterworthTransferFun_eq_div_butterworthPoly N hωc,
    show Complex.I * (ω : ℂ) / (ωc : ℂ) = Complex.I * ((ω / ωc : ℝ) : ℂ) by push_cast; ring,
    norm_div, norm_one, div_pow, one_pow, norm_sq_butterworthPoly_imagAxis N hN (ω / ωc)]

/-- Exact Butterworth amplitude frequency response:
$\|G_{BW_N}(i \omega)\| = \bigl(\sqrt{1 + (\omega / \omega_c)^{2N}}\bigr)^{-1}$ for $N \ge 1$ and
$\omega_c \ne 0$. -/
theorem norm_butterworthTransferFun_imagAxis (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ} (hωc : ωc ≠ 0)
    (ω : ℝ) :
    ‖butterworthTransferFun N ωc (Complex.I * ω)‖ =
      (Real.sqrt (1 + (ω / ωc) ^ (2 * N)))⁻¹ := by
  have hnonneg : 0 ≤ 1 + (ω / ωc) ^ (2 * N) := by linarith [even_pow_nonneg (ω / ωc) N]
  have hsq : ‖butterworthTransferFun N ωc (Complex.I * ω)‖ ^ 2 =
      ((Real.sqrt (1 + (ω / ωc) ^ (2 * N)))⁻¹) ^ 2 := by
    rw [norm_sq_butterworthTransferFun_imagAxis N hN hωc ω, inv_pow,
      Real.sq_sqrt hnonneg, one_div]
  exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp hsq

/-- Half-power ($-3\text{ dB}$) point at the cutoff frequency:
$\|G_{BW_N}(i \omega_c)\|^2 = 1 / 2$ for $N \ge 1$ and $\omega_c \ne 0$. -/
theorem norm_sq_butterworthTransferFun_cutoff (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ} (hωc : ωc ≠ 0) :
    ‖butterworthTransferFun N ωc (Complex.I * ωc)‖ ^ 2 = 1 / 2 := by
  rw [norm_sq_butterworthTransferFun_imagAxis N hN hωc ωc, div_self hωc, one_pow]
  norm_num

/-- Every Butterworth filter has gain at most $1$ along the imaginary axis. -/
theorem norm_butterworthTransferFun_imagAxis_le_one (N : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0) (ω : ℝ) :
    ‖butterworthTransferFun N ωc (Complex.I * ω)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hpow := even_pow_nonneg (ω / ωc) N
    have hle1 : ‖butterworthTransferFun N ωc (Complex.I * ω)‖ ^ 2 ≤ 1 := by
      rw [norm_sq_butterworthTransferFun_imagAxis N hN hωc ω]
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    have hsq : ‖butterworthTransferFun N ωc (Complex.I * ω)‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      simpa only [one_pow] using hle1
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq

/-- Strict low-pass monotonicity of squared magnitude in $|\omega|$ for $N \ge 1$ and
$\omega_c \ne 0$. -/
theorem norm_sq_butterworthTransferFun_imagAxis_lt (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ} (hωc : ωc ≠ 0)
    {ω₁ ω₂ : ℝ} (hω : |ω₁| < |ω₂|) :
    ‖butterworthTransferFun N ωc (Complex.I * ω₂)‖ ^ 2 <
      ‖butterworthTransferFun N ωc (Complex.I * ω₁)‖ ^ 2 := by
  rw [norm_sq_butterworthTransferFun_imagAxis N hN hωc ω₂,
    norm_sq_butterworthTransferFun_imagAxis N hN hωc ω₁]
  have h1 := even_pow_nonneg (ω₁ / ωc) N
  have hlt : (ω₁ / ωc) ^ (2 * N) < (ω₂ / ωc) ^ (2 * N) := by
    have hratio : |ω₁ / ωc| < |ω₂ / ωc| := by
      rw [abs_div, abs_div]
      exact div_lt_div_of_pos_right hω (abs_pos.mpr hωc)
    have hpow := pow_lt_pow_left₀ hratio (abs_nonneg _) (by omega : 2 * N ≠ 0)
    rwa [abs_pow_two_mul, abs_pow_two_mul] at hpow
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Strict low-pass monotonicity of amplitude in $|\omega|$ for $N \ge 1$ and $\omega_c \ne 0$. -/
theorem norm_butterworthTransferFun_imagAxis_lt (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ} (hωc : ωc ≠ 0)
    {ω₁ ω₂ : ℝ} (hω : |ω₁| < |ω₂|) :
    ‖butterworthTransferFun N ωc (Complex.I * ω₂)‖ <
      ‖butterworthTransferFun N ωc (Complex.I * ω₁)‖ :=
  lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (norm_sq_butterworthTransferFun_imagAxis_lt N hN hωc hω)

/-- On $[0, \infty)$, the Butterworth amplitude response $\omega \mapsto \|G_{BW_N}(i\omega)\|$ is
strictly decreasing for $N \ge 1$ and $\omega_c \ne 0$. -/
theorem norm_butterworthTransferFun_imagAxis_strictAntiOn (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ}
    (hωc : ωc ≠ 0) :
    StrictAntiOn (fun ω : ℝ ↦ ‖butterworthTransferFun N ωc (Complex.I * ω)‖) (Set.Ici 0) :=
  fun _ h₁ _ h₂ hlt ↦ norm_butterworthTransferFun_imagAxis_lt N hN hωc
    (by rwa [abs_of_nonneg h₁, abs_of_nonneg h₂])

/-- Quantitative passband flatness bound: $1 - \|G_{BW_N}(i\omega)\|^2 \le (\omega / \omega_c)^{2N}$
for $N \ge 1$ and $\omega_c \ne 0$. -/
theorem one_sub_norm_sq_butterworthTransferFun_le (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ} (hωc : ωc ≠ 0)
    (ω : ℝ) :
    1 - ‖butterworthTransferFun N ωc (Complex.I * ω)‖ ^ 2 ≤ (ω / ωc) ^ (2 * N) := by
  rw [norm_sq_butterworthTransferFun_imagAxis N hN hωc ω]
  have hpow := even_pow_nonneg (ω / ωc) N
  rw [one_sub_div (by linarith), add_sub_cancel_left]
  exact div_le_self hpow (by linarith)

/-- Maximal passband flatness at $\omega = 0$: for $N \ge 1$ and $\omega_c \ne 0$, every
derivative of $\omega \mapsto \|G_{BW_N}(i\omega)\|^2$ of order $1 \le m < 2N$ vanishes at
$\omega = 0$. -/
theorem iteratedDeriv_norm_sq_butterworthTransferFun_zero (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ}
    (hωc : ωc ≠ 0) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 * N) :
    iteratedDeriv m (fun ω : ℝ ↦ ‖butterworthTransferFun N ωc (Complex.I * ω)‖ ^ 2) 0 = 0 := by
  let h : ℝ → ℝ := fun ω ↦ 1 / ((ωc ^ (2 * N)) * (1 + (ω / ωc) ^ (2 * N)))
  have hden : ∀ ω : ℝ, (ωc ^ (2 * N)) * (1 + (ω / ωc) ^ (2 * N)) ≠ 0 := fun ω ↦
    mul_ne_zero (pow_ne_zero _ hωc) (by linarith [even_pow_nonneg (ω / ωc) N])
  have hcont : ContDiff ℝ m h := by
    have hp : ContDiff ℝ m (fun ω : ℝ ↦ (ωc ^ (2 * N)) * (1 + (ω / ωc) ^ (2 * N))) :=
      ContDiff.mul contDiff_const
        (ContDiff.add contDiff_const ((ContDiff.div_const contDiff_id ωc).pow (2 * N)))
    exact ContDiff.div contDiff_const hp hden
  have hf_cont : ContDiff ℝ m (fun ω : ℝ ↦ ω ^ (2 * N)) := contDiff_id.pow (2 * N)
  have h1_cont : ContDiff ℝ m (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hfun : (fun ω : ℝ ↦ ‖butterworthTransferFun N ωc (Complex.I * ω)‖ ^ 2) =
      fun ω : ℝ ↦ (1 : ℝ) - ω ^ (2 * N) * h ω := by
    ext ω
    rw [norm_sq_butterworthTransferFun_imagAxis N hN hωc ω]
    have hpow := even_pow_nonneg (ω / ωc) N
    have h1 : 1 + (ω / ωc) ^ (2 * N) ≠ 0 := by linarith
    have hpow_div : (ω / ωc) ^ (2 * N) = ω ^ (2 * N) / ωc ^ (2 * N) := div_pow ω ωc (2 * N)
    have hden2 : ωc ^ (2 * N) + ω ^ (2 * N) ≠ 0 := by
      have hpos : 0 < ωc ^ (2 * N) := by
        rw [mul_comm, pow_mul]
        exact sq_pos_of_ne_zero (pow_ne_zero N hωc)
      linarith [even_pow_nonneg ω N]
    simp only [h]
    rw [hpow_div]
    field_simp [hωc, h1, hden2]
    ring
  have hprod : iteratedDeriv m (fun ω : ℝ ↦ ω ^ (2 * N) * h ω) 0 = 0 := by
    rw [iteratedDeriv_fun_mul hf_cont.contDiffAt hcont.contDiffAt]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < 2 * N := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hm2
    simp [Nat.sub_ne_zero_of_lt hi_lt]
  rw [hfun, iteratedDeriv_fun_sub h1_cont.contDiffAt (hf_cont.mul hcont).contDiffAt,
    iteratedDeriv_const, ite_eq_right_iff.mpr (fun hm0 ↦ absurd hm0 (by omega)), hprod, sub_zero]

/-- Passband flatness improves with filter order: for $1 \le N_1 < N_2$ and
$0 < |\omega| < \omega_c$, the higher-order Butterworth filter stays strictly closer to unit
gain. -/
theorem norm_butterworthTransferFun_passband_lt (N₁ N₂ : ℕ) (hN₁ : 1 ≤ N₁) (hN : N₁ < N₂)
    {ωc ω : ℝ} (hωc : 0 < ωc) (hω0 : 0 < |ω|) (hω : |ω| < ωc) :
    ‖butterworthTransferFun N₁ ωc (Complex.I * ω)‖ <
      ‖butterworthTransferFun N₂ ωc (Complex.I * ω)‖ := by
  have hN₂ : 1 ≤ N₂ := le_trans hN₁ hN.le
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_sq_butterworthTransferFun_imagAxis N₁ hN₁ hωc.ne' ω,
    norm_sq_butterworthTransferFun_imagAxis N₂ hN₂ hωc.ne' ω]
  have hr0 : 0 < |ω / ωc| := by rw [abs_div, abs_of_pos hωc]; exact div_pos hω0 hωc
  have hr1 : |ω / ωc| < 1 := by rw [abs_div, abs_of_pos hωc, div_lt_one hωc]; exact hω
  have hpow : (ω / ωc) ^ (2 * N₂) < (ω / ωc) ^ (2 * N₁) := by
    have hlt := pow_lt_pow_right_of_lt_one₀ hr0 hr1 (by omega : 2 * N₁ < 2 * N₂)
    rwa [abs_pow_two_mul, abs_pow_two_mul] at hlt
  have hden2 : 0 < 1 + (ω / ωc) ^ (2 * N₂) := by linarith [even_pow_nonneg (ω / ωc) N₂]
  exact one_div_lt_one_div_of_lt hden2 (by linarith)

/-- Stopband roll-off sharpens with filter order: for $1 \le N_1 < N_2$ and $\omega_c < |\omega|$,
the higher-order Butterworth filter provides strictly stronger attenuation. -/
theorem norm_butterworthTransferFun_stopband_lt (N₁ N₂ : ℕ) (hN₁ : 1 ≤ N₁) (hN : N₁ < N₂)
    {ωc ω : ℝ} (hωc : 0 < ωc) (hω : ωc < |ω|) :
    ‖butterworthTransferFun N₂ ωc (Complex.I * ω)‖ <
      ‖butterworthTransferFun N₁ ωc (Complex.I * ω)‖ := by
  have hN₂ : 1 ≤ N₂ := le_trans hN₁ hN.le
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_sq_butterworthTransferFun_imagAxis N₁ hN₁ hωc.ne' ω,
    norm_sq_butterworthTransferFun_imagAxis N₂ hN₂ hωc.ne' ω]
  have hr1 : 1 < |ω / ωc| := by rw [abs_div, abs_of_pos hωc, one_lt_div hωc]; exact hω
  have hpow : (ω / ωc) ^ (2 * N₁) < (ω / ωc) ^ (2 * N₂) := by
    have hlt := pow_lt_pow_right₀ hr1 (by omega : 2 * N₁ < 2 * N₂)
    rwa [abs_pow_two_mul, abs_pow_two_mul] at hlt
  have hden1 : 0 < 1 + (ω / ωc) ^ (2 * N₁) := by linarith [even_pow_nonneg (ω / ωc) N₁]
  exact one_div_lt_one_div_of_lt hden1 (by linarith)

end FrequencyResponse

/-! ### 4. Diagonal S4D transfer function and S4D-BW realization -/

section DiagonalS4D

/-- Characteristic denominator polynomial of a diagonal state matrix $\mathrm{diag}(a)$ is
$\prod_k (X - C(a_k))$. -/
theorem sisoDenomPoly_diagonal {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (a : V → R) :
    Matrix.sisoDenomPoly (Matrix.diagonal a) = ∏ k : V, (X - C (a k)) := by
  rw [Matrix.sisoDenomPoly_def, Matrix.charpoly_diagonal]

/-- Transfer function of a diagonal S4D state-space model $(\mathrm{diag}(a), b, c)$ away from
the poles $a_k$: $G(s) = \sum_k \frac{c_k b_k}{s - a_k}$. -/
theorem sisoTransferFun_diagonal {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    (a b c : V → K) {s : K} (hs : ∀ k : V, s ≠ a k) :
    Matrix.sisoTransferFun (Matrix.diagonal a) b c s = ∑ k : V, (c k * b k) / (s - a k) := by
  rw [Matrix.sisoTransferFun_def]
  have hmat : s • (1 : Matrix V V K) - Matrix.diagonal a = Matrix.diagonal (fun k ↦ s - a k) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hinv : (Matrix.diagonal (fun k ↦ s - a k))⁻¹ = Matrix.diagonal (fun k ↦ (s - a k)⁻¹) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [sub_ne_zero.mpr (hs i)]
    · simp [hij]
  rw [hmat, hinv]
  simp only [dotProduct, div_eq_mul_inv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Partial-fraction residue $c_k = \frac{\omega_c^N}{\prod_{j \ne k} (s_k - s_j)}$ of the $N$-th
order Butterworth low-pass filter for diagonal S4D-BW realization with $\mathbf{B} = \mathbf{1}$. -/
noncomputable def butterworthResidue (N : ℕ) (ωc : ℝ) (k : Fin N) : ℂ :=
  (ωc : ℂ) ^ N / ∏ j ∈ Finset.univ.erase k, (butterworthPole N ωc k - butterworthPole N ωc j)

theorem butterworthResidue_def (N : ℕ) (ωc : ℝ) (k : Fin N) :
    butterworthResidue N ωc k =
      (ωc : ℂ) ^ N / ∏ j ∈ Finset.univ.erase k, (butterworthPole N ωc k - butterworthPole N ωc j) :=
  rfl

/-- Cutoff scaling of Butterworth residues: $c_k(\omega_c) = \omega_c \, c_k(1)$ for
$\omega_c \ne 0$. -/
theorem butterworthResidue_scale (N : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0) (k : Fin N) :
    butterworthResidue N ωc k = (ωc : ℂ) * butterworthResidue N 1 k := by
  have hωc' : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc
  have hN : 1 ≤ N := Nat.zero_lt_of_lt k.isLt
  have hprod : ∏ j ∈ Finset.univ.erase k, (butterworthPole N ωc k - butterworthPole N ωc j) =
      (ωc : ℂ) ^ (N - 1) *
        ∏ j ∈ Finset.univ.erase k, (s4dBWPole N k - s4dBWPole N j) := by
    have hfac : ∀ j ∈ Finset.univ.erase k,
        butterworthPole N ωc k - butterworthPole N ωc j =
          (ωc : ℂ) * (s4dBWPole N k - s4dBWPole N j) := fun j _ ↦ by
      rw [butterworthPole_def, butterworthPole_def, ← mul_sub]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hden0 : ∏ j ∈ Finset.univ.erase k, (s4dBWPole N k - s4dBWPole N j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (fun heq ↦ (Finset.mem_erase.mp hj).1 (s4dBWPole_injective N heq).symm)
  have hN_pow : (ωc : ℂ) ^ N = (ωc : ℂ) * (ωc : ℂ) ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hN]
  nth_rw 1 [butterworthResidue_def]
  rw [butterworthResidue_def, hprod, hN_pow, Complex.ofReal_one, one_pow]
  simp only [butterworthPole_one]
  field_simp [hωc', hden0]

/-- Conjugate symmetry of Butterworth residues: $\overline{c_k} = c_{N - 1 - k}$. -/
theorem star_butterworthResidue (N : ℕ) (ωc : ℝ) (k : Fin N) :
    star (butterworthResidue N ωc k) = butterworthResidue N ωc k.rev := by
  have hrev_prod :
      star (∏ j ∈ Finset.univ.erase k, (butterworthPole N ωc k - butterworthPole N ωc j)) =
        ∏ j ∈ Finset.univ.erase k.rev,
          (butterworthPole N ωc k.rev - butterworthPole N ωc j) := by
    rw [star_prod]
    refine Finset.prod_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_erase] at hj ⊢
      exact ⟨fun heq ↦ hj.1 (Fin.rev_injective heq), Finset.mem_univ _⟩
    · intro _ _ _ _ h; exact Fin.rev_injective h
    · intro j hj
      rw [Finset.mem_erase] at hj
      refine ⟨j.rev, Finset.mem_erase.mpr
        ⟨fun heq ↦ hj.1 (by rw [← heq, Fin.rev_rev]), Finset.mem_univ _⟩, Fin.rev_rev j⟩
    · intro j _
      rw [star_sub, star_butterworthPole, star_butterworthPole]
  rw [butterworthResidue_def, butterworthResidue_def, star_div₀, star_pow,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hrev_prod]

/-- The S4D-BW denominator polynomial of `Matrix.diagonal (s4dBWPole N)` equals
`MobileSensing.butterworthPoly N`. -/
theorem sisoDenomPoly_diagonal_s4dBWPole (N : ℕ) :
    Matrix.sisoDenomPoly (Matrix.diagonal (s4dBWPole N)) = butterworthPoly N :=
  sisoDenomPoly_diagonal (s4dBWPole N)

/-- Exact partial-fraction realization of the $N$-th order Butterworth filter as a diagonal S4D
system with $\mathbf{A} = \mathrm{diag}(s_0, \dots, s_{N-1})$, $\mathbf{B} = \mathbf{1}$, and
$\mathbf{C} = (c_0, \dots, c_{N-1})$. -/
theorem sisoTransferFun_diagonal_butterworthPole (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ} (hωc : ωc ≠ 0)
    {s : ℂ} (hs : ∀ k : Fin N, s ≠ butterworthPole N ωc k) :
    Matrix.sisoTransferFun (Matrix.diagonal (butterworthPole N ωc)) (fun _ ↦ 1)
        (butterworthResidue N ωc) s =
      butterworthTransferFun N ωc s := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hvinj : Set.InjOn (butterworthPole N ωc) (Finset.univ : Finset (Fin N)) :=
    (butterworthPole_injective N hωc).injOn
  have hsum_basis :
      ∑ k : Fin N, (Lagrange.basis Finset.univ (butterworthPole N ωc) k).eval s = 1 := by
    have h := congrArg (eval s) (Lagrange.sum_basis hvinj Finset.univ_nonempty)
    simpa [eval_finsetSum] using h
  have hbasis_eval : ∀ k : Fin N,
      butterworthResidue N ωc k / (s - butterworthPole N ωc k) =
        ((ωc : ℂ) ^ N / ∏ j : Fin N, (s - butterworthPole N ωc j)) *
          (Lagrange.basis Finset.univ (butterworthPole N ωc) k).eval s := by
    intro k
    have hbasis_k : (Lagrange.basis Finset.univ (butterworthPole N ωc) k).eval s =
        (∏ j ∈ Finset.univ.erase k, (s - butterworthPole N ωc j)) /
          (∏ j ∈ Finset.univ.erase k, (butterworthPole N ωc k - butterworthPole N ωc j)) := by
      simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
        eval_X, Finset.prod_mul_distrib, Finset.prod_inv_distrib, inv_mul_eq_div]
    have hsplit : (∏ j : Fin N, (s - butterworthPole N ωc j)) =
        (s - butterworthPole N ωc k) *
          ∏ j ∈ Finset.univ.erase k, (s - butterworthPole N ωc j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ s - butterworthPole N ωc j)
        (Finset.mem_univ k)).symm
    have hres_den :
        (∏ j ∈ Finset.univ.erase k, (butterworthPole N ωc k - butterworthPole N ωc j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr fun heq ↦
        (Finset.mem_erase.mp hj).1 (butterworthPole_injective N hωc heq).symm
    have h_erase_ne : ∏ j ∈ Finset.univ.erase k, (s - butterworthPole N ωc j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hs j)
    have hsk : s - butterworthPole N ωc k ≠ 0 := sub_ne_zero.mpr (hs k)
    rw [butterworthResidue_def, hbasis_k, hsplit]
    field_simp [hres_den, h_erase_ne, hsk]
  rw [sisoTransferFun_diagonal (butterworthPole N ωc) (fun _ ↦ 1) (butterworthResidue N ωc) hs,
    butterworthTransferFun_eq_div_prod]
  simp_rw [mul_one, hbasis_eval, ← Finset.mul_sum, hsum_basis, mul_one]

/-- Scaled S4D-BW realization: using the unit-radius S4D-BW poles `MobileSensing.s4dBWPole`
evaluated at $s / \omega_c$ recovers `MobileSensing.butterworthTransferFun` for $\omega_c \ne 0$. -/
theorem sisoTransferFun_diagonal_s4dBWPole (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ} (hωc : ωc ≠ 0)
    {s : ℂ} (hs : ∀ k : Fin N, s ≠ butterworthPole N ωc k) :
    Matrix.sisoTransferFun (Matrix.diagonal (s4dBWPole N)) (fun _ ↦ 1)
        (butterworthResidue N 1) (s / ωc) =
      butterworthTransferFun N ωc s := by
  have hωc' : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc
  have hs1 : ∀ k : Fin N, s / (ωc : ℂ) ≠ butterworthPole N 1 k := fun k h ↦ by
    apply hs k
    rw [butterworthPole_one] at h
    rw [butterworthPole_def]
    exact ((div_eq_iff hωc').mp h).trans (mul_comm _ _)
  have hdiag : butterworthPole N 1 = s4dBWPole N := funext (butterworthPole_one N)
  rw [← hdiag, sisoTransferFun_diagonal_butterworthPole N hN one_ne_zero hs1,
    ← butterworthTransferFun_scale N hωc s]

/-- Imaginary-axis S4D-BW realization: for $N \ge 1$ and $\omega_c \ne 0$, the diagonal S4D-BW
transfer function matches $G_{BW_N}(i \omega)$ at every real frequency $\omega \in \mathbb{R}$. -/
theorem sisoTransferFun_diagonal_butterworthPole_imagAxis (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ}
    (hωc : ωc ≠ 0) (ω : ℝ) :
    Matrix.sisoTransferFun (Matrix.diagonal (butterworthPole N ωc)) (fun _ ↦ 1)
        (butterworthResidue N ωc) (Complex.I * ω) =
      butterworthTransferFun N ωc (Complex.I * ω) :=
  sisoTransferFun_diagonal_butterworthPole N hN hωc (imagAxis_ne_butterworthPole N hωc ω)

/-- Squared magnitude of the diagonal S4D-BW frequency response equals
$1 / (1 + (\omega / \omega_c)^{2N})$ for $N \ge 1$ and $\omega_c \ne 0$. -/
theorem norm_sq_sisoTransferFun_diagonal_butterworthPole_imagAxis (N : ℕ) (hN : 1 ≤ N) {ωc : ℝ}
    (hωc : ωc ≠ 0) (ω : ℝ) :
    ‖Matrix.sisoTransferFun (Matrix.diagonal (butterworthPole N ωc)) (fun _ ↦ 1)
        (butterworthResidue N ωc) (Complex.I * ω)‖ ^ 2 =
      1 / (1 + (ω / ωc) ^ (2 * N)) := by
  rw [sisoTransferFun_diagonal_butterworthPole_imagAxis N hN hωc ω,
    norm_sq_butterworthTransferFun_imagAxis N hN hωc ω]

end DiagonalS4D

/-! ### 5. Concrete low-order checks and joint non-vacuity witnesses -/

section ConcreteChecks

/-- First-order S4D-BW pole: $s_0 = -1$. -/
@[simp, grind =]
theorem s4dBWPole_one_zero : s4dBWPole 1 0 = -1 := by
  have hang : s4dBWPoleAngle 1 0 = Real.pi := by
    rw [s4dBWPoleAngle_def]
    simp only [Fin.val_zero, Nat.cast_one]
    ring
  rw [s4dBWPole_eq_exp_ofReal, hang, mul_comm, Complex.exp_pi_mul_I]

/-- First-order Butterworth polynomial: $B_1(X) = X + 1$. -/
theorem butterworthPoly_one : butterworthPoly 1 = X + 1 := by
  rw [butterworthPoly_def, Fin.prod_univ_one, s4dBWPole_one_zero, map_neg, map_one, sub_neg_eq_add]

/-- First-order Butterworth transfer function: $G_{BW_1}(s) = \frac{\omega_c}{s + \omega_c}$. -/
theorem butterworthTransferFun_one (ωc : ℝ) (s : ℂ) :
    butterworthTransferFun 1 ωc s = (ωc : ℂ) / (s + ωc) := by
  rw [butterworthTransferFun_def, Fin.prod_univ_one, butterworthPole_def, s4dBWPole_one_zero,
    mul_neg_one, sub_neg_eq_add]

/-- First-order Butterworth residue equals $\omega_c$. -/
theorem butterworthResidue_one (ωc : ℝ) : butterworthResidue 1 ωc 0 = (ωc : ℂ) := by
  simp [butterworthResidue_def]

/-- Second-order unit-radius S4D-BW pole $k = 0$: $-\frac{\sqrt{2}}{2} + i \frac{\sqrt{2}}{2}$. -/
theorem s4dBWPole_two_zero :
    s4dBWPole 2 0 = -(Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I := by
  have hang : s4dBWPoleAngle 2 0 = Real.pi / 4 + Real.pi / 2 := by
    rw [s4dBWPoleAngle_def]
    simp only [Fin.val_zero, Nat.cast_ofNat]
    ring
  rw [s4dBWPole_eq_exp_ofReal, hang, mul_comm Complex.I, Complex.exp_ofReal_mul_I,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_pi_div_four, Real.cos_pi_div_four]
  push_cast
  ring

/-- Second-order unit-radius S4D-BW pole $k = 1$: $-\frac{\sqrt{2}}{2} - i \frac{\sqrt{2}}{2}$. -/
theorem s4dBWPole_two_one :
    s4dBWPole 2 1 = -(Real.sqrt 2 : ℂ) / 2 - (Real.sqrt 2 : ℂ) / 2 * Complex.I := by
  have hrev : (0 : Fin 2).rev = 1 := rfl
  rw [← hrev, ← star_s4dBWPole 2 0, s4dBWPole_two_zero]
  simp only [Complex.star_def, map_add, map_div₀, map_neg, Complex.conj_ofReal,
    map_mul, map_ofNat, Complex.conj_I]
  ring

/-- Second-order Butterworth polynomial: $B_2(X) = X^2 + \sqrt{2} X + 1$. -/
theorem butterworthPoly_two :
    butterworthPoly 2 = X ^ 2 + C (Real.sqrt 2 : ℂ) * X + 1 := by
  rw [butterworthPoly_def, Fin.prod_univ_two, s4dBWPole_two_zero, s4dBWPole_two_one]
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hpoly : ∀ a b : ℂ, (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) :=
    fun a b ↦ by simp only [map_add, map_mul]; ring
  have hsum :
      (-(Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I) +
        (-(Real.sqrt 2 : ℂ) / 2 - (Real.sqrt 2 : ℂ) / 2 * Complex.I) = -(Real.sqrt 2 : ℂ) := by
    ring
  have hprod :
      (-(Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I) *
        (-(Real.sqrt 2 : ℂ) / 2 - (Real.sqrt 2 : ℂ) / 2 * Complex.I) = 1 := by
    calc
      (-(Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I) *
          (-(Real.sqrt 2 : ℂ) / 2 - (Real.sqrt 2 : ℂ) / 2 * Complex.I)
        = (Real.sqrt 2 : ℂ) ^ 2 / 4 - ((Real.sqrt 2 : ℂ) ^ 2 / 4) * Complex.I ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq, hsqrt]; norm_num
  rw [hpoly, hsum, hprod, map_neg, map_one]
  ring

/-- Second-order Butterworth transfer function:
$G_{BW_2}(s) = \frac{\omega_c^2}{s^2 + \sqrt{2} \omega_c s + \omega_c^2}$. -/
theorem butterworthTransferFun_two (ωc : ℝ) (s : ℂ) :
    butterworthTransferFun 2 ωc s =
      (ωc : ℂ) ^ 2 / (s ^ 2 + (Real.sqrt 2 : ℂ) * (ωc : ℂ) * s + (ωc : ℂ) ^ 2) := by
  by_cases hωc : ωc = 0
  · subst hωc; simp [butterworthTransferFun_eq_div_prod]
  · have hωc' : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc
    have hden :
        (s / (ωc : ℂ)) ^ 2 + (Real.sqrt 2 : ℂ) * (s / (ωc : ℂ)) + 1 =
          (s ^ 2 + (Real.sqrt 2 : ℂ) * (ωc : ℂ) * s + (ωc : ℂ) ^ 2) / (ωc : ℂ) ^ 2 := by
      field_simp [hωc']
    rw [butterworthTransferFun_eq_div_butterworthPoly 2 hωc, butterworthPoly_two]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one]
    rw [hden, one_div_div]

/-- Non-vacuity witness at order $N = 2$ and cutoff $\omega_c = 1$: strict Hurwitz stability,
distinct poles, diagonal S4D-BW realization, $-3\text{ dB}$ cutoff gain, and strict passband
flatness and stopband roll-off advantage over order $N = 1$. -/
theorem exists_butterworth_order_two_witness :
    (∀ k : Fin 2, ‖butterworthPole 2 1 k‖ = 1 ∧ (butterworthPole 2 1 k).re < 0) ∧
      Function.Injective (butterworthPole 2 1) ∧
      (∀ ω : ℝ,
        Matrix.sisoTransferFun (Matrix.diagonal (butterworthPole 2 1)) (fun _ ↦ 1)
          (butterworthResidue 2 1) (Complex.I * ω) =
          butterworthTransferFun 2 1 (Complex.I * ω)) ∧
      ‖butterworthTransferFun 2 1 (Complex.I * 1)‖ ^ 2 = 1 / 2 ∧
      ‖butterworthTransferFun 1 1 (Complex.I * (1 / 2 : ℝ))‖ <
        ‖butterworthTransferFun 2 1 (Complex.I * (1 / 2 : ℝ))‖ ∧
      ‖butterworthTransferFun 2 1 (Complex.I * (2 : ℝ))‖ <
        ‖butterworthTransferFun 1 1 (Complex.I * (2 : ℝ))‖ :=
  ⟨fun k ↦ ⟨norm_butterworthPole_of_nonneg 2 zero_le_one k,
      butterworthPole_re_neg 2 zero_lt_one k⟩,
    butterworthPole_injective 2 one_ne_zero,
    sisoTransferFun_diagonal_butterworthPole_imagAxis 2 (by omega) one_ne_zero,
    norm_sq_butterworthTransferFun_cutoff 2 (by omega) one_ne_zero,
    norm_butterworthTransferFun_passband_lt 1 2 le_rfl (by omega) zero_lt_one
      (by norm_num) (by norm_num),
    norm_butterworthTransferFun_stopband_lt 1 2 le_rfl (by omega) zero_lt_one (by norm_num)⟩

end ConcreteChecks

end MobileSensing
