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

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2407_10338.DiscreteS4D
public import Papers.arxiv_2407_10338.DoubleGyre
public import Papers.arxiv_2407_10338.KolmogorovFlow

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral

/-!
# Robust S4D Cascades, $H_2$ Noise-Sensitivity Reduction, and SHRED-rS4D Mobile Sensing

Formalization of the robust S4D (rS4D) cascade architecture, frequency-domain $H_2$ system norm
and strict noise-sensitivity reduction via S4D-BW low-pass pre-filtering, feature normalization
and mobile sensor inputs, strictly causal SHRED-rS4D reconstruction on authentic `S4DLayer` blocks
with recurrent rollout equivalence and single-step disturbance bounds, warmup-windowed terminal
MSE/RMSE losses, and experimental benchmark setups from Jiazhong Mei and J. Nathan Kutz,
*Long Sequence Decoder Network for Mobile Sensing* (`arXiv:2407.10338v1`,
`https://arxiv.org/abs/2407.10338v1`, CC0 1.0).

## Main declarations

- **rS4D cascade transfer function**: `MobileSensing.rs4dCascadeTransferFun`,
  `MobileSensing.rs4dCascadeTransferFun_eq_sisoTransferFun_mul`,
  `MobileSensing.norm_sq_rs4dCascadeTransferFun_imagAxis`,
  `MobileSensing.norm_rs4dCascadeTransferFun_imagAxis_le`,
  `MobileSensing.rs4dCascadeTransferFun_zero`,
  `MobileSensing.norm_rs4dCascadeTransferFun_imagAxis_lt`,
  `MobileSensing.norm_rs4dCascadeTransferFun_stopband_lt`.
- **$H_2$ norm & noise-sensitivity reduction**: `MobileSensing.freqH2NormSq`,
  `MobileSensing.freqH2Norm`, `MobileSensing.freqH2NormSq_nonneg`,
  `MobileSensing.integrable_inv_norm_sq_imagAxis_sub`,
  `MobileSensing.integral_inv_norm_sq_imagAxis_sub`, `MobileSensing.freqH2NormSq_singlePole`,
  `MobileSensing.freqH2NormSq_s4dLinMode`,
  `MobileSensing.integrable_norm_sq_sisoTransferFun_s4dLinDiag_imagAxis`,
  `MobileSensing.freqH2NormSq_butterworth_mul_le`, `MobileSensing.freqH2NormSq_butterworth_mul_lt`,
  `MobileSensing.freqH2NormSq_rs4dCascadeTransferFun_le`,
  `MobileSensing.freqH2NormSq_rs4dCascadeTransferFun_lt`.
- **Normalization, mobile sensing & SHRED-rS4D**: `MobileSensing.zscoreStandardize`,
  `MobileSensing.zscoreDestandardize`, `MobileSensing.zscoreEquiv`,
  `MobileSensing.unitIntervalNormalize`, `MobileSensing.unitIntervalDenormalize`,
  `MobileSensing.unitIntervalEquiv`, `MobileSensing.unitIntervalNormalize_mem_Icc_iff`,
  `MobileSensing.mobileSensorFeature`, `MobileSensing.normalizedMobileSensorFeature`,
  `MobileSensing.SHREDRS4DArchitecture`, `MobileSensing.SHREDRS4DArchitecture.decoder`,
  `MobileSensing.SHREDRS4DArchitecture.encodeStep`,
  `MobileSensing.SHREDRS4DArchitecture.encodeStep_eq_recurrent`,
  `MobileSensing.SHREDRS4DArchitecture.predictState`,
  `MobileSensing.SHREDRS4DArchitecture.predictState_causal`,
  `MobileSensing.SHREDRS4DArchitecture.norm_predictState_disturb_sub_le`.
- **Warmup MSE/RMSE & setups**: `MobileSensing.warmupTailMSE`, `MobileSensing.warmupTailRMSE`,
  `MobileSensing.warmupTailMSE_nonneg`, `MobileSensing.warmupTailMSE_eq_zero_iff`,
  `MobileSensing.warmupTailMSE_congr_tail`, `MobileSensing.warmupTailMSE_one`,
  `MobileSensing.warmupTailMSE_disturb_le`, `MobileSensing.detonationTNTDensities`,
  benchmark specializations, and `MobileSensing.exists_shred_rs4d_intended_domain_witness`.

## Source correspondence

- `2-method.tex`:
  - Section 2.3 (lines 147--150): `rs4dCascadeTransferFun`,
    `rs4dCascadeTransferFun_eq_sisoTransferFun_mul`, `norm_sq_rs4dCascadeTransferFun_imagAxis`,
    `norm_rs4dCascadeTransferFun_stopband_lt`.
  - Section 2.4 (lines 152--162): `mobileSensorFeature`, `SHREDRS4DArchitecture`,
    `SHREDRS4DArchitecture.encodeStep_eq_recurrent`, `SHREDRS4DArchitecture.predictState`,
    `warmupTailMSE`, `warmupTailRMSE`.
- `3-results.tex`:
  - Section 3.1 (lines 53, 56--62, 65, 81--84, 166--167): `zscoreStandardize`,
    `unitIntervalNormalize`, `freqH2NormSq`, `freqH2NormSq_butterworth_mul_le`,
    `freqH2NormSq_butterworth_mul_lt`, `freqH2NormSq_rs4dCascadeTransferFun_lt`,
    `SHREDRS4DArchitecture.norm_predictState_disturb_sub_le`, Double Gyre setup & MSE.
  - Section 3.2 (lines 196--206): HYCOM SST setup & `warmupTailMSE_hycom_eq`.
  - Section 3.3 (lines 263--271): `warmupTailMSE_kolmogorov_eq`.
  - Section 3.4 (lines 319--333): `detonationTNTDensities` & Detonation Wave setup.

## Formalization Notes

None.
-/

@[expose] public section

namespace MobileSensing

open MeasureTheory
open scoped Matrix NNReal

/-! ### 1. Robust S4D Cascade Transfer Function -/

section RS4DCascade

/-- Transfer function of an rS4D cascade: an `N_BW`-th order Butterworth low-pass filter with
cutoff `ωc` in front of an `N_Lin`-dimensional diagonal S4D-Lin system. -/
noncomputable def rs4dCascadeTransferFun (N_BW N_Lin : ℕ) (ωc : ℝ)
    (bLin cLin : Fin N_Lin → ℂ) (s : ℂ) : ℂ :=
  butterworthTransferFun N_BW ωc s *
    Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin s

theorem rs4dCascadeTransferFun_def (N_BW N_Lin : ℕ) (ωc : ℝ) (bLin cLin : Fin N_Lin → ℂ) :
    rs4dCascadeTransferFun N_BW N_Lin ωc bLin cLin = fun s ↦
      butterworthTransferFun N_BW ωc s *
        Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin s := rfl

@[simp, grind =] theorem rs4dCascadeTransferFun_apply (N_BW N_Lin : ℕ) (ωc : ℝ)
    (bLin cLin : Fin N_Lin → ℂ) (s : ℂ) :
    rs4dCascadeTransferFun N_BW N_Lin ωc bLin cLin s =
      butterworthTransferFun N_BW ωc s *
        Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin s := rfl

/-- No S4D-Lin diagonal pole lies on the imaginary axis `i ω`. -/
theorem imagAxis_ne_s4dLinDiag (N : ℕ) (ω : ℝ) (n : Fin N) :
    Complex.I * (ω : ℂ) ≠ s4dLinDiag N n := by
  intro h; have hre := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, sub_zero] at hre
  linarith [s4dLinDiag_re_neg N n]

/-- Away from Butterworth poles, `rs4dCascadeTransferFun` equals the product of the diagonal
S4D-BW and diagonal S4D-Lin transfer functions. -/
theorem rs4dCascadeTransferFun_eq_sisoTransferFun_mul (N_BW N_Lin : ℕ) (hBW : 1 ≤ N_BW)
    {ωc : ℝ} (hωc : ωc ≠ 0) (bLin cLin : Fin N_Lin → ℂ) {s : ℂ}
    (hs : ∀ k : Fin N_BW, s ≠ butterworthPole N_BW ωc k) :
    rs4dCascadeTransferFun N_BW N_Lin ωc bLin cLin s =
      Matrix.sisoTransferFun (Matrix.diagonal (butterworthPole N_BW ωc)) 1
          (butterworthResidue N_BW ωc) s *
        Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin s := by
  have hbw := sisoTransferFun_diagonal_butterworthPole N_BW hBW hωc hs
  change Matrix.sisoTransferFun (Matrix.diagonal (butterworthPole N_BW ωc)) 1
    (butterworthResidue N_BW ωc) s = butterworthTransferFun N_BW ωc s at hbw
  rw [rs4dCascadeTransferFun_apply, hbw]

/-- Along `s = i ω`, `rs4dCascadeTransferFun` equals the product of the diagonal S4D-BW and
diagonal S4D-Lin transfer functions. -/
theorem rs4dCascadeTransferFun_imagAxis_eq_sisoTransferFun_mul (N_BW N_Lin : ℕ) (hBW : 1 ≤ N_BW)
    {ωc : ℝ} (hωc : ωc ≠ 0) (bLin cLin : Fin N_Lin → ℂ) (ω : ℝ) :
    rs4dCascadeTransferFun N_BW N_Lin ωc bLin cLin (Complex.I * ω) =
      Matrix.sisoTransferFun (Matrix.diagonal (butterworthPole N_BW ωc)) 1
          (butterworthResidue N_BW ωc) (Complex.I * ω) *
        Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin (Complex.I * ω) :=
  rs4dCascadeTransferFun_eq_sisoTransferFun_mul N_BW N_Lin hBW hωc bLin cLin
    (imagAxis_ne_butterworthPole N_BW hωc ω)

/-- Partial-fraction expansion of the S4D-Lin diagonal transfer function on `i ℝ`. -/
theorem sisoTransferFun_s4dLinDiag_imagAxis (N_Lin : ℕ) (bLin cLin : Fin N_Lin → ℂ) (ω : ℝ) :
    Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin (Complex.I * ω) =
      ∑ n : Fin N_Lin, (cLin n * bLin n) / (Complex.I * ω - s4dLinDiag N_Lin n) :=
  sisoTransferFun_diagonal (s4dLinDiag N_Lin) bLin cLin (imagAxis_ne_s4dLinDiag N_Lin ω)

/-- Exact squared frequency response of the rS4D cascade on `i ℝ`. -/
theorem norm_sq_rs4dCascadeTransferFun_imagAxis (N_BW N_Lin : ℕ) (hBW : 1 ≤ N_BW)
    {ωc : ℝ} (hωc : ωc ≠ 0) (bLin cLin : Fin N_Lin → ℂ) (ω : ℝ) :
    ‖rs4dCascadeTransferFun N_BW N_Lin ωc bLin cLin (Complex.I * ω)‖ ^ 2 =
      ‖Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin (Complex.I * ω)‖ ^ 2 /
        (1 + (ω / ωc) ^ (2 * N_BW)) := by
  rw [rs4dCascadeTransferFun_apply, norm_mul, mul_pow,
    norm_sq_butterworthTransferFun_imagAxis N_BW hBW hωc ω, one_div, inv_mul_eq_div]

/-- Non-amplification: S4D-BW filtering never increases magnitude response at any frequency. -/
theorem norm_rs4dCascadeTransferFun_imagAxis_le (N_BW N_Lin : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0)
    (bLin cLin : Fin N_Lin → ℂ) (ω : ℝ) :
    ‖rs4dCascadeTransferFun N_BW N_Lin ωc bLin cLin (Complex.I * ω)‖ ≤
      ‖Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin (Complex.I * ω)‖ := by
  rw [rs4dCascadeTransferFun_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (norm_butterworthTransferFun_imagAxis_le_one N_BW hωc ω)

/-- Exact DC preservation: at `s = 0`, the rS4D cascade equals the unfiltered S4D-Lin gain. -/
theorem rs4dCascadeTransferFun_zero (N_BW N_Lin : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0)
    (bLin cLin : Fin N_Lin → ℂ) :
    rs4dCascadeTransferFun N_BW N_Lin ωc bLin cLin 0 =
      Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin 0 := by
  rw [rs4dCascadeTransferFun_apply, butterworthTransferFun_zero N_BW hωc, one_mul]

/-- Strict attenuation at any `ω ≠ 0` where the S4D-Lin response is nonzero. -/
theorem norm_rs4dCascadeTransferFun_imagAxis_lt (N_BW N_Lin : ℕ) (hBW : 1 ≤ N_BW)
    {ωc : ℝ} (hωc : ωc ≠ 0) (bLin cLin : Fin N_Lin → ℂ) {ω : ℝ} (hω : ω ≠ 0)
    (hLin : Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin
      (Complex.I * ω) ≠ 0) :
    ‖rs4dCascadeTransferFun N_BW N_Lin ωc bLin cLin (Complex.I * ω)‖ <
      ‖Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin (Complex.I * ω)‖ := by
  have hbw : ‖butterworthTransferFun N_BW ωc (Complex.I * ω)‖ < 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [norm_sq_butterworthTransferFun_imagAxis N_BW hBW hωc ω, one_pow]
    have hpow : 0 < (ω / ωc) ^ (2 * N_BW) := by
      rw [mul_comm, pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero N_BW (div_ne_zero hω hωc))
    exact (div_lt_one (by linarith)).mpr (by linarith)
  rw [rs4dCascadeTransferFun_apply, norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hLin) hbw

/-- Higher S4D-BW filtering order yields strictly stronger stopband attenuation for `|ω| > ωc`. -/
theorem norm_rs4dCascadeTransferFun_stopband_lt (N₁ N₂ N_Lin : ℕ) (hN₁ : 1 ≤ N₁) (hN : N₁ < N₂)
    {ωc ω : ℝ} (hωc : 0 < ωc) (hω : ωc < |ω|) (bLin cLin : Fin N_Lin → ℂ)
    (hLin : Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin
      (Complex.I * ω) ≠ 0) :
    ‖rs4dCascadeTransferFun N₂ N_Lin ωc bLin cLin (Complex.I * ω)‖ <
      ‖rs4dCascadeTransferFun N₁ N_Lin ωc bLin cLin (Complex.I * ω)‖ := by
  rw [rs4dCascadeTransferFun_apply, rs4dCascadeTransferFun_apply, norm_mul, norm_mul]
  exact mul_lt_mul_of_pos_right
    (norm_butterworthTransferFun_stopband_lt N₁ N₂ hN₁ hN hωc hω) (norm_pos_iff.mpr hLin)

end RS4DCascade

/-! ### 2. Frequency-Domain $H_2$ System Norm and Strict Noise-Sensitivity Reduction -/

section H2Norm

/-- Frequency-domain squared $H_2$ system norm `(1 / (2π)) * ∫ ω : ℝ, ‖G (i ω)‖^2`. Theorems
evaluating or comparing `freqH2NormSq` carry explicit `Integrable` guards. -/
noncomputable def freqH2NormSq (G : ℂ → ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ ω : ℝ, ‖G (Complex.I * ω)‖ ^ 2

theorem freqH2NormSq_def (G : ℂ → ℂ) :
    freqH2NormSq G = (1 / (2 * Real.pi)) * ∫ ω : ℝ, ‖G (Complex.I * ω)‖ ^ 2 := rfl

/-- Frequency-domain $H_2$ system norm `√(freqH2NormSq G)`. -/
noncomputable def freqH2Norm (G : ℂ → ℂ) : ℝ := Real.sqrt (freqH2NormSq G)

theorem freqH2Norm_def (G : ℂ → ℂ) : freqH2Norm G = Real.sqrt (freqH2NormSq G) := rfl

/-- Nonnegativity of `freqH2NormSq`. -/
theorem freqH2NormSq_nonneg (G : ℂ → ℂ) : 0 ≤ freqH2NormSq G :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Nonnegativity of `freqH2Norm`. -/
theorem freqH2Norm_nonneg (G : ℂ → ℂ) : 0 ≤ freqH2Norm G := Real.sqrt_nonneg _

/-- Squaring `freqH2Norm G` recovers `freqH2NormSq G`. -/
theorem freqH2Norm_sq (G : ℂ → ℂ) : freqH2Norm G ^ 2 = freqH2NormSq G :=
  Real.sq_sqrt (freqH2NormSq_nonneg G)

private lemma inv_norm_sq_imagAxis_sub_eq {a : ℂ} (ha : a.re < 0) (ω : ℝ) :
    (‖Complex.I * (ω : ℂ) - a‖ ^ 2)⁻¹ =
      ((-a.re) ^ 2)⁻¹ * (1 + ((-a.re)⁻¹ * (ω - a.im)) ^ 2)⁻¹ := by
  have hsq : ‖Complex.I * (ω : ℂ) - a‖ ^ 2 = (-a.re) ^ 2 + (ω - a.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hsq, ← mul_inv]; congr 1; field_simp [ha.ne]

/-- Every strictly Hurwitz single-pole denominator `ω ↦ (‖iω - a‖²)⁻¹` (`a.re < 0`) is
integrable over `ℝ`. -/
theorem integrable_inv_norm_sq_imagAxis_sub {a : ℂ} (ha : a.re < 0) :
    Integrable (fun ω : ℝ ↦ (‖Complex.I * (ω : ℂ) - a‖ ^ 2)⁻¹) := by
  have hbase := integrable_inv_one_add_mul_sq (b := (-a.re)⁻¹) (inv_ne_zero (by linarith))
  exact ((hbase.comp_sub_right a.im).const_mul ((-a.re) ^ 2)⁻¹).congr
    (Filter.Eventually.of_forall fun ω ↦ (inv_norm_sq_imagAxis_sub_eq ha ω).symm)

/-- Exact Lorentzian integral of a strictly Hurwitz single-pole denominator (`a.re < 0`). -/
theorem integral_inv_norm_sq_imagAxis_sub {a : ℂ} (ha : a.re < 0) :
    ∫ ω : ℝ, (‖Complex.I * (ω : ℂ) - a‖ ^ 2)⁻¹ = Real.pi / (-a.re) := by
  have hr_pos : 0 < -a.re := by linarith
  have heq : (fun ω : ℝ ↦ (‖Complex.I * (ω : ℂ) - a‖ ^ 2)⁻¹) =
      fun ω : ℝ ↦ ((-a.re) ^ 2)⁻¹ * (1 + ((-a.re)⁻¹ * (ω - a.im)) ^ 2)⁻¹ :=
    funext (inv_norm_sq_imagAxis_sub_eq ha)
  rw [heq, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ (1 + ((-a.re)⁻¹ * u) ^ 2)⁻¹) a.im,
    integral_univ_inv_one_add_mul_sq (-a.re)⁻¹, abs_of_pos (inv_pos.mpr hr_pos)]
  field_simp [hr_pos.ne']

/-- Integrability of `ω ↦ ‖α / (iω - a)‖²` for any strictly Hurwitz pole `a` (`a.re < 0`). -/
theorem integrable_norm_sq_singlePole {a : ℂ} (ha : a.re < 0) (α : ℂ) :
    Integrable (fun ω : ℝ ↦ ‖α / (Complex.I * (ω : ℂ) - a)‖ ^ 2) := by
  have heq : (fun ω : ℝ ↦ ‖α / (Complex.I * (ω : ℂ) - a)‖ ^ 2) =
      fun ω : ℝ ↦ ‖α‖ ^ 2 * (‖Complex.I * (ω : ℂ) - a‖ ^ 2)⁻¹ :=
    funext fun ω ↦ by rw [norm_div, div_pow, div_eq_mul_inv]
  rw [heq]; exact (integrable_inv_norm_sq_imagAxis_sub ha).const_mul _

/-- Exact squared $H_2$ norm of a single-pole Hurwitz mode `s ↦ α / (s - a)` (`a.re < 0`). -/
theorem freqH2NormSq_singlePole {a : ℂ} (ha : a.re < 0) (α : ℂ) :
    freqH2NormSq (fun s ↦ α / (s - a)) = ‖α‖ ^ 2 / (-2 * a.re) := by
  have heq : (fun ω : ℝ ↦ ‖α / (Complex.I * (ω : ℂ) - a)‖ ^ 2) =
      fun ω : ℝ ↦ ‖α‖ ^ 2 * (‖Complex.I * (ω : ℂ) - a‖ ^ 2)⁻¹ :=
    funext fun ω ↦ by rw [norm_div, div_pow, div_eq_mul_inv]
  rw [freqH2NormSq_def, heq, integral_const_mul, integral_inv_norm_sq_imagAxis_sub ha]
  field_simp [Real.pi_ne_zero, ha.ne]

/-- Every S4D-Lin mode `s ↦ α / (s - s4dLinDiag N n)` has exact squared $H_2$ norm `‖α‖²`. -/
theorem freqH2NormSq_s4dLinMode (N : ℕ) (n : Fin N) (α : ℂ) :
    freqH2NormSq (fun s ↦ α / (s - s4dLinDiag N n)) = ‖α‖ ^ 2 := by
  rw [freqH2NormSq_singlePole (s4dLinDiag_re_neg N n) α, s4dLinDiag_re]; norm_num

/-- Continuity of the S4D-Lin diagonal transfer function along `i ℝ`. -/
theorem continuous_sisoTransferFun_s4dLinDiag_imagAxis (N_Lin : ℕ) (bLin cLin : Fin N_Lin → ℂ) :
    Continuous (fun ω : ℝ ↦
      Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin (Complex.I * ω)) := by
  rw [show (fun ω : ℝ ↦
      Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin (Complex.I * ω)) =
      fun ω : ℝ ↦ ∑ n : Fin N_Lin, (cLin n * bLin n) / (Complex.I * ω - s4dLinDiag N_Lin n) from
      funext (sisoTransferFun_s4dLinDiag_imagAxis N_Lin bLin cLin)]
  exact continuous_finsetSum Finset.univ fun n _ ↦ continuous_const.div
    ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const)
    fun ω ↦ sub_ne_zero.mpr (imagAxis_ne_s4dLinDiag N_Lin ω n)

/-- Square-integrability of `ω ↦ ‖G_{Lin}(iω)‖²` for every S4D-Lin diagonal transfer function. -/
theorem integrable_norm_sq_sisoTransferFun_s4dLinDiag_imagAxis (N_Lin : ℕ)
    (bLin cLin : Fin N_Lin → ℂ) :
    Integrable (fun ω : ℝ ↦
      ‖Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin
        (Complex.I * ω)‖ ^ 2) := by
  have hg_int : Integrable (fun ω : ℝ ↦ (N_Lin : ℝ) *
      ∑ n : Fin N_Lin, ‖(cLin n * bLin n) / (Complex.I * ω - s4dLinDiag N_Lin n)‖ ^ 2) :=
    (integrable_finsetSum Finset.univ fun n _ ↦
      integrable_norm_sq_singlePole (s4dLinDiag_re_neg N_Lin n) (cLin n * bLin n)).const_mul _
  have hf_cont := ((continuous_sisoTransferFun_s4dLinDiag_imagAxis N_Lin bLin cLin).norm).pow 2
  refine hg_int.mono' hf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sisoTransferFun_s4dLinDiag_imagAxis]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (Finset.univ : Finset (Fin N_Lin))
    fun n ↦ (cLin n * bLin n) / (Complex.I * ω - s4dLinDiag N_Lin n)) 2
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N_Lin)))
    (f := fun n ↦ ‖(cLin n * bLin n) / (Complex.I * ω - s4dLinDiag N_Lin n)‖)
  rw [Finset.card_univ, Fintype.card_fin] at h2; exact h1.trans h2

/-- For `1 ≤ N_Lin` and `bLin = 1, cLin = 1`, the S4D-Lin transfer function is nonzero everywhere
on `i ℝ`. -/
theorem sisoTransferFun_s4dLinDiag_ones_imagAxis_ne_zero {N_Lin : ℕ} (hN : 1 ≤ N_Lin) (ω : ℝ) :
    Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) 1 1 (Complex.I * ω) ≠ 0 := by
  have hre_pos : ∀ n : Fin N_Lin, 0 < (1 / (Complex.I * (ω : ℂ) - s4dLinDiag N_Lin n)).re :=
    fun n ↦ by
      have hz := sub_ne_zero.mpr (imagAxis_ne_s4dLinDiag N_Lin ω n)
      rw [one_div, Complex.inv_re, Complex.sub_re]
      have hre : (Complex.I * (ω : ℂ)).re - (s4dLinDiag N_Lin n).re = 1 / 2 := by
        rw [s4dLinDiag_re]; simp [Complex.mul_re]; norm_num
      rw [hre]; exact div_pos (by norm_num) (Complex.normSq_pos.mpr hz)
  have hsum : 0 < (Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) 1 1
      (Complex.I * ω)).re := by
    rw [sisoTransferFun_s4dLinDiag_imagAxis]; simp only [Pi.one_apply, mul_one, Complex.re_sum]
    exact Finset.sum_pos (fun n _ ↦ hre_pos n) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  intro h0; rw [h0, Complex.zero_re] at hsum; exact lt_irrefl 0 hsum

/-- Continuity of `butterworthTransferFun N_BW ωc (i ω)` along `i ℝ` for `ωc ≠ 0`. -/
theorem continuous_butterworthTransferFun_imagAxis (N_BW : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0) :
    Continuous (fun ω : ℝ ↦ butterworthTransferFun N_BW ωc (Complex.I * ω)) := by
  rw [show (fun ω : ℝ ↦ butterworthTransferFun N_BW ωc (Complex.I * ω)) =
      fun ω : ℝ ↦ ∏ k : Fin N_BW, ((ωc : ℂ) / (Complex.I * ω - butterworthPole N_BW ωc k)) from
      funext fun ω ↦ butterworthTransferFun_def N_BW ωc (Complex.I * ω)]
  exact continuous_finsetProd Finset.univ fun k _ ↦ continuous_const.div
    ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const)
    fun ω ↦ sub_ne_zero.mpr (imagAxis_ne_butterworthPole N_BW hωc ω k)

private lemma bw_mul_norm_sq_le (N_BW : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0) (G : ℂ → ℂ) (ω : ℝ) :
    ‖butterworthTransferFun N_BW ωc (Complex.I * ω) * G (Complex.I * ω)‖ ^ 2 ≤
      ‖G (Complex.I * ω)‖ ^ 2 := by
  rw [norm_mul, mul_pow]
  have hle := pow_le_pow_left₀ (norm_nonneg _)
    (norm_butterworthTransferFun_imagAxis_le_one N_BW hωc ω) 2
  rw [one_pow] at hle; exact mul_le_of_le_one_left (sq_nonneg _) hle

/-- Cascading an S4D-BW filter (`ωc ≠ 0`) preserves square-integrability along `i ℝ`. -/
theorem integrable_norm_sq_butterworth_mul (N_BW : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0)
    {G : ℂ → ℂ} (hG : Integrable (fun ω : ℝ ↦ ‖G (Complex.I * ω)‖ ^ 2)) :
    Integrable (fun ω : ℝ ↦
      ‖butterworthTransferFun N_BW ωc (Complex.I * ω) * G (Complex.I * ω)‖ ^ 2) := by
  have hbw : AEStronglyMeasurable
      (fun ω : ℝ ↦ ‖butterworthTransferFun N_BW ωc (Complex.I * ω)‖ ^ 2) volume :=
    ((continuous_butterworthTransferFun_imagAxis N_BW hωc).norm.pow 2).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun ω : ℝ ↦ ‖butterworthTransferFun N_BW ωc (Complex.I * ω) * G (Complex.I * ω)‖ ^ 2)
      volume :=
    (hbw.mul hG.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.mul_apply, norm_mul, mul_pow])
  refine hG.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact bw_mul_norm_sq_le N_BW hωc G ω

/-- **$H_2$ noise-sensitivity non-amplification**: S4D-BW filtering never increases
`freqH2NormSq`. -/
theorem freqH2NormSq_butterworth_mul_le (N_BW : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0)
    {G : ℂ → ℂ} (hG : Integrable (fun ω : ℝ ↦ ‖G (Complex.I * ω)‖ ^ 2)) :
    freqH2NormSq (fun s ↦ butterworthTransferFun N_BW ωc s * G s) ≤ freqH2NormSq G :=
  mul_le_mul_of_nonneg_left (integral_mono (integrable_norm_sq_butterworth_mul N_BW hωc hG) hG
    (bw_mul_norm_sq_le N_BW hωc G)) (by positivity)

/-- **Strict $H_2$ noise-sensitivity reduction**: an `N_BW ≥ 1` S4D-BW filter strictly reduces
`freqH2NormSq` whenever `G(iω)` is continuous, square-integrable, and nonzero at some `ω₀ ≠ 0`. -/
theorem freqH2NormSq_butterworth_mul_lt (N_BW : ℕ) (hBW : 1 ≤ N_BW) {ωc : ℝ} (hωc : ωc ≠ 0)
    {G : ℂ → ℂ} (hG_int : Integrable (fun ω : ℝ ↦ ‖G (Complex.I * ω)‖ ^ 2))
    (hG_cont : Continuous (fun ω : ℝ ↦ G (Complex.I * ω)))
    {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (hG₀ : G (Complex.I * ω₀) ≠ 0) :
    freqH2NormSq (fun s ↦ butterworthTransferFun N_BW ωc s * G s) < freqH2NormSq G := by
  let f : ℝ → ℝ := fun ω ↦ ‖G (Complex.I * ω)‖ ^ 2 -
    ‖butterworthTransferFun N_BW ωc (Complex.I * ω) * G (Complex.I * ω)‖ ^ 2
  have hf_int : Integrable f := hG_int.sub (integrable_norm_sq_butterworth_mul N_BW hωc hG_int)
  have hf_cont : Continuous f := (hG_cont.norm.pow 2).sub
    (((continuous_butterworthTransferFun_imagAxis N_BW hωc).mul hG_cont).norm.pow 2)
  have hf_pos : f ω₀ ≠ 0 := by
    dsimp only [f]
    rw [norm_mul, mul_pow, norm_sq_butterworthTransferFun_imagAxis N_BW hBW hωc ω₀]
    have hpow : 0 < (ω₀ / ωc) ^ (2 * N_BW) := by
      rw [mul_comm, pow_mul]; exact sq_pos_of_ne_zero (pow_ne_zero N_BW (div_ne_zero hω₀ hωc))
    have hbw : 1 / (1 + (ω₀ / ωc) ^ (2 * N_BW)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    exact sub_ne_zero.mpr
      (mul_lt_of_lt_one_left (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hG₀)) hbw).ne'
  have hint_pos := integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_int
    (fun ω ↦ sub_nonneg.mpr (bw_mul_norm_sq_le N_BW hωc G ω)) hf_pos
  have hint_sub := integral_sub hG_int (integrable_norm_sq_butterworth_mul N_BW hωc hG_int)
  rw [freqH2NormSq_def, freqH2NormSq_def]
  exact mul_lt_mul_of_pos_left (sub_pos.mp (hint_sub ▸ hint_pos)) (by positivity)

/-- Square-integrability of `rs4dCascadeTransferFun` along `i ℝ` when `ωc ≠ 0`. -/
theorem integrable_norm_sq_rs4dCascadeTransferFun_imagAxis (N_BW N_Lin : ℕ) {ωc : ℝ}
    (hωc : ωc ≠ 0) (bLin cLin : Fin N_Lin → ℂ) :
    Integrable (fun ω : ℝ ↦
      ‖rs4dCascadeTransferFun N_BW N_Lin ωc bLin cLin (Complex.I * ω)‖ ^ 2) := by
  simpa only [rs4dCascadeTransferFun_def] using integrable_norm_sq_butterworth_mul N_BW hωc
    (integrable_norm_sq_sisoTransferFun_s4dLinDiag_imagAxis N_Lin bLin cLin)

/-- Non-amplification of `freqH2NormSq` for `rs4dCascadeTransferFun` vs unfiltered S4D-Lin. -/
theorem freqH2NormSq_rs4dCascadeTransferFun_le (N_BW N_Lin : ℕ) {ωc : ℝ} (hωc : ωc ≠ 0)
    (bLin cLin : Fin N_Lin → ℂ) :
    freqH2NormSq (rs4dCascadeTransferFun N_BW N_Lin ωc bLin cLin) ≤
      freqH2NormSq (Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin) := by
  simpa only [rs4dCascadeTransferFun_def] using freqH2NormSq_butterworth_mul_le N_BW hωc
    (integrable_norm_sq_sisoTransferFun_s4dLinDiag_imagAxis N_Lin bLin cLin)

/-- **Strict $H_2$ noise-sensitivity reduction for rS4D** whenever the S4D-Lin response is
nonzero at some `ω₀ ≠ 0`. -/
theorem freqH2NormSq_rs4dCascadeTransferFun_lt (N_BW N_Lin : ℕ) (hBW : 1 ≤ N_BW)
    {ωc : ℝ} (hωc : ωc ≠ 0) (bLin cLin : Fin N_Lin → ℂ) {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0)
    (hLin : Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin
      (Complex.I * ω₀) ≠ 0) :
    freqH2NormSq (rs4dCascadeTransferFun N_BW N_Lin ωc bLin cLin) <
      freqH2NormSq (Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) bLin cLin) := by
  simpa only [rs4dCascadeTransferFun_def] using freqH2NormSq_butterworth_mul_lt N_BW hBW hωc
    (integrable_norm_sq_sisoTransferFun_s4dLinDiag_imagAxis N_Lin bLin cLin)
    (continuous_sisoTransferFun_s4dLinDiag_imagAxis N_Lin bLin cLin) hω₀ hLin

/-- Unconditional strict $H_2$ reduction for `1 ≤ N_BW`, `1 ≤ N_Lin`, `ωc ≠ 0`,
and `bLin = cLin = 1`. -/
theorem freqH2NormSq_rs4dCascadeTransferFun_ones_lt (N_BW N_Lin : ℕ) (hBW : 1 ≤ N_BW)
    (hLin : 1 ≤ N_Lin) {ωc : ℝ} (hωc : ωc ≠ 0) :
    freqH2NormSq (rs4dCascadeTransferFun N_BW N_Lin ωc 1 1) <
      freqH2NormSq (Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag N_Lin)) 1 1) :=
  freqH2NormSq_rs4dCascadeTransferFun_lt N_BW N_Lin hBW hωc 1 1 one_ne_zero
    (sisoTransferFun_s4dLinDiag_ones_imagAxis_ne_zero hLin 1)

end H2Norm

/-! ### 3. Feature Standardization, Location Normalization, and Mobile Sensor Inputs -/

section NormalizationAndFeatures

/-- Z-score standardization `(x - μ) / σ` for sensor measurements. -/
noncomputable def zscoreStandardize (μ σ x : ℝ) : ℝ := (x - μ) / σ
/-- Inverse z-score rescaling `σ * z + μ`. -/
noncomputable def zscoreDestandardize (μ σ z : ℝ) : ℝ := σ * z + μ

theorem zscoreStandardize_def (μ σ x : ℝ) : zscoreStandardize μ σ x = (x - μ) / σ := rfl
theorem zscoreDestandardize_def (μ σ z : ℝ) : zscoreDestandardize μ σ z = σ * z + μ := rfl

theorem zscoreDestandardize_zscoreStandardize (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    zscoreDestandardize μ σ (zscoreStandardize μ σ x) = x := by
  rw [zscoreDestandardize_def, zscoreStandardize_def, mul_div_cancel₀ _ hσ, sub_add_cancel]

theorem zscoreStandardize_zscoreDestandardize (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (z : ℝ) :
    zscoreStandardize μ σ (zscoreDestandardize μ σ z) = z := by
  rw [zscoreStandardize_def, zscoreDestandardize_def, add_sub_cancel_right,
    mul_div_cancel_left₀ _ hσ]

/-- Bundled equivalence `ℝ ≃ ℝ` for z-score standardization when `σ ≠ 0`. -/
noncomputable def zscoreEquiv (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) : ℝ ≃ ℝ where
  toFun := zscoreStandardize μ σ
  invFun := zscoreDestandardize μ σ
  left_inv := zscoreDestandardize_zscoreStandardize μ hσ
  right_inv := zscoreStandardize_zscoreDestandardize μ hσ

@[simp, grind =] theorem zscoreEquiv_apply (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    zscoreEquiv μ hσ x = zscoreStandardize μ σ x := rfl
@[simp, grind =] theorem zscoreEquiv_symm_apply (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (z : ℝ) :
    (zscoreEquiv μ hσ).symm z = zscoreDestandardize μ σ z := rfl

/-- Min-max `[0, 1]` normalization `(x - lo) / (hi - lo)` for spatial coordinates. -/
noncomputable def unitIntervalNormalize (lo hi x : ℝ) : ℝ := (x - lo) / (hi - lo)
/-- Inverse min-max rescaling `lo + (hi - lo) * u`. -/
noncomputable def unitIntervalDenormalize (lo hi u : ℝ) : ℝ := lo + (hi - lo) * u

theorem unitIntervalNormalize_def (lo hi x : ℝ) :
    unitIntervalNormalize lo hi x = (x - lo) / (hi - lo) := rfl
theorem unitIntervalDenormalize_def (lo hi u : ℝ) :
    unitIntervalDenormalize lo hi u = lo + (hi - lo) * u := rfl

theorem unitIntervalDenormalize_unitIntervalNormalize {lo hi : ℝ} (h : lo ≠ hi) (x : ℝ) :
    unitIntervalDenormalize lo hi (unitIntervalNormalize lo hi x) = x := by
  rw [unitIntervalDenormalize_def, unitIntervalNormalize_def,
    mul_div_cancel₀ _ (sub_ne_zero.mpr h.symm)]; ring

theorem unitIntervalNormalize_unitIntervalDenormalize {lo hi : ℝ} (h : lo ≠ hi) (u : ℝ) :
    unitIntervalNormalize lo hi (unitIntervalDenormalize lo hi u) = u := by
  rw [unitIntervalNormalize_def, unitIntervalDenormalize_def, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr h.symm)]

/-- Bundled equivalence `ℝ ≃ ℝ` for `[0, 1]` coordinate normalization when `lo ≠ hi`. -/
noncomputable def unitIntervalEquiv {lo hi : ℝ} (h : lo ≠ hi) : ℝ ≃ ℝ where
  toFun := unitIntervalNormalize lo hi
  invFun := unitIntervalDenormalize lo hi
  left_inv := unitIntervalDenormalize_unitIntervalNormalize h
  right_inv := unitIntervalNormalize_unitIntervalDenormalize h

@[simp, grind =] theorem unitIntervalEquiv_apply {lo hi : ℝ} (h : lo ≠ hi) (x : ℝ) :
    unitIntervalEquiv h x = unitIntervalNormalize lo hi x := rfl
@[simp, grind =] theorem unitIntervalEquiv_symm_apply {lo hi : ℝ} (h : lo ≠ hi) (u : ℝ) :
    (unitIntervalEquiv h).symm u = unitIntervalDenormalize lo hi u := rfl

/-- When `lo < hi`, `unitIntervalNormalize lo hi x ∈ [0, 1]` iff `x ∈ [lo, hi]`. -/
@[grind =] theorem unitIntervalNormalize_mem_Icc_iff {lo hi x : ℝ} (h : lo < hi) :
    unitIntervalNormalize lo hi x ∈ Set.Icc 0 1 ↔ x ∈ Set.Icc lo hi := by
  have hpos : 0 < hi - lo := sub_pos.mpr h
  simp only [unitIntervalNormalize_def, Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Coordinate normalization maps every point `q ∈ doubleGyreDomain` into `[0, 1] × [0, 1]`. -/
theorem unitIntervalNormalize_doubleGyreDomain {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ doubleGyreDomain) :
    unitIntervalNormalize 0 2 (q 0) ∈ Set.Icc 0 1 ∧
      unitIntervalNormalize 0 1 (q 1) ∈ Set.Icc 0 1 := by
  rw [mem_doubleGyreDomain_iff] at hq
  exact ⟨(unitIntervalNormalize_mem_Icc_iff (by norm_num)).mpr ⟨hq.1, hq.2.1⟩,
    (unitIntervalNormalize_mem_Icc_iff zero_lt_one).mpr ⟨hq.2.2.1, hq.2.2.2⟩⟩

/-- Trajectory-independent 3-feature mobile sensor observation vector at discrete step `k`:
`![field (tSeq k) (γ k), γ k 0, γ k 1]`. -/
def mobileSensorFeature (field : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℕ → EuclideanSpace ℝ (Fin 2)) (tSeq : ℕ → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  ![field (tSeq k) (γ k), γ k 0, γ k 1]

theorem mobileSensorFeature_def (field : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℕ → EuclideanSpace ℝ (Fin 2)) (tSeq : ℕ → ℝ) (k : ℕ) :
    mobileSensorFeature field γ tSeq k = ![field (tSeq k) (γ k), γ k 0, γ k 1] := rfl
@[simp, grind =] theorem mobileSensorFeature_zero (field : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℕ → EuclideanSpace ℝ (Fin 2)) (tSeq : ℕ → ℝ) (k : ℕ) :
    mobileSensorFeature field γ tSeq k 0 = field (tSeq k) (γ k) := rfl
@[simp, grind =] theorem mobileSensorFeature_one (field : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℕ → EuclideanSpace ℝ (Fin 2)) (tSeq : ℕ → ℝ) (k : ℕ) :
    mobileSensorFeature field γ tSeq k 1 = γ k 0 := rfl
@[simp, grind =] theorem mobileSensorFeature_two (field : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℕ → EuclideanSpace ℝ (Fin 2)) (tSeq : ℕ → ℝ) (k : ℕ) :
    mobileSensorFeature field γ tSeq k 2 = γ k 1 := rfl

/-- Normalized 3-feature mobile sensor observation vector (standardized measurement + `[0, 1]`
normalized coordinates). -/
noncomputable def normalizedMobileSensorFeature (μ σ xLo xHi yLo yHi : ℝ)
    (field : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℕ → EuclideanSpace ℝ (Fin 2)) (tSeq : ℕ → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  ![zscoreStandardize μ σ (field (tSeq k) (γ k)),
    unitIntervalNormalize xLo xHi (γ k 0), unitIntervalNormalize yLo yHi (γ k 1)]

theorem normalizedMobileSensorFeature_def (μ σ xLo xHi yLo yHi : ℝ)
    (field : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (γ : ℕ → EuclideanSpace ℝ (Fin 2)) (tSeq : ℕ → ℝ) (k : ℕ) :
    normalizedMobileSensorFeature μ σ xLo xHi yLo yHi field γ tSeq k =
      ![zscoreStandardize μ σ (field (tSeq k) (γ k)),
        unitIntervalNormalize xLo xHi (γ k 0), unitIntervalNormalize yLo yHi (γ k 1)] := rfl

/-- Pointwise trajectory agreement implies identical mobile sensor feature vectors. -/
theorem mobileSensorFeature_congr_at (field : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    {γ₁ γ₂ : ℕ → EuclideanSpace ℝ (Fin 2)} (tSeq : ℕ → ℝ) {k : ℕ} (h : γ₁ k = γ₂ k) :
    mobileSensorFeature field γ₁ tSeq k = mobileSensorFeature field γ₂ tSeq k := by
  simp only [mobileSensorFeature_def, h]

end NormalizationAndFeatures

/-! ### 4. SHRED-rS4D Architecture, Recurrent Equivalence, Causality, and Disturbance Bounds -/

section Architecture

/-- Authentic SHRED-rS4D mobile sensing architecture combining a discrete `S4DLayer` Butterworth
low-pass pre-filter (`bwLayer : S4DLayer inDim bwDim`), a discrete `S4DLayer` memorization block
(`linLayer : S4DLayer inDim linDim`), a position-wise linear mixing layer (`mixLayer`), and a
shallow neural network decoder (`decoderChain`). -/
@[ext]
structure SHREDRS4DArchitecture (inDim hiddenDim stateDim bwDim linDim : ℕ) where
  /-- Discrete S4D-BW low-pass pre-filtering layer with state dimension `bwDim`. -/
  bwLayer : S4DLayer inDim bwDim
  /-- Discrete S4D-Lin memorization layer with state dimension `linDim`. -/
  linLayer : S4DLayer inDim linDim
  /-- Position-wise linear mixing layer mapping recurrent feature outputs to `ℝ^hiddenDim`. -/
  mixLayer : NeuralNetwork.AffineLayer inDim hiddenDim
  /-- Shallow feedforward decoder chain mapping latent features `ℝ^hiddenDim` to `ℝ^stateDim`. -/
  decoderChain : NeuralNetwork.ANNChain hiddenDim stateDim

namespace SHREDRS4DArchitecture

section Core
variable {inDim hiddenDim stateDim bwDim linDim : ℕ}
  (arch : SHREDRS4DArchitecture inDim hiddenDim stateDim bwDim linDim)

/-- Bundled `NeuralNetwork.ANN` decoder of a `SHREDRS4DArchitecture`. -/
def decoder : NeuralNetwork.ANN := ⟨hiddenDim, stateDim, arch.decoderChain⟩
theorem decoder_def : arch.decoder = ⟨hiddenDim, stateDim, arch.decoderChain⟩ := rfl
@[simp, grind =] theorem decoder_inDim : arch.decoder.inDim = hiddenDim := rfl
@[simp, grind =] theorem decoder_outDim : arch.decoder.outDim = stateDim := rfl
@[simp, grind =] theorem decoder_realize (act : ℝ → ℝ) (x : Fin hiddenDim → ℝ) :
    arch.decoder.realize act x = arch.decoderChain.realize act x := rfl

/-- Effective cascaded rS4D convolution kernel `causalSeqConv (linLayer.kernel h)
(bwLayer.kernel h)`. -/
def effectiveKernel (h : Fin inDim) : ℕ → ℝ :=
  causalSeqConv (arch.linLayer.kernel h) (arch.bwLayer.kernel h)
theorem effectiveKernel_def (h : Fin inDim) :
    arch.effectiveKernel h = causalSeqConv (arch.linLayer.kernel h) (arch.bwLayer.kernel h) := rfl
@[simp, grind =] theorem effectiveKernel_apply (h : Fin inDim) (k : ℕ) :
    arch.effectiveKernel h k = causalSeqConv (arch.linLayer.kernel h) (arch.bwLayer.kernel h) k :=
  rfl
theorem effectiveKernel_zero (h : Fin inDim) :
    arch.effectiveKernel h 0 = arch.linLayer.kernel h 0 * arch.bwLayer.kernel h 0 := by
  rw [effectiveKernel_apply, causalSeqConv_zero]

/-- Causal rS4D latent representation at step `t` via `bwLayer`, `linLayer`, and `mixLayer`. -/
def encodeStep (u : ℕ → Fin inDim → ℝ) (t : ℕ) : Fin hiddenDim → ℝ :=
  arch.mixLayer.eval fun h ↦ arch.linLayer.applyFeature (arch.bwLayer.applyFeature u) t h

theorem encodeStep_def (u : ℕ → Fin inDim → ℝ) (t : ℕ) :
    arch.encodeStep u t =
      arch.mixLayer.eval fun h ↦ arch.linLayer.applyFeature (arch.bwLayer.applyFeature u) t h :=
  rfl

/-- Associative equivalence between two-stage `S4DLayer` filtering and `effectiveKernel`
convolution. -/
theorem encodeStep_eq_effectiveKernel (u : ℕ → Fin inDim → ℝ) (t : ℕ) :
    arch.encodeStep u t =
      arch.mixLayer.eval fun h ↦ causalSeqConv (arch.effectiveKernel h) (fun k ↦ u k h) t := by
  rw [encodeStep_def]; congr 1; ext h
  rw [S4DLayer.applyFeature_apply,
    show (fun k ↦ arch.bwLayer.applyFeature u k h) =
      causalSeqConv (arch.bwLayer.kernel h) (fun k ↦ u k h) from rfl]
  exact causalSeqConv_assoc (arch.linLayer.kernel h) (arch.bwLayer.kernel h) (fun k ↦ u k h) t

/-- **Recurrent rollout equivalence**: `encodeStep u t` equals cascading the state-space
recurrences (`Matrix.controlTrajectory`) of `bwLayer` and `linLayer` followed by `mixLayer`. -/
theorem encodeStep_eq_recurrent (u : ℕ → Fin inDim → ℝ) (t : ℕ) :
    arch.encodeStep u t = arch.mixLayer.eval fun h ↦
      (arch.linLayer.recurrentOutput
        (fun k h' ↦ (arch.bwLayer.recurrentOutput u k h').re) t h).re := by
  rw [encodeStep_def]
  congr 1
  ext h
  rw [S4DLayer.recurrentOutput_re_eq_applyFeature]
  congr 1
  funext k h'
  exact (arch.bwLayer.recurrentOutput_re_eq_applyFeature u k h').symm

/-- Full SHRED-rS4D reconstructed high-dimensional state at step `t`. -/
def predictState (act : ℝ → ℝ) (u : ℕ → Fin inDim → ℝ) (t : ℕ) : Fin stateDim → ℝ :=
  arch.decoder.realize act (arch.encodeStep u t)

theorem predictState_def (act : ℝ → ℝ) (u : ℕ → Fin inDim → ℝ) (t : ℕ) :
    arch.predictState act u t = arch.decoder.realize act (arch.encodeStep u t) := rfl

/-- **Strict temporal causality of `predictState`**: agreeing on steps `0..t` guarantees equal
reconstructed states at step `t`. -/
theorem predictState_causal (act : ℝ → ℝ) {u₁ u₂ : ℕ → Fin inDim → ℝ} {t : ℕ}
    (hu : ∀ k ≤ t, u₁ k = u₂ k) : arch.predictState act u₁ t = arch.predictState act u₂ t := by
  rw [predictState_def, predictState_def, encodeStep_eq_effectiveKernel,
    encodeStep_eq_effectiveKernel]
  have henc : (fun h ↦ causalSeqConv (arch.effectiveKernel h) (fun k ↦ u₁ k h) t) =
      fun h ↦ causalSeqConv (arch.effectiveKernel h) (fun k ↦ u₂ k h) t := by
    ext h; exact causalSeqConv_causal (arch.effectiveKernel h) fun k hk ↦ congrFun (hu k hk) h
  rw [henc]

end Core

/-- Construct a `SHREDRS4DArchitecture` from a dimension-compatible `NeuralNetwork.ANN`. -/
def ofANN {inDim hiddenDim stateDim bwDim linDim : ℕ}
    (bwLayer : S4DLayer inDim bwDim) (linLayer : S4DLayer inDim linDim)
    (mixLayer : NeuralNetwork.AffineLayer inDim hiddenDim) (decoder : NeuralNetwork.ANN)
    (hin : decoder.inDim = hiddenDim) (hout : decoder.outDim = stateDim) :
    SHREDRS4DArchitecture inDim hiddenDim stateDim bwDim linDim :=
  ⟨bwLayer, linLayer, mixLayer, decoder.chain.cast hin hout⟩

/-- **Strict temporal causality on mobile sensor trajectories**: trajectories coinciding on `0..t`
produce identical reconstructed states at step `t`. -/
theorem predictState_mobileSensor_causal {hiddenDim stateDim bwDim linDim : ℕ}
    (arch : SHREDRS4DArchitecture 3 hiddenDim stateDim bwDim linDim) (act : ℝ → ℝ)
    (field : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    {γ₁ γ₂ : ℕ → EuclideanSpace ℝ (Fin 2)} (tSeq : ℕ → ℝ) {t : ℕ}
    (hγ : ∀ k ≤ t, γ₁ k = γ₂ k) :
    arch.predictState act (mobileSensorFeature field γ₁ tSeq) t =
      arch.predictState act (mobileSensorFeature field γ₂ tSeq) t :=
  arch.predictState_causal act fun k hk ↦ mobileSensorFeature_congr_at field tSeq (hγ k hk)

end SHREDRS4DArchitecture

end Architecture

section DisturbanceBounds

/-- Maximum `ℓ¹` row sum `max_i ∑_j |W_{ij}|` of an `AffineLayer`. -/
noncomputable def affineLipConst {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin m, ‖L.weight i j‖₊

theorem affineLipConst_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    affineLipConst L = Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin m, ‖L.weight i j‖₊ := rfl

/-- Every `AffineLayer.eval` is `affineLipConst L`-Lipschitz in the `ℓ^∞` coordinate norm. -/
theorem lipschitzWith_affineLayer_eval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    LipschitzWith (affineLipConst L) L.eval := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.AffineLayer.eval_apply]
  have hdiff : (L.weight.mulVec x i + L.bias i) - (L.weight.mulVec y i + L.bias i) =
      ∑ j : Fin m, L.weight i j * (x j - y j) := by
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]; ring
  rw [Real.norm_eq_abs, hdiff]
  have hsum : |∑ j : Fin m, L.weight i j * (x j - y j)| ≤
      (∑ j : Fin m, |L.weight i j|) * ‖x - y‖ := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (abs_nonneg _))
  have hrow : ∑ j : Fin m, |L.weight i j| ≤ (affineLipConst L : ℝ) := by
    have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun i' : Fin n ↦ ∑ j : Fin m, ‖L.weight i' j‖₊) (Finset.mem_univ i))
    simpa only [affineLipConst_def, NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hcoe
  exact hsum.trans (mul_le_mul_of_nonneg_right hrow (norm_nonneg _))

/-- Coordinatewise activation `multidimAct act` inherits the scalar Lipschitz constant `Kact`. -/
theorem lipschitzWith_multidimAct {act : ℝ → ℝ} {Kact : ℝ≥0} (hact : LipschitzWith Kact act)
    {d : ℕ} : LipschitzWith Kact (NeuralNetwork.multidimAct act (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; rw [Pi.sub_apply, NeuralNetwork.multidimAct_apply, NeuralNetwork.multidimAct_apply]
  have hi : |act (x i) - act (y i)| ≤ (Kact : ℝ) * |x i - y i| := by
    simpa [Real.dist_eq] using hact.dist_le_mul (x i) (y i)
  exact hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) Kact.coe_nonneg)

/-- Product Lipschitz constant bound for an `ANNChain` with `Kact`-Lipschitz activation. -/
noncomputable def annChainLipConst (Kact : ℝ≥0) :
    {m n : ℕ} → NeuralNetwork.ANNChain m n → ℝ≥0
  | _, _, .single L => affineLipConst L
  | _, _, .cons head tail => annChainLipConst Kact tail * (Kact * affineLipConst head)

/-- Every `ANNChain.realize act` is `annChainLipConst Kact c`-Lipschitz. -/
theorem lipschitzWith_annChain_realize {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {act : ℝ → ℝ} {Kact : ℝ≥0} (hact : LipschitzWith Kact act) :
    LipschitzWith (annChainLipConst Kact c) (c.realize act) := by
  induction c with
  | single L => exact lipschitzWith_affineLayer_eval L
  | cons head tail ih =>
    change LipschitzWith _ (tail.realize act ∘ NeuralNetwork.multidimAct act ∘ head.eval)
    exact ih.comp ((lipschitzWith_multidimAct hact).comp (lipschitzWith_affineLayer_eval head))

/-- Product Lipschitz constant bound for a bundled `NeuralNetwork.ANN`. -/
noncomputable def annLipConst (Kact : ℝ≥0) (Φ : NeuralNetwork.ANN) : ℝ≥0 :=
  annChainLipConst Kact Φ.chain

theorem annLipConst_def (Kact : ℝ≥0) (Φ : NeuralNetwork.ANN) :
    annLipConst Kact Φ = annChainLipConst Kact Φ.chain := rfl

/-- Every `ANN.realize act` is `annLipConst Kact Φ`-Lipschitz. -/
theorem lipschitzWith_ann_realize (Φ : NeuralNetwork.ANN) {act : ℝ → ℝ} {Kact : ℝ≥0}
    (hact : LipschitzWith Kact act) : LipschitzWith (annLipConst Kact Φ) (Φ.realize act) :=
  lipschitzWith_annChain_realize Φ.chain hact

/-- Hyperbolic tangent `Real.tanh` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  have hdiff : Differentiable ℝ Real.tanh := by
    rw [heq]
    exact Real.differentiable_sinh.div Real.differentiable_cosh fun x ↦ (Real.cosh_pos x).ne'
  refine lipschitzWith_of_nnNorm_deriv_le hdiff fun x ↦ ?_
  have hd : HasDerivAt Real.tanh ((Real.cosh x ^ 2)⁻¹) x := by
    have hquot := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    rw [heq]; refine hquot.congr_deriv ?_
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq x, one_div]
  rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one,
    Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by nlinarith [Real.cosh_sq_sub_sinh_sq x, sq_nonneg (Real.sinh x)])

namespace SHREDRS4DArchitecture

variable {inDim hiddenDim stateDim bwDim linDim : ℕ}
  (arch : SHREDRS4DArchitecture inDim hiddenDim stateDim bwDim linDim)

/-- Worst-case lag-0 impulse gain `max_h |linLayer.kernel h 0 * bwLayer.kernel h 0|` of the
rS4D cascade. -/
noncomputable def lagZeroGain : ℝ≥0 :=
  Finset.univ.sup fun h : Fin inDim ↦ ‖arch.linLayer.kernel h 0 * arch.bwLayer.kernel h 0‖₊

theorem lagZeroGain_def :
    arch.lagZeroGain = Finset.univ.sup fun h : Fin inDim ↦
      ‖arch.linLayer.kernel h 0 * arch.bwLayer.kernel h 0‖₊ := rfl

/-- Exact latent perturbation induced by a single-step disturbance `δ` at step `t`. -/
theorem encodeStep_disturb_sub {u u' : ℕ → Fin inDim → ℝ} {t : ℕ} (δ : Fin inDim → ℝ)
    (hprev : ∀ k < t, u' k = u k) (hlast : u' t = u t + δ) :
    arch.encodeStep u' t - arch.encodeStep u t =
      arch.mixLayer.weight.mulVec fun h ↦
        arch.linLayer.kernel h 0 * arch.bwLayer.kernel h 0 * δ h := by
  rw [encodeStep_eq_effectiveKernel, encodeStep_eq_effectiveKernel]
  ext i
  rw [Pi.sub_apply, NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.AffineLayer.eval_apply,
    add_sub_add_right_eq_sub, ← Pi.sub_apply, ← Matrix.mulVec_sub]
  congr 1; ext h
  rw [Pi.sub_apply, ← causalSeqConv_sub_right, causalSeqConv_apply]
  have hterm : ∀ j ∈ Finset.range (t + 1),
      arch.effectiveKernel h j * ((fun k ↦ u' k h) - fun k ↦ u k h) (t - j) =
        if j = 0 then arch.linLayer.kernel h 0 * arch.bwLayer.kernel h 0 * δ h else 0 :=
    fun j hj ↦ by
      have hjt : j < t + 1 := Finset.mem_range.mp hj
      by_cases hj0 : j = 0
      · subst hj0; simp [hlast]
      · simp [hj0, hprev (t - j) (Nat.sub_lt_self (Nat.pos_of_ne_zero hj0) (by omega))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp

/-- Bound on latent-state perturbation induced by a single-step disturbance `δ` at step `t`. -/
theorem norm_encodeStep_disturb_sub_le {u u' : ℕ → Fin inDim → ℝ} {t : ℕ} (δ : Fin inDim → ℝ)
    (hprev : ∀ k < t, u' k = u k) (hlast : u' t = u t + δ) :
    ‖arch.encodeStep u' t - arch.encodeStep u t‖ ≤
      (affineLipConst arch.mixLayer : ℝ) * (arch.lagZeroGain : ℝ) * ‖δ‖ := by
  have hlin : arch.encodeStep u' t - arch.encodeStep u t =
      arch.mixLayer.eval (fun h ↦ arch.linLayer.kernel h 0 * arch.bwLayer.kernel h 0 * δ h) -
        arch.mixLayer.eval 0 := by
    rw [encodeStep_disturb_sub arch δ hprev hlast]; ext i
    simp [NeuralNetwork.AffineLayer.eval_apply]
  have hlip := (lipschitzWith_affineLayer_eval arch.mixLayer).dist_le_mul
    (fun h ↦ arch.linLayer.kernel h 0 * arch.bwLayer.kernel h 0 * δ h) 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero, ← hlin] at hlip
  have hgain : ‖fun h ↦ arch.linLayer.kernel h 0 * arch.bwLayer.kernel h 0 * δ h‖ ≤
      (arch.lagZeroGain : ℝ) * ‖δ‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro h; rw [Real.norm_eq_abs, abs_mul]
    have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup
      (f := fun h' : Fin inDim ↦ ‖arch.linLayer.kernel h' 0 * arch.bwLayer.kernel h' 0‖₊)
      (Finset.mem_univ h))
    have hk : |arch.linLayer.kernel h 0 * arch.bwLayer.kernel h 0| ≤ (arch.lagZeroGain : ℝ) := by
      simpa only [lagZeroGain_def, coe_nnNorm, Real.norm_eq_abs] using hcoe
    exact mul_le_mul hk (norm_le_pi_norm δ h) (abs_nonneg _) arch.lagZeroGain.coe_nonneg
  calc ‖arch.encodeStep u' t - arch.encodeStep u t‖
      ≤ (affineLipConst arch.mixLayer : ℝ) *
          ‖fun h ↦ arch.linLayer.kernel h 0 * arch.bwLayer.kernel h 0 * δ h‖ := hlip
    _ ≤ (affineLipConst arch.mixLayer : ℝ) * ((arch.lagZeroGain : ℝ) * ‖δ‖) :=
        mul_le_mul_of_nonneg_left hgain (affineLipConst arch.mixLayer).coe_nonneg
    _ = (affineLipConst arch.mixLayer : ℝ) * (arch.lagZeroGain : ℝ) * ‖δ‖ := by ring

/-- **Single-step disturbance response bound**: for any `Kact`-Lipschitz activation `act`,
corrupting step `t` by `δ` perturbs `predictState` by at most
`annLipConst Kact arch.decoder * affineLipConst arch.mixLayer * lagZeroGain arch * ‖δ‖`. -/
theorem norm_predictState_disturb_sub_le {act : ℝ → ℝ} {Kact : ℝ≥0}
    (hact : LipschitzWith Kact act) {u u' : ℕ → Fin inDim → ℝ} {t : ℕ} (δ : Fin inDim → ℝ)
    (hprev : ∀ k < t, u' k = u k) (hlast : u' t = u t + δ) :
    ‖arch.predictState act u' t - arch.predictState act u t‖ ≤
      (annLipConst Kact arch.decoder : ℝ) * (affineLipConst arch.mixLayer : ℝ) *
        (arch.lagZeroGain : ℝ) * ‖δ‖ := by
  have hdec : dist (arch.predictState act u' t) (arch.predictState act u t) ≤
      (annLipConst Kact arch.decoder : ℝ) * dist (arch.encodeStep u' t) (arch.encodeStep u t) :=
    (lipschitzWith_ann_realize arch.decoder hact).dist_le_mul _ _
  rw [dist_eq_norm, dist_eq_norm] at hdec
  have henc := arch.norm_encodeStep_disturb_sub_le δ hprev hlast
  calc ‖arch.predictState act u' t - arch.predictState act u t‖
      ≤ (annLipConst Kact arch.decoder : ℝ) * ‖arch.encodeStep u' t - arch.encodeStep u t‖ := hdec
    _ ≤ (annLipConst Kact arch.decoder : ℝ) *
          ((affineLipConst arch.mixLayer : ℝ) * (arch.lagZeroGain : ℝ) * ‖δ‖) :=
        mul_le_mul_of_nonneg_left henc (annLipConst Kact arch.decoder).coe_nonneg
    _ = (annLipConst Kact arch.decoder : ℝ) * (affineLipConst arch.mixLayer : ℝ) *
          (arch.lagZeroGain : ℝ) * ‖δ‖ := by ring

/-- Single-step disturbance response bound specialized to ReLU decoder activation. -/
theorem norm_predictState_relu_disturb_sub_le {u u' : ℕ → Fin inDim → ℝ} {t : ℕ}
    (δ : Fin inDim → ℝ) (hprev : ∀ k < t, u' k = u k) (hlast : u' t = u t + δ) :
    ‖arch.predictState NeuralNetwork.relu u' t - arch.predictState NeuralNetwork.relu u t‖ ≤
      (annLipConst 1 arch.decoder : ℝ) * (affineLipConst arch.mixLayer : ℝ) *
        (arch.lagZeroGain : ℝ) * ‖δ‖ :=
  arch.norm_predictState_disturb_sub_le NeuralNetwork.lipschitzWith_relu δ hprev hlast

/-- Single-step disturbance response bound specialized to `Real.tanh` decoder activation. -/
theorem norm_predictState_tanh_disturb_sub_le {u u' : ℕ → Fin inDim → ℝ} {t : ℕ}
    (δ : Fin inDim → ℝ) (hprev : ∀ k < t, u' k = u k) (hlast : u' t = u t + δ) :
    ‖arch.predictState Real.tanh u' t - arch.predictState Real.tanh u t‖ ≤
      (annLipConst 1 arch.decoder : ℝ) * (affineLipConst arch.mixLayer : ℝ) *
        (arch.lagZeroGain : ℝ) * ‖δ‖ :=
  arch.norm_predictState_disturb_sub_le lipschitzWith_tanh δ hprev hlast

end SHREDRS4DArchitecture

end DisturbanceBounds

/-! ### 5. Warmup-Windowed Terminal MSE/RMSE Losses and Experimental Setups -/

section WarmupMSEBasic

variable {D : ℕ}

/-- Warmup-windowed terminal MSE over `[L - evalSteps, L)` in state dimension `D`. -/
noncomputable def warmupTailMSE (L evalSteps : ℕ) (pred target : ℕ → Fin D → ℝ) : ℝ :=
  (1 / ((evalSteps : ℝ) * (D : ℝ))) *
    ∑ k ∈ Finset.Ico (L - evalSteps) L, ∑ i : Fin D, (pred k i - target k i) ^ 2

theorem warmupTailMSE_def (L evalSteps : ℕ) (pred target : ℕ → Fin D → ℝ) :
    warmupTailMSE L evalSteps pred target = (1 / ((evalSteps : ℝ) * (D : ℝ))) *
      ∑ k ∈ Finset.Ico (L - evalSteps) L, ∑ i : Fin D, (pred k i - target k i) ^ 2 := rfl

/-- Warmup-windowed terminal RMSE `√(warmupTailMSE ...)`. -/
noncomputable def warmupTailRMSE (L evalSteps : ℕ) (pred target : ℕ → Fin D → ℝ) : ℝ :=
  Real.sqrt (warmupTailMSE L evalSteps pred target)

theorem warmupTailRMSE_def (L evalSteps : ℕ) (pred target : ℕ → Fin D → ℝ) :
    warmupTailRMSE L evalSteps pred target = Real.sqrt (warmupTailMSE L evalSteps pred target) :=
  rfl

/-- Nonnegativity of `warmupTailMSE`. -/
theorem warmupTailMSE_nonneg (L evalSteps : ℕ) (pred target : ℕ → Fin D → ℝ) :
    0 ≤ warmupTailMSE L evalSteps pred target :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `warmupTailRMSE`. -/
theorem warmupTailRMSE_nonneg (L evalSteps : ℕ) (pred target : ℕ → Fin D → ℝ) :
    0 ≤ warmupTailRMSE L evalSteps pred target := Real.sqrt_nonneg _

/-- Squaring `warmupTailRMSE` recovers `warmupTailMSE`. -/
theorem warmupTailRMSE_sq (L evalSteps : ℕ) (pred target : ℕ → Fin D → ℝ) :
    warmupTailRMSE L evalSteps pred target ^ 2 = warmupTailMSE L evalSteps pred target :=
  Real.sq_sqrt (warmupTailMSE_nonneg L evalSteps pred target)

/-- Warmup-period invariance: `warmupTailMSE` depends only on `[L - evalSteps, L)`. -/
theorem warmupTailMSE_congr_tail (L evalSteps : ℕ) {pred₁ pred₂ target : ℕ → Fin D → ℝ}
    (h : ∀ k ∈ Finset.Ico (L - evalSteps) L, pred₁ k = pred₂ k) :
    warmupTailMSE L evalSteps pred₁ target = warmupTailMSE L evalSteps pred₂ target := by
  rw [warmupTailMSE_def, warmupTailMSE_def]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k hk]

/-- Single-step evaluation (`evalSteps = 1`, `1 ≤ L`) reduces `warmupTailMSE` to step `L - 1`. -/
theorem warmupTailMSE_one {L : ℕ} (hL : 1 ≤ L) (pred target : ℕ → Fin D → ℝ) :
    warmupTailMSE L 1 pred target =
      (1 / (D : ℝ)) * ∑ i : Fin D, (pred (L - 1) i - target (L - 1) i) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [warmupTailMSE_def, show m + 1 - 1 = m by omega, Nat.Ico_succ_singleton, Finset.sum_singleton]
  simp

private lemma sum_sq_sub_le_card_mul_sq {D : ℕ} {x y : Fin D → ℝ} {ε : ℝ} (h : ‖x - y‖ ≤ ε) :
    ∑ i : Fin D, (x i - y i) ^ 2 ≤ (D : ℝ) * ε ^ 2 := by
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [← sq_abs]
  have hab : |x i - y i| ≤ ε := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (x - y) i).trans h
  exact pow_le_pow_left₀ (abs_nonneg _) hab 2

end WarmupMSEBasic

section WarmupMSENeZero

variable {D : ℕ} [NeZero D]

/-- For `0 < evalSteps`, `warmupTailMSE` vanishes iff `pred` equals `target` on
`[L - evalSteps, L)`. -/
theorem warmupTailMSE_eq_zero_iff {L evalSteps : ℕ} (he : 0 < evalSteps)
    (pred target : ℕ → Fin D → ℝ) :
    warmupTailMSE L evalSteps pred target = 0 ↔
      ∀ k ∈ Finset.Ico (L - evalSteps) L, pred k = target k := by
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have heR : 0 < (evalSteps : ℝ) := Nat.cast_pos.mpr he
  have hcoef : (1 / ((evalSteps : ℝ) * (D : ℝ))) ≠ 0 := by positivity
  rw [warmupTailMSE_def, mul_eq_zero, or_iff_right hcoef,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  refine forall₂_congr fun k _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
    fun hk i _ ↦ by rw [hk, sub_self, sq_eq_zero_iff]⟩

/-- Uniform error bound: `‖pred k - target k‖ ≤ ε` on `[L - evalSteps, L)` implies
`warmupTailMSE ≤ ε^2`. -/
theorem warmupTailMSE_le_sq_of_bound {L evalSteps : ℕ} (he : 0 < evalSteps) (hL : evalSteps ≤ L)
    {pred target : ℕ → Fin D → ℝ} {ε : ℝ}
    (hb : ∀ k ∈ Finset.Ico (L - evalSteps) L, ‖pred k - target k‖ ≤ ε) :
    warmupTailMSE L evalSteps pred target ≤ ε ^ 2 := by
  have hD : (0 : ℝ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  have heR : (0 : ℝ) < evalSteps := Nat.cast_pos.mpr he
  rw [warmupTailMSE_def]
  have hsum : ∑ k ∈ Finset.Ico (L - evalSteps) L, ∑ i : Fin D, (pred k i - target k i) ^ 2 ≤
      ((evalSteps : ℝ) * (D : ℝ)) * ε ^ 2 :=
    (Finset.sum_le_sum fun k hk ↦ sum_sq_sub_le_card_mul_sq (hb k hk)).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico,
        show L - (L - evalSteps) = evalSteps by omega]; ring)
  calc (1 / ((evalSteps : ℝ) * (D : ℝ))) *
        ∑ k ∈ Finset.Ico (L - evalSteps) L, ∑ i : Fin D, (pred k i - target k i) ^ 2
      ≤ (1 / ((evalSteps : ℝ) * (D : ℝ))) * (((evalSteps : ℝ) * (D : ℝ)) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ε ^ 2 := by field_simp [heR.ne', hD.ne']

end WarmupMSENeZero

section WarmupMSEAndSetups

/-- Combined causality and disturbance bound on `warmupTailMSE` for final-step corruption. -/
theorem warmupTailMSE_disturb_le {inDim hiddenDim stateDim bwDim linDim : ℕ} [NeZero stateDim]
    (arch : SHREDRS4DArchitecture inDim hiddenDim stateDim bwDim linDim) {act : ℝ → ℝ}
    {Kact : ℝ≥0} (hact : LipschitzWith Kact act) {L evalSteps : ℕ} (he : 0 < evalSteps)
    (hL : evalSteps ≤ L) {u u' : ℕ → Fin inDim → ℝ} (δ : Fin inDim → ℝ)
    (hprev : ∀ k < L - 1, u' k = u k) (hlast : u' (L - 1) = u (L - 1) + δ) :
    warmupTailMSE L evalSteps (arch.predictState act u') (arch.predictState act u) ≤
      ((annLipConst Kact arch.decoder : ℝ) * (affineLipConst arch.mixLayer : ℝ) *
        (arch.lagZeroGain : ℝ) * ‖δ‖) ^ 2 / evalSteps := by
  have h1 : 1 ≤ L := le_trans he hL
  have hD : (0 : ℝ) < stateDim := Nat.cast_pos.mpr (NeZero.pos stateDim)
  have heR : (0 : ℝ) < evalSteps := Nat.cast_pos.mpr he
  have hmem : L - 1 ∈ Finset.Ico (L - evalSteps) L := by rw [Finset.mem_Ico]; omega
  have hzero : ∑ k ∈ (Finset.Ico (L - evalSteps) L).erase (L - 1),
      ∑ i : Fin stateDim, (arch.predictState act u' k i - arch.predictState act u k i) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hne : k ≠ L - 1 := (Finset.mem_erase.mp hk).1
      have hlt : k < L := (Finset.mem_Ico.mp (Finset.mem_erase.mp hk).2).2
      have hkl : k < L - 1 := by omega
      simp [arch.predictState_causal act fun j hj ↦ hprev j (lt_of_le_of_lt hj hkl)]
  have hsplit : ∑ k ∈ Finset.Ico (L - evalSteps) L,
      ∑ i : Fin stateDim, (arch.predictState act u' k i - arch.predictState act u k i) ^ 2 =
      ∑ i : Fin stateDim,
        (arch.predictState act u' (L - 1) i - arch.predictState act u (L - 1) i) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ hmem, hzero, add_zero]
  have hsum_last : ∑ i : Fin stateDim,
      (arch.predictState act u' (L - 1) i - arch.predictState act u (L - 1) i) ^ 2 ≤
      (stateDim : ℝ) * ((annLipConst Kact arch.decoder : ℝ) *
        (affineLipConst arch.mixLayer : ℝ) * (arch.lagZeroGain : ℝ) * ‖δ‖) ^ 2 :=
    sum_sq_sub_le_card_mul_sq (arch.norm_predictState_disturb_sub_le hact δ hprev hlast)
  rw [warmupTailMSE_def, hsplit]
  calc (1 / ((evalSteps : ℝ) * (stateDim : ℝ))) *
        ∑ i : Fin stateDim,
          (arch.predictState act u' (L - 1) i - arch.predictState act u (L - 1) i) ^ 2
      ≤ (1 / ((evalSteps : ℝ) * (stateDim : ℝ))) *
          ((stateDim : ℝ) * ((annLipConst Kact arch.decoder : ℝ) *
            (affineLipConst arch.mixLayer : ℝ) * (arch.lagZeroGain : ℝ) * ‖δ‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_last (by positivity)
    _ = ((annLipConst Kact arch.decoder : ℝ) * (affineLipConst arch.mixLayer : ℝ) *
          (arch.lagZeroGain : ℝ) * ‖δ‖) ^ 2 / evalSteps := by field_simp [heR.ne', hD.ne']

/-- Double-gyre vorticity grid width `201`. -/
def doubleGyreGridX : ℕ := 201
/-- Double-gyre vorticity grid height `101`. -/
def doubleGyreGridY : ℕ := 101
/-- Double-gyre total spatial grid points (`201 × 101 = 20301`). -/
def doubleGyreGridPoints : ℕ := doubleGyreGridX * doubleGyreGridY
/-- Double-gyre total trajectory duration `T = 4`. -/
noncomputable def doubleGyreDuration : ℝ := 4
/-- Double-gyre discrete sampling step `dt = 0.005`. -/
noncomputable def doubleGyreDt : ℝ := 1 / 200
/-- Double-gyre trajectory length `L = 800`. -/
def doubleGyreSteps : ℕ := 800
/-- Double-gyre second-half evaluation window `evalSteps = 400`. -/
def doubleGyreEvalSteps : ℕ := 400

theorem doubleGyreGridPoints_eq : doubleGyreGridPoints = 20301 := by
  norm_num [doubleGyreGridPoints, doubleGyreGridX, doubleGyreGridY]

/-- `NeZero` instance for `doubleGyreGridPoints`. -/
instance : NeZero doubleGyreGridPoints := ⟨by rw [doubleGyreGridPoints_eq]; decide⟩

/-- Consistency of double-gyre schedule (`800 * 0.005 = 4`) and second-half window. -/
theorem doubleGyreSchedule_consistent :
    (doubleGyreSteps : ℝ) * doubleGyreDt = doubleGyreDuration ∧
      2 * doubleGyreEvalSteps = doubleGyreSteps := by
  norm_num [doubleGyreSteps, doubleGyreDt, doubleGyreDuration, doubleGyreEvalSteps]

/-- Double-gyre second-half MSE loss over steps `[400, 800)` on `20301` grid points. -/
theorem warmupTailMSE_doubleGyre_eq (pred target : ℕ → Fin doubleGyreGridPoints → ℝ) :
    warmupTailMSE doubleGyreSteps doubleGyreEvalSteps pred target =
      (1 / (400 * 20301 : ℝ)) *
        ∑ k ∈ Finset.Ico 400 800,
          ∑ i : Fin doubleGyreGridPoints, (pred k i - target k i) ^ 2 := by
  rw [warmupTailMSE_def]; nth_rw 1 [doubleGyreGridPoints_eq]
  norm_num [doubleGyreSteps, doubleGyreEvalSteps]

/-- HYCOM sea surface temperature latitude grid size `134`. -/
def hycomLatGrid : ℕ := 134
/-- HYCOM sea surface temperature longitude grid size `300`. -/
def hycomLonGrid : ℕ := 300
/-- HYCOM total spatial grid points (`134 × 300 = 40200`). -/
def hycomGridPoints : ℕ := hycomLatGrid * hycomLonGrid
/-- HYCOM sensor trajectory length (`1000` days). -/
def hycomDays : ℕ := 1000
/-- HYCOM last-day evaluation window (`1` step). -/
def hycomEvalSteps : ℕ := 1

theorem hycomGridPoints_eq : hycomGridPoints = 40200 := by
  norm_num [hycomGridPoints, hycomLatGrid, hycomLonGrid]

/-- `NeZero` instance for `hycomGridPoints`. -/
instance : NeZero hycomGridPoints := ⟨by rw [hycomGridPoints_eq]; decide⟩

/-- HYCOM last-day MSE loss reduces `warmupTailMSE` to single-step MSE at day `999`. -/
theorem warmupTailMSE_hycom_eq (pred target : ℕ → Fin hycomGridPoints → ℝ) :
    warmupTailMSE hycomDays hycomEvalSteps pred target =
      (1 / 40200 : ℝ) * ∑ i : Fin hycomGridPoints, (pred 999 i - target 999 i) ^ 2 := by
  change warmupTailMSE hycomDays 1 pred target = _
  rw [warmupTailMSE_one (by norm_num [hycomDays])]; nth_rw 1 [hycomGridPoints_eq]
  norm_num [hycomDays]

/-- `NeZero` instance for `kolmogorovGridPoints`. -/
instance : NeZero kolmogorovGridPoints := ⟨by rw [kolmogorovGridPoints_eq]; decide⟩

/-- Positivity of `kolmogorovEvalSteps` derived from `kolmogorovEvalSteps_mul_dt`. -/
theorem kolmogorovEvalSteps_pos : 0 < kolmogorovEvalSteps := by
  by_contra h0
  have hzero : kolmogorovEvalSteps = 0 := Nat.eq_zero_of_not_pos h0
  have hmul := kolmogorovEvalSteps_mul_dt
  rw [hzero, Nat.cast_zero, zero_mul] at hmul; norm_num at hmul

/-- Kolmogorov flow terminal MSE specialization using the discretization from `KolmogorovFlow`. -/
theorem warmupTailMSE_kolmogorov_eq (pred target : ℕ → Fin kolmogorovGridPoints → ℝ) :
    warmupTailMSE kolmogorovSteps kolmogorovEvalSteps pred target =
      (1 / ((kolmogorovEvalSteps : ℝ) * 16384)) *
        ∑ k ∈ Finset.Ico (kolmogorovSteps - kolmogorovEvalSteps) kolmogorovSteps,
          ∑ i : Fin kolmogorovGridPoints, (pred k i - target k i) ^ 2 := by
  rw [warmupTailMSE_def]; nth_rw 1 [kolmogorovGridPoints_eq]; norm_num

/-- Simulated TNT detonation densities `[1000, 1250, 1500, 1650, 1700, 1750, 2000]`. -/
def detonationTNTDensities : List ℕ := [1000, 1250, 1500, 1650, 1700, 1750, 2000]
/-- Detonation wave simulation duration `T = 10⁻³`. -/
noncomputable def detonationDuration : ℝ := 1 / 1000
/-- Detonation wave simulation time step `dt = 10⁻⁶`. -/
noncomputable def detonationDt : ℝ := 1 / 1000000
/-- Detonation wave total simulation steps (`1000`). -/
def detonationTotalSteps : ℕ := 1000
/-- Detonation wave training horizon (`800` steps). -/
def detonationTrainHorizon : ℕ := 800
/-- Detonation wave mobile sensor path length (`500` steps). -/
def detonationPathSteps : ℕ := 500

/-- Consistency of detonation wave setup (`7` TNT densities, `1000 * 10⁻⁶ = 10⁻³`,
`500 ≤ 800 ≤ 1000`). -/
theorem detonationSetup_consistent :
    detonationTNTDensities.length = 7 ∧
      (detonationTotalSteps : ℝ) * detonationDt = detonationDuration ∧
      detonationPathSteps ≤ detonationTrainHorizon ∧
      detonationTrainHorizon ≤ detonationTotalSteps := by
  norm_num [detonationTNTDensities, detonationTotalSteps, detonationDt, detonationDuration,
    detonationPathSteps, detonationTrainHorizon]

end WarmupMSEAndSetups

/-! ### 6. End-to-End Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- **Joint intended-domain non-vacuity witness**: constructs a non-degenerate
`SHREDRS4DArchitecture 3 2 2 2 2` via `S4DLayer.butterworthBW` and `S4DLayer.s4dLin` with
depth-2 ReLU decoder `ℝ² → ℝ³ → ℝ²` (`decoder.HasPosDims`) driven by mobile sensor observations
from both incompressible double-gyre vorticity and laminar Kolmogorov Navier--Stokes flow,
verifying ZOH unit-disk stability, real Butterworth kernels, recurrent rollout equivalence, strict
$H_2$ noise-sensitivity reduction, temporal causality, and nonnegativity/warmup-invariance of
`warmupTailMSE`. -/
theorem exists_shred_rs4d_intended_domain_witness :
    ∃ (arch : SHREDRS4DArchitecture 3 2 2 2 2) (uDG uKol : ℕ → Fin 3 → ℝ)
      (targetDG : ℕ → Fin 2 → ℝ),
      (arch.decoder.HasPosDims ∧ arch.decoder.length = 2 ∧ arch.mixLayer.weight ≠ 0) ∧
      ((∀ f k, ‖arch.bwLayer.aBar f k‖ < 1) ∧
        (∀ f n, ‖arch.linLayer.aBar f n‖ < 1)) ∧
      (∀ t, arch.encodeStep uDG t = arch.mixLayer.eval fun h ↦
        (arch.linLayer.recurrentOutput (fun k h' ↦ (arch.bwLayer.recurrentOutput uDG k h').re)
          t h).re) ∧
      (freqH2NormSq (rs4dCascadeTransferFun 2 2 1 1 1) <
        freqH2NormSq (Matrix.sisoTransferFun (Matrix.diagonal (s4dLinDiag 2)) 1 1)) ∧
      (TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ
          (doubleGyreVelocity paperDoubleGyreParams 0) ∧
        IsClassicalKolmogorovFlow 1 1 1 (2 * Real.pi / 1) Set.univ
          (fun tx ↦ kolmogorovLaminarVelocity 1 1 1 tx.2) (fun _ ↦ 0) ∧
        uDG 0 0 ≠ 0 ∧ uKol 0 0 ≠ 0) ∧
      (∀ γ₁ γ₂ : ℕ → EuclideanSpace ℝ (Fin 2), ∀ t : ℕ, (∀ k ≤ t, γ₁ k = γ₂ k) →
        arch.predictState NeuralNetwork.relu
          (mobileSensorFeature (fun τ q ↦ doubleGyreVorticity paperDoubleGyreParams (q 0) (q 1) τ)
            γ₁ (fun k ↦ (k : ℝ) * doubleGyreDt)) t =
        arch.predictState NeuralNetwork.relu
          (mobileSensorFeature (fun τ q ↦ doubleGyreVorticity paperDoubleGyreParams (q 0) (q 1) τ)
            γ₂ (fun k ↦ (k : ℝ) * doubleGyreDt)) t) ∧
      (0 ≤ warmupTailMSE 800 400 (arch.predictState NeuralNetwork.relu uDG) targetDG ∧
        warmupTailMSE 800 400
          (fun k ↦ if k < 400 then 0 else arch.predictState NeuralNetwork.relu uDG k) targetDG =
          warmupTailMSE 800 400 (arch.predictState NeuralNetwork.relu uDG) targetDG) := by
  let mixL : NeuralNetwork.AffineLayer 3 2 :=
    ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else if i = 1 ∧ j = 2 then 1 else 0, 0⟩
  let decL₁ : NeuralNetwork.AffineLayer 2 3 :=
    ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else if i = 2 then 1 else 0, 0⟩
  let decL₂ : NeuralNetwork.AffineLayer 3 2 :=
    ⟨Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0, 0⟩
  let arch : SHREDRS4DArchitecture 3 2 2 2 2 :=
    { bwLayer := S4DLayer.butterworthBW 3 2 (fun _ ↦ 1 / 10) (fun _ ↦ 1)
      linLayer := S4DLayer.s4dLin 3 2 (fun _ ↦ 1 / 10) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      mixLayer := mixL
      decoderChain := NeuralNetwork.ANNChain.cons decL₁ (NeuralNetwork.ANNChain.single decL₂) }
  let γDG : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1 / 2, 1 / 2]
  let γKol : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    kolmogorovLaminarTrajectory 1 1 1 (WithLp.toLp 2 ![0, Real.pi / 4]) (kolmogorovSampleTime k)
  let uDG : ℕ → Fin 3 → ℝ := mobileSensorFeature
    (fun τ q ↦ doubleGyreVorticity paperDoubleGyreParams (q 0) (q 1) τ)
    γDG (fun k ↦ (k : ℝ) * doubleGyreDt)
  let uKol : ℕ → Fin 3 → ℝ := mobileSensorFeature
    (fun _ q ↦ kolmogorovLaminarVorticity 1 1 1 q) γKol kolmogorovSampleTime
  let targetDG : ℕ → Fin 2 → ℝ := fun k ↦ ![uDG k 0, uDG k 1]
  have hmix_ne : arch.mixLayer.weight ≠ 0 := by
    intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [arch, mixL] at h00
  have huDG0 : uDG 0 0 ≠ 0 := by
    have hval : uDG 0 0 = -(Real.pi ^ 2) := by
      simp only [uDG, mobileSensorFeature_zero, Nat.cast_zero, zero_mul, γDG,
        doubleGyreVorticity_def, doubleGyreF_def, doubleGyreFx_def, doubleGyreFxx_def]
      norm_num [paperDoubleGyreParams_A]
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
    rw [hval]; exact neg_ne_zero.mpr (pow_ne_zero 2 Real.pi_ne_zero)
  have huKol0 : uKol 0 0 ≠ 0 := by
    have hq1 : (WithLp.toLp 2 ![(0 : ℝ), Real.pi / 4]) 1 = Real.pi / 4 := rfl
    have hval : uKol 0 0 = -Real.cos (Real.pi / 4) := by
      simp [uKol, γKol, kolmogorovLaminarTrajectory_zero, hq1]
    rw [hval, Real.cos_pi_div_four]
    exact neg_ne_zero.mpr (div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) two_ne_zero)
  refine ⟨arch, uDG, uKol, targetDG, ⟨?_, rfl, hmix_ne⟩,
    ⟨fun _ k ↦ norm_zohPole_butterworthPole_lt_one (by norm_num) one_pos 2 k,
      fun _ n ↦ norm_zohPole_s4dLinDiag_lt_one (by norm_num) 2 n⟩,
    fun t ↦ arch.encodeStep_eq_recurrent uDG t,
    freqH2NormSq_rs4dCascadeTransferFun_ones_lt 2 2 (by omega) (by omega) one_ne_zero,
    ⟨isClassicalDivergenceFreeOn_doubleGyreVelocity paperDoubleGyreParams 0,
      isClassicalKolmogorovFlow_laminar one_ne_zero one_ne_zero, huDG0, huKol0⟩,
    fun γ₁ γ₂ t hγ ↦ arch.predictState_mobileSensor_causal NeuralNetwork.relu _ _ hγ,
    ⟨warmupTailMSE_nonneg 800 400 _ _, warmupTailMSE_congr_tail 800 400 fun k hk ↦ ?_⟩⟩
  · simp [SHREDRS4DArchitecture.decoder, arch]
  · have hk400 : ¬ k < 400 := by rw [Finset.mem_Ico] at hk; omega
    simp [hk400]

end JointWitness

end MobileSensing
