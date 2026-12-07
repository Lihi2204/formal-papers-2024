module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v2), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Diagonal
public import Papers.arxiv_2406_15945.Geometry

/-!
# Multi-Sector Intelligent Surface Self-Sensing: Controller Channel and DFT Codebook

This module formalizes the Section II.C active source controller channel, normalized
aperture-matched controller path gain, complex unit-modulus phase helpers, $M_{\mathrm{I}}$-point
discrete Fourier transform (DFT) codebook, lossless multi-sector diagonal phase-shift matrix
conservation law, periodic DFT radiated signal, and the Section II.C real-exponential DFT typo
counterexample.

## Main declarations

* `Papers.arxiv_2406_15945.norm_exp_I_mul_ofReal`, `norm_exp_neg_I_mul_ofReal`,
  `star_exp_I_mul_ofReal`, `star_exp_neg_I_mul_ofReal`, `exp_neg_I_mul_exp_I`:
  Unit-modulus and conjugation identities for imaginary-argument complex exponentials.
* `Papers.arxiv_2406_15945.controllerPathGain`, `norm_controllerPathGain_normalized`,
  `normalizedControllerPathGain`, `controllerPathGain_eq_normalized`, `controllerSteeringVec`,
  `controllerSteeringVec_eq_steeringVector`, `controllerChannel`: Active controller-to-sector-1
  channel.
* `Papers.arxiv_2406_15945.dftColumn`, `dftColumn_eq_steeringVector`, `dftColumn_mod`,
  `phaseShiftDiag`, `phaseShiftDiag_eq_smul_canonical`, `sum_phaseShiftDiag_conjTranspose_mul`,
  `radiatedSignal`, `periodicDftSignal`, `periodicDftSignal_mod`,
  `periodicDftSignal_eq_div_totalElements`, `conventional_sector_signal_eq_periodicDftSignal`,
  `sum_periodicDftSignal_norm_sq`, `realExpDftTypo_power_ne`:
  Periodic DFT codebook, lossless phase-shift conservation, and radiated signal power.

## Source correspondence

* Section II.C, `\label{eq_tran_signal2}`: controller channel, lossless phase-shift
  matrix, and periodic DFT codebook.

## Formalization Notes

* In Section II.C `\label{eq_tran_signal2}` (arXiv:2406.15945v2, line 220), the DFT column entry
  is printed without the imaginary unit $j$ as $\exp(-2\pi m q / M_{\mathrm{I}})$, whereas the
  standard unitary DFT phase $\exp(-j 2\pi m q / M_{\mathrm{I}})$ (`dftColumn`) is required for the
  immediately following total codebook power identity $\sum_{l, q} \|\mathbf{x}_{l, q}\|^2 =
  Q P^{\mathrm{tr}}$ (line 222, `sum_periodicDftSignal_norm_sq`); `realExpDftTypo_power_ne`
  verifies that the un-phased real exponential violates this conservation law at $L = 2$,
  $M_{\mathrm{I}} = 2$, $Q = 4$, $P^{\mathrm{tr}} = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2406_15945

open PaperLib
open scoped Matrix

/-! ### Section II.C: Controller Channel and Periodic DFT Codebook -/

/-- Unit modulus of the complex exponential $\exp(j x)$ for real phase $x$. -/
theorem norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- Unit modulus of the complex exponential $\exp(-j x)$ for real phase $x$. -/
theorem norm_exp_neg_I_mul_ofReal (x : ℝ) : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- Complex conjugation of $\exp(j x)$ yields $\exp(-j x)$ for real phase $x$. -/
theorem star_exp_I_mul_ofReal (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (x : ℂ))) = _
  rw [← Complex.exp_conj]; simp

/-- Complex conjugation of $\exp(-j x)$ yields $\exp(j x)$ for real phase $x$. -/
theorem star_exp_neg_I_mul_ofReal (x : ℝ) :
    star (Complex.exp (-Complex.I * (x : ℂ))) = Complex.exp (Complex.I * (x : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (-Complex.I * (x : ℂ))) = _
  rw [← Complex.exp_conj]; simp

/-- Cancellation identity $\exp(-j x) \exp(j x) = 1$ for real phase $x$. -/
theorem exp_neg_I_mul_exp_I (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have h : -Complex.I * (x : ℂ) + Complex.I * (x : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]

/-- Complex path gain $\alpha_{\mathrm{g}} = \sqrt{\frac{\lambda^2 G_{\mathrm{T}} G_{\mathrm{R}}}
{16 \pi^2 d_{\mathrm{CI}}^2}} \exp\left(\frac{j 2 d_{\mathrm{CI}} \pi}{\lambda}\right)$
of the line-of-sight channel from the active source controller to sector $1$. -/
noncomputable def controllerPathGain (lam G_T G_R d_CI : ℝ) : ℂ :=
  (Real.sqrt (lam ^ 2 * G_T * G_R / (16 * Real.pi ^ 2 * d_CI ^ 2)) : ℂ) *
    Complex.exp (Complex.I * (2 * d_CI * Real.pi / lam))

/-- Definitional expansion of `controllerPathGain`. -/
theorem controllerPathGain_def (lam G_T G_R d_CI : ℝ) :
    controllerPathGain lam G_T G_R d_CI =
      (Real.sqrt (lam ^ 2 * G_T * G_R / (16 * Real.pi ^ 2 * d_CI ^ 2)) : ℂ) *
        Complex.exp (Complex.I * (2 * d_CI * Real.pi / lam)) := rfl

/-- The magnitude of `controllerPathGain` equals the free-space Friis amplitude factor
$\sqrt{\frac{\lambda^2 G_{\mathrm{T}} G_{\mathrm{R}}}{16 \pi^2 d_{\mathrm{CI}}^2}}$. -/
theorem norm_controllerPathGain (lam G_T G_R d_CI : ℝ) :
    ‖controllerPathGain lam G_T G_R d_CI‖ =
      Real.sqrt (lam ^ 2 * G_T * G_R / (16 * Real.pi ^ 2 * d_CI ^ 2)) := by
  unfold controllerPathGain
  have h_phase : Complex.I * (2 * (d_CI : ℂ) * Real.pi / lam) =
      Complex.I * ((2 * d_CI * Real.pi / lam : ℝ) : ℂ) := by push_cast; ring
  rw [h_phase, norm_mul, norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- For $\lambda > 0$, $G_{\mathrm{T}} \ge 0$, $G_{\mathrm{R}} \ge 0$, and $d_{\mathrm{CI}} > 0$,
`‖controllerPathGain lam G_T G_R d_CI‖` simplifies to
$\frac{\lambda \sqrt{G_{\mathrm{T}} G_{\mathrm{R}}}}{4 \pi d_{\mathrm{CI}}}$. -/
theorem norm_controllerPathGain_eq (lam G_T G_R d_CI : ℝ)
    (hlam : 0 < lam) (hGT : 0 ≤ G_T) (hGR : 0 ≤ G_R) (hd : 0 < d_CI) :
    ‖controllerPathGain lam G_T G_R d_CI‖ =
      lam * Real.sqrt (G_T * G_R) / (4 * Real.pi * d_CI) := by
  rw [norm_controllerPathGain]
  have h_rhs_nn : 0 ≤ lam * Real.sqrt (G_T * G_R) / (4 * Real.pi * d_CI) := by positivity
  rw [← Real.sqrt_sq h_rhs_nn]
  congr 1
  have hd_ne : d_CI ≠ 0 := hd.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hd_ne, hpi_ne]
  rw [Real.sq_sqrt (mul_nonneg hGT hGR)]
  ring

/-- Normalized active source controller path gain $\alpha_{\mathrm{g}} = \sqrt{1 / M_{\mathrm{I}}}$
under aperture-matched controller directivity
$G_{\mathrm{T}} G_{\mathrm{R}} = \beta / M_{\mathrm{I}}$. -/
noncomputable def normalizedControllerPathGain (M_I : ℕ) : ℂ := (Real.sqrt (1 / (M_I : ℝ)) : ℂ)

/-- Definitional expansion of `normalizedControllerPathGain`. -/
theorem normalizedControllerPathGain_def (M_I : ℕ) :
    normalizedControllerPathGain M_I = (Real.sqrt (1 / (M_I : ℝ)) : ℂ) := rfl

/-- When $G_{\mathrm{T}} G_{\mathrm{R}} = \beta / M_{\mathrm{I}}$ ($\beta > 0$,
$M_{\mathrm{I}} > 0$) and $d_{\mathrm{CI}} = \frac{\lambda \sqrt{\beta}}{4\pi}$, the magnitude of
`controllerPathGain` equals
$\sqrt{1 / M_{\mathrm{I}}} = \|\mathrm{normalizedControllerPathGain}(M_{\mathrm{I}})\|$. -/
theorem norm_controllerPathGain_normalized (lam β G_T G_R d_CI : ℝ) (M_I : ℕ)
    (hlam : 0 < lam) (hβ : 0 < β) (hM : 0 < M_I) (hGT : 0 ≤ G_T) (hGR : 0 ≤ G_R)
    (hprod : G_T * G_R = β / (M_I : ℝ))
    (hd : d_CI = lam * Real.sqrt β / (4 * Real.pi)) :
    ‖controllerPathGain lam G_T G_R d_CI‖ = ‖normalizedControllerPathGain M_I‖ := by
  have hd_pos : 0 < d_CI := by rw [hd]; positivity
  rw [norm_controllerPathGain_eq lam G_T G_R d_CI hlam hGT hGR hd_pos, hprod, hd,
    normalizedControllerPathGain_def, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hβ.le]
  have hM_pos : (0 : ℝ) < (M_I : ℝ) := Nat.cast_pos.mpr hM
  have hβ_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  field_simp [hβ_ne, hlam_ne, hpi_ne]

/-- Exact complex equality `controllerPathGain = normalizedControllerPathGain` when the
controller-to-sector-1 distance is a positive integer multiple of the wavelength ($d_{\mathrm{CI}}
= k \lambda$, $k \ge 1$, giving $\exp(j 2 d_{\mathrm{CI}} \pi / \lambda) = 1$) and $G_{\mathrm{T}}
G_{\mathrm{R}} = (4\pi k)^2 / M_{\mathrm{I}}$. -/
theorem controllerPathGain_eq_normalized (lam G_T G_R d_CI : ℝ) (k M_I : ℕ)
    (hlam : 0 < lam) (hk : 1 ≤ k) (hM : 0 < M_I) (hGT : 0 ≤ G_T) (hGR : 0 ≤ G_R)
    (hprod : G_T * G_R = (4 * Real.pi * (k : ℝ)) ^ 2 / (M_I : ℝ))
    (hd : d_CI = (k : ℝ) * lam) :
    controllerPathGain lam G_T G_R d_CI = normalizedControllerPathGain M_I := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hβ_pos : 0 < (4 * Real.pi * (k : ℝ)) ^ 2 := by positivity
  have hd_eq : d_CI = lam * Real.sqrt ((4 * Real.pi * (k : ℝ)) ^ 2) / (4 * Real.pi) := by
    rw [Real.sqrt_sq (by positivity), hd]
    field_simp [Real.pi_ne_zero]
  have h_norm := norm_controllerPathGain_normalized lam ((4 * Real.pi * (k : ℝ)) ^ 2)
    G_T G_R d_CI M_I hlam hβ_pos hM hGT hGR hprod hd_eq
  rw [norm_controllerPathGain, normalizedControllerPathGain_def, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h_norm
  have h_phase : Complex.exp (Complex.I * (2 * (d_CI : ℂ) * Real.pi / lam)) = 1 := by
    have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have h_exp : Complex.I * (2 * (d_CI : ℂ) * Real.pi / lam) =
        ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hd]
      push_cast
      field_simp [hlam_c]
    rw [h_exp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [controllerPathGain_def, h_norm, h_phase, mul_one, normalizedControllerPathGain_def]

/-- Steering vector entry $[\mathbf{a}_{\mathrm{g}}]_m =
\exp(j \pi [\mathbf{p}^{\mathrm{L}}_{\mathrm{I}, y}]_m \sin \zeta)$ of the $M_{\mathrm{I}}$
intelligent surface elements at sector $1$ with respect to controller angle $\zeta$. -/
noncomputable def controllerSteeringVec (M_I : ℕ) (ζ : ℝ) (m : Fin M_I) : ℂ :=
  Complex.exp (Complex.I * Real.pi * localElemY M_I m * Real.sin ζ)

/-- Definitional expansion of `controllerSteeringVec`. -/
theorem controllerSteeringVec_def (M_I : ℕ) (ζ : ℝ) (m : Fin M_I) :
    controllerSteeringVec M_I ζ m =
      Complex.exp (Complex.I * Real.pi * localElemY M_I m * Real.sin ζ) := rfl

/-- Every entry of `controllerSteeringVec` has unit modulus. -/
@[simp] theorem norm_controllerSteeringVec (M_I : ℕ) (ζ : ℝ) (m : Fin M_I) :
    ‖controllerSteeringVec M_I ζ m‖ = 1 := by
  unfold controllerSteeringVec
  have h : Complex.I * Real.pi * localElemY M_I m * Real.sin ζ =
      Complex.I * ((Real.pi * localElemY M_I m * Real.sin ζ : ℝ) : ℂ) := by push_cast; ring
  rw [h, norm_exp_I_mul_ofReal]

/-- Unit-modulus cancellation
$\overline{[\mathbf{a}_{\mathrm{g}}]_m} [\mathbf{a}_{\mathrm{g}}]_m = 1$
for the controller steering vector. -/
theorem star_controllerSteeringVec_mul_self (M_I : ℕ) (ζ : ℝ) (m : Fin M_I) :
    star (controllerSteeringVec M_I ζ m) * controllerSteeringVec M_I ζ m = 1 := by
  unfold controllerSteeringVec
  have h : Complex.I * Real.pi * localElemY M_I m * Real.sin ζ =
      Complex.I * ((Real.pi * localElemY M_I m * Real.sin ζ : ℝ) : ℂ) := by push_cast; ring
  rw [h, star_exp_I_mul_ofReal, exp_neg_I_mul_exp_I]

/-- Active source controller-to-sector-1 channel vector
$[\mathbf{g}]_m = \alpha_{\mathrm{g}} [\mathbf{a}_{\mathrm{g}}]_m$. -/
noncomputable def controllerChannel (M_I : ℕ) (α_g : ℂ) (ζ : ℝ) (m : Fin M_I) : ℂ :=
  α_g * controllerSteeringVec M_I ζ m

/-- Definitional expansion of `controllerChannel`. -/
theorem controllerChannel_def (M_I : ℕ) (α_g : ℂ) (ζ : ℝ) (m : Fin M_I) :
    controllerChannel M_I α_g ζ m = α_g * controllerSteeringVec M_I ζ m := rfl

/-- Entry $[\mathbf{f}_q]_m = \exp(-j 2 \pi m q / M_{\mathrm{I}})$ of the $q$-th column of the
$M_{\mathrm{I}}$-point discrete Fourier transform (DFT) codebook. -/
noncomputable def dftColumn (M_I : ℕ) (q : ℕ) (m : Fin M_I) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * (m : ℝ) * (q : ℝ) / (M_I : ℝ)))

/-- Definitional expansion of `dftColumn`. -/
theorem dftColumn_def (M_I : ℕ) (q : ℕ) (m : Fin M_I) :
    dftColumn M_I q m =
      Complex.exp (-Complex.I * (2 * Real.pi * (m : ℝ) * (q : ℝ) / (M_I : ℝ))) := rfl

/-- Bridge to canonical `InformationTheory.steeringVector`: `controllerSteeringVec M_I ζ m`
equals the centered ULA phase factor
`Complex.exp (-Complex.I * Real.pi * (((M_I : ℝ) - 1) / 2) * Real.sin ζ)` times
`InformationTheory.steeringVector (-Real.sin ζ) M_I m`. -/
theorem controllerSteeringVec_eq_steeringVector (M_I : ℕ) (ζ : ℝ) (m : Fin M_I) :
    controllerSteeringVec M_I ζ m =
      Complex.exp (-Complex.I * Real.pi * (((M_I : ℝ) - 1) / 2) * Real.sin ζ) *
        InformationTheory.steeringVector (-Real.sin ζ) M_I m := by
  rw [controllerSteeringVec_def, InformationTheory.steeringVector_apply, localElemY_def,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Bridge to canonical `InformationTheory.steeringVector`: `dftColumn M_I q` equals
`InformationTheory.steeringVector (2 * (q : ℝ) / (M_I : ℝ)) M_I`. -/
theorem dftColumn_eq_steeringVector (M_I q : ℕ) (m : Fin M_I) :
    dftColumn M_I q m =
      InformationTheory.steeringVector (2 * (q : ℝ) / (M_I : ℝ)) M_I m := by
  rw [dftColumn_def, InformationTheory.steeringVector_apply]
  congr 1
  push_cast
  ring

/-- Every entry of `dftColumn` has unit modulus. -/
@[simp] theorem norm_dftColumn (M_I : ℕ) (q : ℕ) (m : Fin M_I) :
    ‖dftColumn M_I q m‖ = 1 := by
  unfold dftColumn
  have h :
      -Complex.I * (2 * (Real.pi : ℂ) * ((m : ℝ) : ℂ) * ((q : ℝ) : ℂ) /
        ((M_I : ℝ) : ℂ)) =
      -Complex.I * ((2 * Real.pi * (m : ℝ) * (q : ℝ) / (M_I : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, norm_exp_neg_I_mul_ofReal]

/-- Unit-modulus cancellation $\overline{[\mathbf{f}_q]_m} [\mathbf{f}_q]_m = 1$ for the
DFT column vector. -/
theorem star_dftColumn_mul_self (M_I : ℕ) (q : ℕ) (m : Fin M_I) :
    star (dftColumn M_I q m) * dftColumn M_I q m = 1 := by
  unfold dftColumn
  have h :
      -Complex.I * (2 * (Real.pi : ℂ) * ((m : ℝ) : ℂ) * ((q : ℝ) : ℂ) /
        ((M_I : ℝ) : ℂ)) =
      -Complex.I * ((2 * Real.pi * (m : ℝ) * (q : ℝ) / (M_I : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, star_exp_neg_I_mul_ofReal, mul_comm, exp_neg_I_mul_exp_I]

/-- Periodicity of the DFT column index modulo $M_{\mathrm{I}}$: the snapshot-$q$ vector
`dftColumn M_I q` coincides with the $(q \bmod M_{\mathrm{I}})$-th column of the
$M_{\mathrm{I}}$-DFT matrix. -/
@[simp] theorem dftColumn_mod (M_I q : ℕ) (m : Fin M_I) :
    dftColumn M_I (q % M_I) m = dftColumn M_I q m := by
  by_cases hM : M_I = 0
  · subst hM; exact Fin.elim0 m
  · unfold dftColumn
    have hM_ne : (M_I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    have hq : q = q % M_I + M_I * (q / M_I) := (Nat.mod_add_div q M_I).symm
    conv_rhs => rw [hq]
    generalize q % M_I = r
    generalize q / M_I = k
    have h_split :
        -Complex.I * (2 * (Real.pi : ℂ) * ((m : ℝ) : ℂ) *
          (((r + M_I * k : ℕ) : ℝ) : ℂ) / ((M_I : ℝ) : ℂ)) =
        -Complex.I * (2 * (Real.pi : ℂ) * ((m : ℝ) : ℂ) *
          ((r : ℝ) : ℂ) / ((M_I : ℝ) : ℂ)) +
          ((-(m : ℤ) * (k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [hM_ne]; ring
    rw [h_split, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

/-- Diagonal phase-shift transfer matrix
$\bar{\mathbf{\Phi}}_{l, q} = \sqrt{1 / L} \, \mathrm{diag}(\mathbf{f}_q)
\mathrm{diag}(\mathbf{a}_{\mathrm{g}}^*)$ from sector $1$ to sector $l$ at snapshot $q$. -/
noncomputable def phaseShiftDiag (L M_I : ℕ) (ζ : ℝ) (q : ℕ) : Matrix (Fin M_I) (Fin M_I) ℂ :=
  Matrix.diagonal (fun m ↦
    (Real.sqrt (1 / (L : ℝ)) : ℂ) * dftColumn M_I q m * star (controllerSteeringVec M_I ζ m))

/-- Definitional expansion of `phaseShiftDiag`. -/
theorem phaseShiftDiag_def (L M_I : ℕ) (ζ : ℝ) (q : ℕ) :
    phaseShiftDiag L M_I ζ q =
      Matrix.diagonal (fun m ↦
        (Real.sqrt (1 / (L : ℝ)) : ℂ) * dftColumn M_I q m *
          star (controllerSteeringVec M_I ζ m)) := rfl

/-- Bridge to canonical `InformationTheory.phaseShiftDiag` and
`InformationTheory.IsUnimodularDiag` from `PaperLib.InformationTheory.ArrayChannel.Defs`:
`phaseShiftDiag L M_I ζ q` equals $\sqrt{1 / L}$ times a canonical unimodular diagonal phase-shift
matrix. -/
theorem phaseShiftDiag_eq_smul_canonical (L M_I : ℕ) (ζ : ℝ) (q : ℕ) :
    let φ : Fin M_I → ℝ := fun m ↦
      -(2 * Real.pi * (m : ℝ) * (q : ℝ) / (M_I : ℝ) + Real.pi * localElemY M_I m * Real.sin ζ)
    phaseShiftDiag L M_I ζ q =
      ((Real.sqrt (1 / (L : ℝ)) : ℝ) : ℂ) • InformationTheory.phaseShiftDiag φ ∧
        InformationTheory.IsUnimodularDiag (InformationTheory.phaseShiftDiag φ) := by
  intro φ
  refine ⟨?_, InformationTheory.isUnimodularDiag_phaseShiftDiag φ⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [phaseShiftDiag_def, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      InformationTheory.phaseShiftDiag_apply_self, smul_eq_mul, dftColumn_def,
      controllerSteeringVec_def]
    have hstar :
        star (Complex.exp (Complex.I * (Real.pi : ℂ) * (localElemY M_I i : ℂ) *
          (Real.sin ζ : ℂ))) =
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (localElemY M_I i : ℂ) *
          (Real.sin ζ : ℂ)) := by
      have harg :
          Complex.I * (Real.pi : ℂ) * (localElemY M_I i : ℂ) * (Real.sin ζ : ℂ) =
            Complex.I * ((Real.pi * localElemY M_I i * Real.sin ζ : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, star_exp_I_mul_ofReal]
      congr 1; push_cast; ring
    rw [hstar, mul_assoc, ← Complex.exp_add]
    congr 2; dsimp [φ]; push_cast; ring
  · rw [phaseShiftDiag_def, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,
      InformationTheory.phaseShiftDiag_apply_ne _ hij, smul_zero]

/-- Single-sector power scaling identity
$\bar{\mathbf{\Phi}}_{l, q}^H \bar{\mathbf{\Phi}}_{l, q} =
\frac{1}{L} \mathbf{I}_{M_{\mathrm{I}}}$. -/
theorem phaseShiftDiag_conjTranspose_mul (L M_I : ℕ) (ζ : ℝ) (q : ℕ) :
    (phaseShiftDiag L M_I ζ q)ᴴ * phaseShiftDiag L M_I ζ q =
      Matrix.diagonal (fun _ : Fin M_I ↦ ((1 / (L : ℝ) : ℝ) : ℂ)) := by
  unfold phaseShiftDiag
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1; ext m; simp only [Pi.star_apply]
  have h_entry :
      star ((Real.sqrt (1 / (L : ℝ)) : ℂ) * dftColumn M_I q m *
          star (controllerSteeringVec M_I ζ m)) *
        ((Real.sqrt (1 / (L : ℝ)) : ℂ) * dftColumn M_I q m *
          star (controllerSteeringVec M_I ζ m)) =
      ((Real.sqrt (1 / (L : ℝ)) ^ 2 : ℝ) : ℂ) *
        (star (dftColumn M_I q m) * dftColumn M_I q m) *
        (star (controllerSteeringVec M_I ζ m) * controllerSteeringVec M_I ζ m) := by
    simp only [star_mul, star_star]; simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [h_entry, star_dftColumn_mul_self, star_controllerSteeringVec_mul_self,
    mul_one, mul_one, Real.sq_sqrt (by positivity)]

/-- Lossless passive multi-sector intelligent surface conservation law:
$\sum_{l=1}^L \bar{\mathbf{\Phi}}_{l, q}^H \bar{\mathbf{\Phi}}_{l, q} =
\mathbf{I}_{M_{\mathrm{I}}}$ for $L > 0$. -/
theorem sum_phaseShiftDiag_conjTranspose_mul (L M_I : ℕ) (hL : 0 < L) (ζ : ℝ) (q : ℕ) :
    ∑ _l : Fin L, (phaseShiftDiag L M_I ζ q)ᴴ * phaseShiftDiag L M_I ζ q = 1 := by
  simp_rw [phaseShiftDiag_conjTranspose_mul]
  ext i j; rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    push_cast; exact mul_one_div_cancel hL_ne
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Radiated signal vector $\mathbf{x}_{l, q} = \sqrt{P^{\mathrm{tr}}} \bar{\mathbf{\Phi}}_{l, q}
\mathbf{g} s_q \in \mathbb{C}^{M_{\mathrm{I}}}$ emitted from sector $l$ at snapshot $q$. -/
noncomputable def radiatedSignal (P_tr : ℝ) (L M_I : ℕ) (α_g : ℂ) (ζ : ℝ) (s_q : ℂ)
    (q : ℕ) (m : Fin M_I) : ℂ :=
  (Real.sqrt P_tr : ℂ) *
    ((phaseShiftDiag L M_I ζ q).mulVec (controllerChannel M_I α_g ζ) m) * s_q

/-- Definitional expansion of `radiatedSignal`. -/
theorem radiatedSignal_def (P_tr : ℝ) (L M_I : ℕ) (α_g : ℂ) (ζ : ℝ) (s_q : ℂ)
    (q : ℕ) (m : Fin M_I) :
    radiatedSignal P_tr L M_I α_g ζ s_q q m =
      (Real.sqrt P_tr : ℂ) *
        ((phaseShiftDiag L M_I ζ q).mulVec (controllerChannel M_I α_g ζ) m) * s_q := rfl

/-- Periodic DFT codebook signal vector
$\mathbf{x}_{l, q} = \sqrt{\frac{P^{\mathrm{tr}}}{L M_{\mathrm{I}}}} \mathbf{f}_q
\in \mathbb{C}^{M_{\mathrm{I}}}$ radiated at sector $l$ and snapshot $q$. -/
noncomputable def periodicDftSignal (P_tr : ℝ) (L M_I : ℕ) (q : ℕ) (m : Fin M_I) : ℂ :=
  (Real.sqrt (P_tr / ((L : ℝ) * (M_I : ℝ))) : ℂ) * dftColumn M_I q m

/-- Definitional expansion of `periodicDftSignal`. -/
theorem periodicDftSignal_def (P_tr : ℝ) (L M_I : ℕ) (q : ℕ) (m : Fin M_I) :
    periodicDftSignal P_tr L M_I q m =
      (Real.sqrt (P_tr / ((L : ℝ) * (M_I : ℝ))) : ℂ) * dftColumn M_I q m := rfl

/-- Periodicity of `periodicDftSignal` with period $M_{\mathrm{I}}$ across $Q = L M_{\mathrm{I}}$
snapshots (giving $L$ full periods). -/
@[simp] theorem periodicDftSignal_mod (P_tr : ℝ) (L M_I q : ℕ) (m : Fin M_I) :
    periodicDftSignal P_tr L M_I (q % M_I) m = periodicDftSignal P_tr L M_I q m := by
  simp [periodicDftSignal_def]

/-- Under the normalized controller path gain $\alpha_{\mathrm{g}} = \sqrt{1 / M_{\mathrm{I}}}$
and unit pilot symbol $s_q = 1$, the radiated signal `radiatedSignal` reduces identically to
the periodic DFT codebook `periodicDftSignal`. -/
theorem radiatedSignal_eq_periodicDftSignal (P_tr : ℝ) (L M_I : ℕ) (ζ : ℝ) (q : ℕ)
    (m : Fin M_I) :
    radiatedSignal P_tr L M_I (normalizedControllerPathGain M_I) ζ 1 q m =
      periodicDftSignal P_tr L M_I q m := by
  unfold radiatedSignal periodicDftSignal phaseShiftDiag controllerChannel
    normalizedControllerPathGain
  rw [Matrix.mulVec_diagonal]
  have h_cancel :
      (Real.sqrt P_tr : ℂ) *
        ((Real.sqrt (1 / (L : ℝ)) : ℂ) * dftColumn M_I q m *
          star (controllerSteeringVec M_I ζ m) *
          ((Real.sqrt (1 / (M_I : ℝ)) : ℂ) * controllerSteeringVec M_I ζ m)) * 1 =
      ((Real.sqrt P_tr * Real.sqrt (1 / (L : ℝ)) * Real.sqrt (1 / (M_I : ℝ)) : ℝ) : ℂ) *
        dftColumn M_I q m *
        (star (controllerSteeringVec M_I ζ m) * controllerSteeringVec M_I ζ m) := by
    push_cast; ring
  rw [h_cancel, star_controllerSteeringVec_mul_self, mul_one]
  congr 1; refine Complex.ofReal_inj.mpr ?_
  have h1 : Real.sqrt P_tr * Real.sqrt (1 / (L : ℝ)) = Real.sqrt (P_tr * (1 / (L : ℝ))) :=
    (Real.sqrt_mul' P_tr (by positivity)).symm
  have h2 : Real.sqrt (P_tr * (1 / (L : ℝ))) * Real.sqrt (1 / (M_I : ℝ)) =
      Real.sqrt (P_tr * (1 / (L : ℝ)) * (1 / (M_I : ℝ))) :=
    (Real.sqrt_mul' (P_tr * (1 / (L : ℝ))) (by positivity)).symm
  rw [h1, h2]; congr 1; ring

/-- Squared modulus of each entry of `periodicDftSignal` for $P^{\mathrm{tr}} \ge 0$. -/
theorem norm_periodicDftSignal_sq (P_tr : ℝ) (hP : 0 ≤ P_tr) (L M_I : ℕ) (q : ℕ) (m : Fin M_I) :
    ‖periodicDftSignal P_tr L M_I q m‖ ^ 2 = P_tr / ((L : ℝ) * (M_I : ℝ)) := by
  unfold periodicDftSignal
  rw [norm_mul, norm_dftColumn, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

/-- Equivalence with `\label{eq_tran_signal2}` written in terms of total IS element count
$N_{\mathrm{I}} = L M_{\mathrm{I}}$:
$\mathbf{x}_{l, q} = \sqrt{P^{\mathrm{tr}} / N_{\mathrm{I}}} \mathbf{f}_q$. -/
theorem periodicDftSignal_eq_div_totalElements (P_tr : ℝ) (L M_I N_I : ℕ)
    (hN : N_I = L * M_I) (q : ℕ) (m : Fin M_I) :
    periodicDftSignal P_tr L M_I q m =
      (Real.sqrt (P_tr / (N_I : ℝ)) : ℂ) * dftColumn M_I q m := by
  subst hN
  rw [periodicDftSignal_def]
  push_cast
  rfl

/-- Section II.A conventional multi-sector IS equivalence: when each sector $l$ has its own
active source controller delivering per-sector transmit power $P^{\mathrm{tr}} / L$ through an
aperture-matched LoS channel $\alpha_{\mathrm{g}} = \sqrt{1 / M_{\mathrm{I}}}$ and a single-sector
diagonal phase-shift matrix $\mathbf{\Phi}_{l, q} = \mathrm{diag}(\mathbf{f}_q)
\mathrm{diag}(\mathbf{a}_{\mathrm{g}}^*)$ ($\mathbf{\Phi}_{l, q}^H \mathbf{\Phi}_{l, q} =
\mathbf{I}_{M_{\mathrm{I}}}$), the emitted signal equals `periodicDftSignal P_tr L M_I q`
identically, confirming that the signal model holds for both implementations in Section II.A. -/
theorem conventional_sector_signal_eq_periodicDftSignal (P_tr : ℝ) (hP : 0 ≤ P_tr)
    (L M_I : ℕ) (ζ : ℝ) (q : ℕ) (m : Fin M_I) :
    (Real.sqrt (P_tr / (L : ℝ)) : ℂ) *
        ((Matrix.diagonal (fun k ↦
          dftColumn M_I q k * star (controllerSteeringVec M_I ζ k))).mulVec
          (controllerChannel M_I (normalizedControllerPathGain M_I) ζ) m) =
      periodicDftSignal P_tr L M_I q m := by
  unfold controllerChannel normalizedControllerPathGain periodicDftSignal
  rw [Matrix.mulVec_diagonal]
  have h_cancel :
      (Real.sqrt (P_tr / (L : ℝ)) : ℂ) *
        (dftColumn M_I q m * star (controllerSteeringVec M_I ζ m) *
          ((Real.sqrt (1 / (M_I : ℝ)) : ℂ) * controllerSteeringVec M_I ζ m)) =
      ((Real.sqrt (P_tr / (L : ℝ)) * Real.sqrt (1 / (M_I : ℝ)) : ℝ) : ℂ) *
        dftColumn M_I q m *
        (star (controllerSteeringVec M_I ζ m) * controllerSteeringVec M_I ζ m) := by
    push_cast; ring
  rw [h_cancel, star_controllerSteeringVec_mul_self, mul_one]
  congr 1
  refine Complex.ofReal_inj.mpr ?_
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Total radiated codebook power across $L$ sectors, $Q$ snapshots, and $M_{\mathrm{I}}$ elements
per sector equals $\sum_{l=1}^L \sum_{q=0}^{Q-1} \|\mathbf{x}_{l, q}\|^2 = Q P^{\mathrm{tr}}$. -/
theorem sum_periodicDftSignal_norm_sq (P_tr : ℝ) (hP : 0 ≤ P_tr) (L M_I Q : ℕ)
    (hL : 0 < L) (hM : 0 < M_I) :
    ∑ _l : Fin L, ∑ q : Fin Q, ∑ m : Fin M_I,
      ‖periodicDftSignal P_tr L M_I q m‖ ^ 2 = (Q : ℝ) * P_tr := by
  simp_rw [norm_periodicDftSignal_sq P_tr hP]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hM_ne : (M_I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hL_ne, hM_ne]

/-- Counterexample verifying that if the imaginary unit $-j$ is omitted from the DFT column
exponent, leaving the real exponential $\exp(-2\pi m q / M_{\mathrm{I}})$, the total codebook
power at $L = 2$, $M_{\mathrm{I}} = 2$, $Q = 4$, $P^{\mathrm{tr}} = 1$ strictly deviates from
$Q P^{\mathrm{tr}} = 4$. -/
theorem realExpDftTypo_power_ne :
    (∑ _l : Fin 2, ∑ q : Fin 4, ∑ m : Fin 2,
      (Real.sqrt (1 / ((2 : ℝ) * (2 : ℝ))) *
        Real.exp (-(2 * Real.pi * (m : ℝ) * (q : ℝ) / (2 : ℝ)))) ^ 2) ≠
      (4 : ℝ) * 1 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [h3, Nat.cast_ofNat, mul_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]
  have h_sqrt_sq : Real.sqrt (1 / ((2 : ℝ) * (2 : ℝ))) ^ 2 = 1 / ((2 : ℝ) * (2 : ℝ)) :=
    Real.sq_sqrt (by norm_num)
  have h1 : 2 * Real.pi / 2 = Real.pi := by ring
  have h2 : 2 * Real.pi * 2 / 2 = 2 * Real.pi := by ring
  have h3' : 2 * Real.pi * 3 / 2 = 3 * Real.pi := by ring
  rw [h1, h2, h3']
  simp only [mul_pow, h_sqrt_sq]
  have he1 : Real.exp (-Real.pi) ^ 2 < 1 := by
    have hlt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hpos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
    nlinarith
  have he2 : Real.exp (-(2 * Real.pi)) ^ 2 < 1 := by
    have hlt : Real.exp (-(2 * Real.pi)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hpos : 0 < Real.exp (-(2 * Real.pi)) := Real.exp_pos _
    nlinarith
  have he3 : Real.exp (-(3 * Real.pi)) ^ 2 < 1 := by
    have hlt : Real.exp (-(3 * Real.pi)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hpos : 0 < Real.exp (-(3 * Real.pi)) := Real.exp_pos _
    nlinarith
  intro h_eq
  linarith

end Papers.arxiv_2406_15945
