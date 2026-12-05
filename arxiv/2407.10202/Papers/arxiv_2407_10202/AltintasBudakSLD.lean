module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Hashemitaheri, T. T. Le, T. Khan,
   H. Cherukuri, "Sensitivity Analysis and Monte Carlo Based Uncertainty Quantification of the
   In-process Modal Parameters in Milling", arXiv:2407.10202 (v1),
   https://arxiv.org/abs/2407.10202v1. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_10202.ModalFRF

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Altintas–Budak Zero-Order Fourier Series Milling Stability Lobe Diagrams

This module formalizes the Altintas–Budak zero-order Fourier series regenerative chatter stability
model used to generate physics-based Stability Lobe Diagrams (SLDs) in M. Hashemitaheri, T. T. Le,
T. Khan, and H. Cherukuri, *Sensitivity Analysis and Monte Carlo Based Uncertainty Quantification
of the In-process Modal Parameters in Milling* (`arXiv:2407.10202v1`).

## Main declarations

* `dirIntegrandXX`, `dirIntegrandXY`, `dirIntegrandYX`, `dirIntegrandYY`, `alphaXX`, `alphaXY`,
  `alphaYX`, `alphaYY`, `CuttingConfig.alphaXX`: immersion integrands, closed-form directional
  milling force factors, Fundamental Theorem of Calculus identities
  (`intervalIntegral_dirIntegrandXX`, `XY`, `YX`, `YY`), skew-symmetry `alphaXY_sub_alphaYX`,
  Frobenius positivity `CuttingConfig.directional_frobenius_pos`, and slot-milling evaluations.
* `orientedTransferMatrix`, `charA0`, `charA1`, `det_one_add_smul_orientedTransferMatrix`,
  `complexRightSqrt`: two-DOF oriented transfer matrix, quadratic characteristic equation, and
  principal complex square root (`complexRightSqrt_re_pos`, `sq_complexRightSqrt`,
  `continuousAt_complexRightSqrt`).
* `lobeCritDepth`, `lobePhase`, `lobeSpindleSpeed`, `regenerative_factor_eq_lambda`,
  `regenerative_det_eq_zero_on_lobe`: parametric stability lobe boundary and exact regenerative
  tooth-passing delay identity.
* `axisymSlotLambda`, `axisymSlotCritDepth`, `det_one_add_axisymSlotLambda_smul_eq_zero`,
  `exists_axisymSlot_lobe_at_spindleSpeed`: axisymmetric slot-milling closed form, Intermediate
  Value Theorem spindle-speed surjectivity, and stiffness / frequency scaling.
* `harmonicChatterFreq`, `orientedGainSq`, `orientedGain`, `harmonicLobeDepth`, `sldDepth`,
  `sldDepthVec`, `sldDepthGrid`, `continuousOn_sldDepthGrid`: continuous two-DOF multi-lobe SLD
  evaluator, positivity, axisymmetric slot-milling agreement, stiffness homogeneity,
  frequency–spindle covariance, slot-milling swap symmetry, and continuity on
  $\{v \in \mathbb{R}^6 \mid \forall j,\, 0 < v_j\}$.

## Source correspondence

* `arXiv:2407.10202v1`, Section 1 (`\label{sec:background}`, lines 120–124) & Section 2
  (`\label{sec:2}`, lines 173–196, Equations `\label{eq:omega}`), citing the Altintas–Budak
  zero-order Fourier series formulation
  (`\cite{altintacs1995analytical, budak1998analytical, altintas2012manufacturing}`): `alphaXX`,
  `orientedTransferMatrix`, `det_one_add_smul_orientedTransferMatrix`, `lobeCritDepth`,
  `lobeSpindleSpeed`, `regenerative_factor_eq_lambda`, `sldDepth`, `sldDepthGrid`,
  `continuousOn_sldDepthGrid`.
* `arXiv:2407.10202v1`, Section 3.1 (`\label{subsec:NM}`, lines 267–319): axisymmetric slot-milling
  envelope (`axisymSlotLambda`, `axisymSlotCritDepth`, `exists_axisymSlot_lobe_at_spindleSpeed`)
  and in-process leftward lobe shift (`sldDepth_scaleNaturalFreq`,
  `eynian_inProcess_leftward_shift`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_10202

/-! ### Zeroth Fourier directional dynamic milling force factors -/

/-- Instantaneous immersion integrand $-\sin(2\phi) - k_n(1 - \cos(2\phi))$ for $\alpha_{xx}$. -/
noncomputable def dirIntegrandXX (kn φ : ℝ) : ℝ := -Real.sin (2 * φ) - kn * (1 - Real.cos (2 * φ))
theorem dirIntegrandXX_def (kn φ : ℝ) :
    dirIntegrandXX kn φ = -Real.sin (2 * φ) - kn * (1 - Real.cos (2 * φ)) := rfl
/-- Instantaneous immersion integrand $-\cos(2\phi) - 1 - k_n \sin(2\phi)$ for $\alpha_{xy}$. -/
noncomputable def dirIntegrandXY (kn φ : ℝ) : ℝ := -Real.cos (2 * φ) - 1 - kn * Real.sin (2 * φ)
theorem dirIntegrandXY_def (kn φ : ℝ) :
    dirIntegrandXY kn φ = -Real.cos (2 * φ) - 1 - kn * Real.sin (2 * φ) := rfl
/-- Instantaneous immersion integrand $-\cos(2\phi) + 1 - k_n \sin(2\phi)$ for $\alpha_{yx}$. -/
noncomputable def dirIntegrandYX (kn φ : ℝ) : ℝ := -Real.cos (2 * φ) + 1 - kn * Real.sin (2 * φ)
theorem dirIntegrandYX_def (kn φ : ℝ) :
    dirIntegrandYX kn φ = -Real.cos (2 * φ) + 1 - kn * Real.sin (2 * φ) := rfl
/-- Instantaneous immersion integrand $\sin(2\phi) - k_n(1 + \cos(2\phi))$ for $\alpha_{yy}$. -/
noncomputable def dirIntegrandYY (kn φ : ℝ) : ℝ := Real.sin (2 * φ) - kn * (1 + Real.cos (2 * φ))
theorem dirIntegrandYY_def (kn φ : ℝ) :
    dirIntegrandYY kn φ = Real.sin (2 * φ) - kn * (1 + Real.cos (2 * φ)) := rfl

/-- Closed-form Altintas–Budak directional factor $\alpha_{xx}(k_n, \phi_s, \phi_e)$. -/
noncomputable def alphaXX (kn φs φe : ℝ) : ℝ :=
  ((Real.cos (2 * φe) - 2 * kn * φe + kn * Real.sin (2 * φe)) -
    (Real.cos (2 * φs) - 2 * kn * φs + kn * Real.sin (2 * φs))) / 2
theorem alphaXX_def (kn φs φe : ℝ) : alphaXX kn φs φe =
    ((Real.cos (2 * φe) - 2 * kn * φe + kn * Real.sin (2 * φe)) -
      (Real.cos (2 * φs) - 2 * kn * φs + kn * Real.sin (2 * φs))) / 2 := rfl
/-- Closed-form Altintas–Budak directional factor $\alpha_{xy}(k_n, \phi_s, \phi_e)$. -/
noncomputable def alphaXY (kn φs φe : ℝ) : ℝ :=
  ((-Real.sin (2 * φe) - 2 * φe + kn * Real.cos (2 * φe)) -
    (-Real.sin (2 * φs) - 2 * φs + kn * Real.cos (2 * φs))) / 2
theorem alphaXY_def (kn φs φe : ℝ) : alphaXY kn φs φe =
    ((-Real.sin (2 * φe) - 2 * φe + kn * Real.cos (2 * φe)) -
      (-Real.sin (2 * φs) - 2 * φs + kn * Real.cos (2 * φs))) / 2 := rfl
/-- Closed-form Altintas–Budak directional factor $\alpha_{yx}(k_n, \phi_s, \phi_e)$. -/
noncomputable def alphaYX (kn φs φe : ℝ) : ℝ :=
  ((-Real.sin (2 * φe) + 2 * φe + kn * Real.cos (2 * φe)) -
    (-Real.sin (2 * φs) + 2 * φs + kn * Real.cos (2 * φs))) / 2
theorem alphaYX_def (kn φs φe : ℝ) : alphaYX kn φs φe =
    ((-Real.sin (2 * φe) + 2 * φe + kn * Real.cos (2 * φe)) -
      (-Real.sin (2 * φs) + 2 * φs + kn * Real.cos (2 * φs))) / 2 := rfl
/-- Closed-form Altintas–Budak directional factor $\alpha_{yy}(k_n, \phi_s, \phi_e)$. -/
noncomputable def alphaYY (kn φs φe : ℝ) : ℝ :=
  ((-Real.cos (2 * φe) - 2 * kn * φe - kn * Real.sin (2 * φe)) -
    (-Real.cos (2 * φs) - 2 * kn * φs - kn * Real.sin (2 * φs))) / 2
theorem alphaYY_def (kn φs φe : ℝ) : alphaYY kn φs φe =
    ((-Real.cos (2 * φe) - 2 * kn * φe - kn * Real.sin (2 * φe)) -
      (-Real.cos (2 * φs) - 2 * kn * φs - kn * Real.sin (2 * φs))) / 2 := rfl

@[simp, grind =] theorem alphaXX_self (kn φ : ℝ) : alphaXX kn φ φ = 0 := by simp [alphaXX_def]
@[simp, grind =] theorem alphaXY_self (kn φ : ℝ) : alphaXY kn φ φ = 0 := by simp [alphaXY_def]
@[simp, grind =] theorem alphaYX_self (kn φ : ℝ) : alphaYX kn φ φ = 0 := by simp [alphaYX_def]
@[simp, grind =] theorem alphaYY_self (kn φ : ℝ) : alphaYY kn φ φ = 0 := by simp [alphaYY_def]

private lemma hasDerivAt_cos_two_mul (φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-2 * Real.sin (2 * φ)) φ := by
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 φ := by simpa using (hasDerivAt_id φ).const_mul 2
  convert h2.cos using 1; ring

private lemma hasDerivAt_sin_two_mul (φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (2 * Real.cos (2 * φ)) φ := by
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 φ := by simpa using (hasDerivAt_id φ).const_mul 2
  convert h2.sin using 1; ring

private lemma intervalIntegral_eq_half_sub (F g : ℝ → ℝ) (hg : Continuous g)
    (hF : ∀ φ : ℝ, HasDerivAt F (2 * g φ) φ) (φs φe : ℝ) :
    (∫ φ in φs..φe, g φ) = (F φe - F φs) / 2 := by
  have hd : ∀ φ ∈ Set.uIcc φs φe, HasDerivAt (fun t ↦ F t / 2) (g φ) φ := fun φ _ ↦ by
    convert (hF φ).div_const 2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable φs φe)]; ring

/-- Fundamental Theorem of Calculus identity $\int_{\phi_s}^{\phi_e} \mathrm{dirIntegrandXX}\,d\phi
= \alpha_{xx}(k_n, \phi_s, \phi_e)$. -/
theorem intervalIntegral_dirIntegrandXX (kn φs φe : ℝ) :
    (∫ φ in φs..φe, dirIntegrandXX kn φ) = alphaXX kn φs φe := by
  rw [alphaXX_def]
  refine intervalIntegral_eq_half_sub
    (fun t ↦ Real.cos (2 * t) - 2 * kn * t + kn * Real.sin (2 * t)) (dirIntegrandXX kn)
    (by unfold dirIntegrandXX; fun_prop) (fun φ ↦ ?_) φs φe
  have hl : HasDerivAt (fun t : ℝ ↦ 2 * kn * t) (2 * kn) φ := by
    simpa using (hasDerivAt_id φ).const_mul (2 * kn)
  convert ((hasDerivAt_cos_two_mul φ).sub hl).add ((hasDerivAt_sin_two_mul φ).const_mul kn) using 1
  rw [dirIntegrandXX_def]; ring

/-- Fundamental Theorem of Calculus identity $\int_{\phi_s}^{\phi_e} \mathrm{dirIntegrandXY}\,d\phi
= \alpha_{xy}(k_n, \phi_s, \phi_e)$. -/
theorem intervalIntegral_dirIntegrandXY (kn φs φe : ℝ) :
    (∫ φ in φs..φe, dirIntegrandXY kn φ) = alphaXY kn φs φe := by
  rw [alphaXY_def]
  refine intervalIntegral_eq_half_sub
    (fun t ↦ -Real.sin (2 * t) - 2 * t + kn * Real.cos (2 * t)) (dirIntegrandXY kn)
    (by unfold dirIntegrandXY; fun_prop) (fun φ ↦ ?_) φs φe
  have hl : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 φ := by simpa using (hasDerivAt_id φ).const_mul 2
  convert ((hasDerivAt_sin_two_mul φ).neg.sub hl).add
    ((hasDerivAt_cos_two_mul φ).const_mul kn) using 1
  rw [dirIntegrandXY_def]; ring

/-- Fundamental Theorem of Calculus identity $\int_{\phi_s}^{\phi_e} \mathrm{dirIntegrandYX}\,d\phi
= \alpha_{yx}(k_n, \phi_s, \phi_e)$. -/
theorem intervalIntegral_dirIntegrandYX (kn φs φe : ℝ) :
    (∫ φ in φs..φe, dirIntegrandYX kn φ) = alphaYX kn φs φe := by
  rw [alphaYX_def]
  refine intervalIntegral_eq_half_sub
    (fun t ↦ -Real.sin (2 * t) + 2 * t + kn * Real.cos (2 * t)) (dirIntegrandYX kn)
    (by unfold dirIntegrandYX; fun_prop) (fun φ ↦ ?_) φs φe
  have hl : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 φ := by simpa using (hasDerivAt_id φ).const_mul 2
  convert ((hasDerivAt_sin_two_mul φ).neg.add hl).add
    ((hasDerivAt_cos_two_mul φ).const_mul kn) using 1
  rw [dirIntegrandYX_def]; ring

/-- Fundamental Theorem of Calculus identity $\int_{\phi_s}^{\phi_e} \mathrm{dirIntegrandYY}\,d\phi
= \alpha_{yy}(k_n, \phi_s, \phi_e)$. -/
theorem intervalIntegral_dirIntegrandYY (kn φs φe : ℝ) :
    (∫ φ in φs..φe, dirIntegrandYY kn φ) = alphaYY kn φs φe := by
  rw [alphaYY_def]
  refine intervalIntegral_eq_half_sub
    (fun t ↦ -Real.cos (2 * t) - 2 * kn * t - kn * Real.sin (2 * t)) (dirIntegrandYY kn)
    (by unfold dirIntegrandYY; fun_prop) (fun φ ↦ ?_) φs φe
  have hl : HasDerivAt (fun t : ℝ ↦ 2 * kn * t) (2 * kn) φ := by
    simpa using (hasDerivAt_id φ).const_mul (2 * kn)
  convert ((hasDerivAt_cos_two_mul φ).neg.sub hl).sub
    ((hasDerivAt_sin_two_mul φ).const_mul kn) using 1
  rw [dirIntegrandYY_def]; ring

/-- Exact skew-symmetric difference $\alpha_{xy} - \alpha_{yx} = -2(\phi_e - \phi_s)$. -/
theorem alphaXY_sub_alphaYX (kn φs φe : ℝ) :
    alphaXY kn φs φe - alphaYX kn φs φe = -2 * (φe - φs) := by rw [alphaXY_def, alphaYX_def]; ring

namespace CuttingConfig

/-- Feed-direction direct directional force factor $\alpha_{xx}$ of a `CuttingConfig`. -/
noncomputable def alphaXX (c : CuttingConfig) : ℝ :=
  Papers.arxiv_2407_10202.alphaXX c.kn c.phiStartRad c.phiExitRad
theorem alphaXX_def (c : CuttingConfig) :
    c.alphaXX = Papers.arxiv_2407_10202.alphaXX c.kn c.phiStartRad c.phiExitRad := rfl
/-- Cross-coupling directional force factor $\alpha_{xy}$ of a `CuttingConfig`. -/
noncomputable def alphaXY (c : CuttingConfig) : ℝ :=
  Papers.arxiv_2407_10202.alphaXY c.kn c.phiStartRad c.phiExitRad
theorem alphaXY_def (c : CuttingConfig) :
    c.alphaXY = Papers.arxiv_2407_10202.alphaXY c.kn c.phiStartRad c.phiExitRad := rfl
/-- Cross-coupling directional force factor $\alpha_{yx}$ of a `CuttingConfig`. -/
noncomputable def alphaYX (c : CuttingConfig) : ℝ :=
  Papers.arxiv_2407_10202.alphaYX c.kn c.phiStartRad c.phiExitRad
theorem alphaYX_def (c : CuttingConfig) :
    c.alphaYX = Papers.arxiv_2407_10202.alphaYX c.kn c.phiStartRad c.phiExitRad := rfl
/-- Cross-feed direct directional force factor $\alpha_{yy}$ of a `CuttingConfig`. -/
noncomputable def alphaYY (c : CuttingConfig) : ℝ :=
  Papers.arxiv_2407_10202.alphaYY c.kn c.phiStartRad c.phiExitRad
theorem alphaYY_def (c : CuttingConfig) :
    c.alphaYY = Papers.arxiv_2407_10202.alphaYY c.kn c.phiStartRad c.phiExitRad := rfl

/-- Skew-symmetric cross-directional difference $\alpha_{xy} - \alpha_{yx} = -2(\phi_e -
\phi_s)$. -/
theorem alphaXY_sub_alphaYX (c : CuttingConfig) :
    c.alphaXY - c.alphaYX = -2 * (c.phiExitRad - c.phiStartRad) :=
  Papers.arxiv_2407_10202.alphaXY_sub_alphaYX c.kn c.phiStartRad c.phiExitRad

/-- Every physical cutting configuration has $\alpha_{xy}^2 + \alpha_{yx}^2 > 0$. -/
theorem alphaXY_sq_add_alphaYX_sq_pos {c : CuttingConfig} (hc : c.IsPhysical) :
    0 < c.alphaXY ^ 2 + c.alphaYX ^ 2 := by
  have hdiff : c.alphaXY - c.alphaYX < 0 := by
    rw [c.alphaXY_sub_alphaYX]; linarith [c.phiStartRad_lt_phiExitRad hc]
  nlinarith [sq_nonneg (c.alphaXY + c.alphaYX), sq_pos_of_neg hdiff]

/-- Strict positivity of $(\alpha_{xx}^2 + \alpha_{yx}^2) + (\alpha_{xy}^2 + \alpha_{yy}^2)$ for
any physical cutting configuration. -/
theorem directional_frobenius_pos {c : CuttingConfig} (hc : c.IsPhysical) :
    0 < (c.alphaXX ^ 2 + c.alphaYX ^ 2) + (c.alphaXY ^ 2 + c.alphaYY ^ 2) := by
  nlinarith [c.alphaXY_sq_add_alphaYX_sq_pos hc, sq_nonneg c.alphaXX, sq_nonneg c.alphaYY]

/-- In full-immersion slot milling ($\phi_s = 0, \phi_e = \pi$), $\alpha_{xx} = -\pi k_n$. -/
theorem alphaXX_of_isSlotMilling {c : CuttingConfig} (h : c.IsSlotMilling) :
    c.alphaXX = -Real.pi * c.kn := by
  rw [alphaXX_def, Papers.arxiv_2407_10202.alphaXX_def, c.phiStartRad_of_isSlotMilling h,
    c.phiExitRad_of_isSlotMilling h, mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_two_pi,
    Real.sin_two_pi]; ring
/-- In full-immersion slot milling ($\phi_s = 0, \phi_e = \pi$), $\alpha_{xy} = -\pi$. -/
theorem alphaXY_of_isSlotMilling {c : CuttingConfig} (h : c.IsSlotMilling) : c.alphaXY = -Real.pi :=
  by rw [alphaXY_def, Papers.arxiv_2407_10202.alphaXY_def, c.phiStartRad_of_isSlotMilling h,
    c.phiExitRad_of_isSlotMilling h, mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_two_pi,
    Real.sin_two_pi]; ring
/-- In full-immersion slot milling ($\phi_s = 0, \phi_e = \pi$), $\alpha_{yx} = \pi$. -/
theorem alphaYX_of_isSlotMilling {c : CuttingConfig} (h : c.IsSlotMilling) : c.alphaYX = Real.pi :=
  by rw [alphaYX_def, Papers.arxiv_2407_10202.alphaYX_def, c.phiStartRad_of_isSlotMilling h,
    c.phiExitRad_of_isSlotMilling h, mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_two_pi,
    Real.sin_two_pi]; ring
/-- In full-immersion slot milling ($\phi_s = 0, \phi_e = \pi$), $\alpha_{yy} = -\pi k_n$. -/
theorem alphaYY_of_isSlotMilling {c : CuttingConfig} (h : c.IsSlotMilling) :
    c.alphaYY = -Real.pi * c.kn := by
  rw [alphaYY_def, Papers.arxiv_2407_10202.alphaYY_def, c.phiStartRad_of_isSlotMilling h,
    c.phiExitRad_of_isSlotMilling h, mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_two_pi,
    Real.sin_two_pi]; ring
/-- In full-immersion slot milling, $\alpha_{xx}\alpha_{yy} - \alpha_{xy}\alpha_{yx} = \pi^2(k_n^2
+ 1)$. -/
theorem alphaDet_of_isSlotMilling {c : CuttingConfig} (h : c.IsSlotMilling) :
    c.alphaXX * c.alphaYY - c.alphaXY * c.alphaYX = Real.pi ^ 2 * (c.kn ^ 2 + 1) := by
  rw [c.alphaXX_of_isSlotMilling h, c.alphaXY_of_isSlotMilling h,
    c.alphaYX_of_isSlotMilling h, c.alphaYY_of_isSlotMilling h]; ring
private lemma alphaColSqX_of_isSlotMilling {c : CuttingConfig} (h : c.IsSlotMilling) :
    c.alphaXX ^ 2 + c.alphaYX ^ 2 = Real.pi ^ 2 * (c.kn ^ 2 + 1) := by
  rw [c.alphaXX_of_isSlotMilling h, c.alphaYX_of_isSlotMilling h]; ring
private lemma alphaColSqY_of_isSlotMilling {c : CuttingConfig} (h : c.IsSlotMilling) :
    c.alphaXY ^ 2 + c.alphaYY ^ 2 = Real.pi ^ 2 * (c.kn ^ 2 + 1) := by
  rw [c.alphaXY_of_isSlotMilling h, c.alphaYY_of_isSlotMilling h]; ring
end CuttingConfig

/-! ### 2-DOF oriented transfer matrix and Altintas–Budak characteristic equation -/

/-- Two-degree-of-freedom zeroth-order oriented milling transfer matrix $G_0(\omega_c) \in
M_2(\mathbb{C})$. -/
noncomputable def orientedTransferMatrix (cut : CuttingConfig) (modal : PlanarModal) (ωc : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![(cut.alphaXX : ℂ) * modal.xMode.modeFRF ωc, (cut.alphaXY : ℂ) * modal.yMode.modeFRF ωc],
      ![(cut.alphaYX : ℂ) * modal.xMode.modeFRF ωc, (cut.alphaYY : ℂ) * modal.yMode.modeFRF ωc]]
theorem orientedTransferMatrix_def (cut : CuttingConfig) (modal : PlanarModal) (ωc : ℝ) :
    orientedTransferMatrix cut modal ωc = Matrix.of
      ![![(cut.alphaXX : ℂ) * modal.xMode.modeFRF ωc, (cut.alphaXY : ℂ) * modal.yMode.modeFRF ωc],
        ![(cut.alphaYX : ℂ) * modal.xMode.modeFRF ωc,
          (cut.alphaYY : ℂ) * modal.yMode.modeFRF ωc]] := rfl
@[simp, grind =] theorem orientedTransferMatrix_zero_zero (cut : CuttingConfig)
    (modal : PlanarModal) (ωc : ℝ) :
    orientedTransferMatrix cut modal ωc 0 0 = (cut.alphaXX : ℂ) * modal.xMode.modeFRF ωc := rfl
@[simp, grind =] theorem orientedTransferMatrix_zero_one (cut : CuttingConfig)
    (modal : PlanarModal) (ωc : ℝ) :
    orientedTransferMatrix cut modal ωc 0 1 = (cut.alphaXY : ℂ) * modal.yMode.modeFRF ωc := rfl
@[simp, grind =] theorem orientedTransferMatrix_one_zero (cut : CuttingConfig)
    (modal : PlanarModal) (ωc : ℝ) :
    orientedTransferMatrix cut modal ωc 1 0 = (cut.alphaYX : ℂ) * modal.xMode.modeFRF ωc := rfl
@[simp, grind =] theorem orientedTransferMatrix_one_one (cut : CuttingConfig)
    (modal : PlanarModal) (ωc : ℝ) :
    orientedTransferMatrix cut modal ωc 1 1 = (cut.alphaYY : ℂ) * modal.yMode.modeFRF ωc := rfl

/-- Quadratic coefficient $a_0(\omega_c) = (\alpha_{xx}\alpha_{yy} - \alpha_{xy}\alpha_{yx})
G_x(\omega_c) G_y(\omega_c)$ of the Altintas–Budak characteristic polynomial. -/
noncomputable def charA0 (cut : CuttingConfig) (modal : PlanarModal) (ωc : ℝ) : ℂ :=
  ((cut.alphaXX * cut.alphaYY - cut.alphaXY * cut.alphaYX : ℝ) : ℂ) *
    (modal.xMode.modeFRF ωc * modal.yMode.modeFRF ωc)
theorem charA0_def (cut : CuttingConfig) (modal : PlanarModal) (ωc : ℝ) : charA0 cut modal ωc =
    ((cut.alphaXX * cut.alphaYY - cut.alphaXY * cut.alphaYX : ℝ) : ℂ) *
      (modal.xMode.modeFRF ωc * modal.yMode.modeFRF ωc) := rfl
/-- Linear trace coefficient $a_1(\omega_c) = \alpha_{xx} G_x(\omega_c) + \alpha_{yy}
G_y(\omega_c)$ of the Altintas–Budak characteristic polynomial. -/
noncomputable def charA1 (cut : CuttingConfig) (modal : PlanarModal) (ωc : ℝ) : ℂ :=
  (cut.alphaXX : ℂ) * modal.xMode.modeFRF ωc + (cut.alphaYY : ℂ) * modal.yMode.modeFRF ωc
theorem charA1_def (cut : CuttingConfig) (modal : PlanarModal) (ωc : ℝ) : charA1 cut modal ωc =
    (cut.alphaXX : ℂ) * modal.xMode.modeFRF ωc + (cut.alphaYY : ℂ) * modal.yMode.modeFRF ωc := rfl

/-- Altintas–Budak quadratic characteristic equation expansion:
$\det(I + \Lambda G_0(\omega_c)) = a_0(\omega_c)\Lambda^2 + a_1(\omega_c)\Lambda + 1$. -/
theorem det_one_add_smul_orientedTransferMatrix (cut : CuttingConfig) (modal : PlanarModal)
    (ωc : ℝ) (Λ : ℂ) :
    Matrix.det (1 + Λ • orientedTransferMatrix cut modal ωc) =
      charA0 cut modal ωc * Λ ^ 2 + charA1 cut modal ωc * Λ + 1 := by
  rw [Matrix.det_fin_two, charA0_def, charA1_def]
  simp only [Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.smul_apply, smul_eq_mul,
    orientedTransferMatrix_zero_zero, orientedTransferMatrix_one_one,
    orientedTransferMatrix_zero_one, orientedTransferMatrix_one_zero, Complex.ofReal_sub,
    Complex.ofReal_mul]; ring

/-- Principal right-half-plane complex square root $z \mapsto \sqrt{(\|z\| + \mathrm{Re}\,z)/2}
+ i\,\mathrm{Im}\,z / (2\sqrt{(\|z\| + \mathrm{Re}\,z)/2})$. -/
noncomputable def complexRightSqrt (z : ℂ) : ℂ :=
  let a := Real.sqrt ((‖z‖ + z.re) / 2); ⟨a, z.im / (2 * a)⟩
theorem complexRightSqrt_def (z : ℂ) :
    complexRightSqrt z = (let a := Real.sqrt ((‖z‖ + z.re) / 2); ⟨a, z.im / (2 * a)⟩) := rfl
@[simp, grind =] theorem complexRightSqrt_re (z : ℂ) :
    (complexRightSqrt z).re = Real.sqrt ((‖z‖ + z.re) / 2) := rfl
@[simp, grind =] theorem complexRightSqrt_im (z : ℂ) :
    (complexRightSqrt z).im = z.im / (2 * Real.sqrt ((‖z‖ + z.re) / 2)) := rfl

private lemma norm_add_re_pos_of_slit {z : ℂ} (hz : 0 < z.re ∨ z.im ≠ 0) : 0 < ‖z‖ + z.re := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rcases hz with hre | him
  · linarith [norm_nonneg z]
  · by_contra! hle
    have hnonneg : 0 ≤ ‖z‖ := norm_nonneg z
    have hle' : ‖z‖ ≤ -z.re := by linarith
    nlinarith [sq_pos_of_ne_zero him]
/-- On $\mathbb{C} \setminus (-\infty, 0]$, `complexRightSqrt` has strictly positive real part. -/
theorem complexRightSqrt_re_pos {z : ℂ} (hz : 0 < z.re ∨ z.im ≠ 0) : 0 < (complexRightSqrt z).re :=
  Real.sqrt_pos.mpr (half_pos (norm_add_re_pos_of_slit hz))
/-- On $\mathbb{C} \setminus (-\infty, 0]$, `(complexRightSqrt z) ^ 2 = z`. -/
theorem sq_complexRightSqrt {z : ℂ} (hz : 0 < z.re ∨ z.im ≠ 0) : (complexRightSqrt z) ^ 2 = z := by
  have hpos : 0 < ‖z‖ + z.re := norm_add_re_pos_of_slit hz
  have ha_pos : 0 < Real.sqrt ((‖z‖ + z.re) / 2) := Real.sqrt_pos.mpr (half_pos hpos)
  have ha_sq : Real.sqrt ((‖z‖ + z.re) / 2) ^ 2 = (‖z‖ + z.re) / 2 :=
    Real.sq_sqrt (half_pos hpos).le
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  apply Complex.ext
  · rw [sq, Complex.mul_re, complexRightSqrt_re, complexRightSqrt_im, ← sq, ← sq, ha_sq,
      div_pow, mul_pow, ha_sq]
    field_simp [hpos.ne']; nlinarith
  · rw [sq, Complex.mul_im, complexRightSqrt_re, complexRightSqrt_im]
    field_simp [ha_pos.ne']; ring
/-- Pointwise continuity of `complexRightSqrt` on $\mathbb{C} \setminus (-\infty, 0]$. -/
theorem continuousAt_complexRightSqrt {z : ℂ} (hz : 0 < z.re ∨ z.im ≠ 0) :
    ContinuousAt complexRightSqrt z := by
  have ha : Continuous (fun w : ℂ ↦ Real.sqrt ((‖w‖ + w.re) / 2)) :=
    Real.continuous_sqrt.comp ((continuous_norm.add Complex.continuous_re).div_const 2)
  have him : ContinuousAt (fun w : ℂ ↦ w.im / (2 * Real.sqrt ((‖w‖ + w.re) / 2))) z :=
    Complex.continuous_im.continuousAt.div (continuous_const.mul ha).continuousAt
      (mul_ne_zero two_ne_zero (complexRightSqrt_re_pos hz).ne')
  rw [show complexRightSqrt = fun w : ℂ ↦ (Real.sqrt ((‖w‖ + w.re) / 2) : ℂ) +
      ((w.im / (2 * Real.sqrt ((‖w‖ + w.re) / 2)) : ℝ) : ℂ) * Complex.I from
    funext fun w ↦ (Complex.re_add_im (complexRightSqrt w)).symm]
  exact (Complex.continuous_ofReal.continuousAt.comp ha.continuousAt).add
    ((Complex.continuous_ofReal.continuousAt.comp him).mul continuousAt_const)

/-! ### Parametric stability lobe boundary and regenerative delay exactness -/

/-- Limiting stable axial depth of cut $b_{\lim} = -2\pi |\Lambda|^2 / (N_t k_t
\mathrm{Re}\,\Lambda)$. -/
noncomputable def lobeCritDepth (cut : CuttingConfig) (Λ : ℂ) : ℝ :=
  -2 * Real.pi * Complex.normSq Λ / ((cut.numFlutes : ℝ) * cut.kt * Λ.re)
theorem lobeCritDepth_def (cut : CuttingConfig) (Λ : ℂ) : lobeCritDepth cut Λ =
    -2 * Real.pi * Complex.normSq Λ / ((cut.numFlutes : ℝ) * cut.kt * Λ.re) := rfl
/-- Regenerative tooth-passing phase shift $\varepsilon(\Lambda) = \pi -
2\arctan(\mathrm{Im}\,\Lambda / \mathrm{Re}\,\Lambda)$. -/
noncomputable def lobePhase (Λ : ℂ) : ℝ := Real.pi - 2 * Real.arctan (Λ.im / Λ.re)
theorem lobePhase_def (Λ : ℂ) : lobePhase Λ = Real.pi - 2 * Real.arctan (Λ.im / Λ.re) := rfl
/-- Spindle speed $\Omega_k(\omega_c, \Lambda) = 60\omega_c / (N_t(\varepsilon(\Lambda) + 2\pi k))$
in rev/min on the $k$-th stability lobe. -/
noncomputable def lobeSpindleSpeed (cut : CuttingConfig) (k : ℕ) (ωc : ℝ) (Λ : ℂ) : ℝ :=
  60 * ωc / ((cut.numFlutes : ℝ) * (lobePhase Λ + 2 * Real.pi * (k : ℝ)))
theorem lobeSpindleSpeed_def (cut : CuttingConfig) (k : ℕ) (ωc : ℝ) (Λ : ℂ) :
    lobeSpindleSpeed cut k ωc Λ =
      60 * ωc / ((cut.numFlutes : ℝ) * (lobePhase Λ + 2 * Real.pi * (k : ℝ))) := rfl

/-- Strict positivity of `lobeCritDepth` for physical cutting parameters and $\mathrm{Re}\,\Lambda <
0$. -/
theorem lobeCritDepth_pos {cut : CuttingConfig} (hcut : cut.IsPhysical) {Λ : ℂ} (hΛ : Λ.re < 0) :
    0 < lobeCritDepth cut Λ := by
  rw [lobeCritDepth_def]
  have hnorm : 0 < Complex.normSq Λ := Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at hΛ
  have hNt : 0 < (cut.numFlutes : ℝ) := Nat.cast_pos.mpr (cut.numFlutes_pos hcut)
  exact div_pos_of_neg_of_neg (by nlinarith [Real.pi_pos])
    (mul_neg_of_pos_of_neg (mul_pos hNt (cut.kt_pos hcut)) hΛ)

/-- The regenerative phase shift `lobePhase Λ` lies strictly inside $(0, 2\pi)$. -/
theorem lobePhase_mem_Ioo (Λ : ℂ) : lobePhase Λ ∈ Set.Ioo 0 (2 * Real.pi) := by
  rw [lobePhase_def, Set.mem_Ioo]
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (Λ.im / Λ.re),
    Real.arctan_lt_pi_div_two (Λ.im / Λ.re)]

/-- Strict positivity of `lobeSpindleSpeed` for physical cutting parameters and $\omega_c > 0$. -/
theorem lobeSpindleSpeed_pos {cut : CuttingConfig} (hcut : cut.IsPhysical) (k : ℕ) {ωc : ℝ}
    (hωc : 0 < ωc) (Λ : ℂ) : 0 < lobeSpindleSpeed cut k ωc Λ := by
  rw [lobeSpindleSpeed_def]
  have hNt : 0 < (cut.numFlutes : ℝ) := Nat.cast_pos.mpr (cut.numFlutes_pos hcut)
  exact div_pos (by linarith) (mul_pos hNt
    (by linarith [(lobePhase_mem_Ioo Λ).1, show (0 : ℝ) ≤ 2 * Real.pi * k by positivity]))

private lemma one_sub_cexp_neg_I_lobePhase (Λ : ℂ) (k : ℕ) :
    1 - Complex.exp (-Complex.I * ((lobePhase Λ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) =
      ((2 / (1 + (Λ.im / Λ.re) ^ 2) : ℝ) : ℂ) *
        (1 + Complex.I * ((Λ.im / Λ.re : ℝ) : ℂ)) := by
  set κ : ℝ := Λ.im / Λ.re; set ψ : ℝ := Real.arctan κ
  have hexp_per :
      Complex.exp (Real.pi * Complex.I + (k : ℕ) * (2 * Real.pi * Complex.I)) = -1 := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
      one_pow, mul_one]
  rw [show -Complex.I * ((lobePhase Λ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
      ((2 * ψ : ℝ) : ℂ) * Complex.I - (Real.pi * Complex.I + (k : ℕ) * (2 * Real.pi * Complex.I))
      by rw [lobePhase_def]; push_cast; ring,
    Complex.exp_sub, hexp_per, div_neg, div_one, sub_neg_eq_add, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsq : Real.sqrt (1 + κ ^ 2) ^ 2 = 1 + κ ^ 2 := Real.sq_sqrt (by positivity)
  have hcos : Real.cos (2 * ψ) = 2 / (1 + κ ^ 2) - 1 := by
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, hsq]; ring
  have hsin : Real.sin (2 * ψ) = 2 * κ / (1 + κ ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan,
      show 2 * (κ / Real.sqrt (1 + κ ^ 2)) * (1 / Real.sqrt (1 + κ ^ 2)) =
        2 * κ / Real.sqrt (1 + κ ^ 2) ^ 2 by ring, hsq]
  rw [hcos, hsin]; push_cast; simp only [div_eq_mul_inv]; ring

/-- Exact regenerative delay identity: at tooth-passing period $T = 60 / (N_t \Omega_k(\omega_c,
\Lambda))$, $-\frac{N_t}{4\pi} b_{\lim} k_t (1 - e^{-i\omega_c T}) = \Lambda$. -/
theorem regenerative_factor_eq_lambda {cut : CuttingConfig} (hcut : cut.IsPhysical) (k : ℕ)
    {ωc : ℝ} (hωc : 0 < ωc) {Λ : ℂ} (hΛ : Λ.re < 0) :
    let T := 60 / ((cut.numFlutes : ℝ) * lobeSpindleSpeed cut k ωc Λ);
    -(((cut.numFlutes : ℝ) / (4 * Real.pi)) * lobeCritDepth cut Λ * cut.kt : ℂ) *
        (1 - Complex.exp (-Complex.I * ωc * T)) = Λ := by
  intro T
  have hNt : (cut.numFlutes : ℝ) ≠ 0 := (Nat.cast_pos.mpr (cut.numFlutes_pos hcut)).ne'
  have hkt : cut.kt ≠ 0 := (cut.kt_pos hcut).ne'
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hΛre : Λ.re ≠ 0 := hΛ.ne
  have hph : 0 < lobePhase Λ + 2 * Real.pi * (k : ℝ) := by
    linarith [(lobePhase_mem_Ioo Λ).1, show (0 : ℝ) ≤ 2 * Real.pi * k by positivity]
  have hωT : ωc * T = lobePhase Λ + 2 * Real.pi * (k : ℝ) := by
    dsimp [T]; rw [lobeSpindleSpeed_def]; field_simp [hNt, hωc.ne', hph.ne']
  rw [show -Complex.I * (ωc : ℂ) * (T : ℂ) =
      -Complex.I * ((lobePhase Λ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) by rw [← hωT]; push_cast; ring,
    one_sub_cexp_neg_I_lobePhase]
  set κ : ℝ := Λ.im / Λ.re
  have hκden : 1 + κ ^ 2 ≠ 0 := by positivity
  have hnormSq : Complex.normSq Λ = Λ.re ^ 2 * (1 + κ ^ 2) := by
    rw [Complex.normSq_apply]; dsimp [κ]; field_simp [hΛre]
  have hpref : -((cut.numFlutes : ℝ) / (4 * Real.pi)) * lobeCritDepth cut Λ * cut.kt =
      Λ.re * (1 + κ ^ 2) / 2 := by
    rw [lobeCritDepth_def, hnormSq]; field_simp [hNt, hkt, hπ, hΛre]; ring
  have hprod : (Λ.re * (1 + κ ^ 2) / 2) * (2 / (1 + κ ^ 2)) = Λ.re := by field_simp [hκden]
  calc
    -(((cut.numFlutes : ℝ) / (4 * Real.pi)) * lobeCritDepth cut Λ * cut.kt : ℂ) *
        (((2 / (1 + κ ^ 2) : ℝ) : ℂ) * (1 + Complex.I * (κ : ℂ)))
        = (((Λ.re * (1 + κ ^ 2) / 2) * (2 / (1 + κ ^ 2)) : ℝ) : ℂ) *
            (1 + Complex.I * (κ : ℂ)) := by rw [← hpref]; push_cast; ring
    _ = (Λ.re : ℂ) + ((Λ.re * κ : ℝ) : ℂ) * Complex.I := by rw [hprod]; push_cast; ring
    _ = Λ := by rw [mul_div_cancel₀ Λ.im hΛre, Complex.re_add_im]

/-- Exact characteristic determinant vanishing on the $k$-th parametric stability lobe boundary. -/
theorem regenerative_det_eq_zero_on_lobe {cut : CuttingConfig} {modal : PlanarModal}
    (hcut : cut.IsPhysical) (k : ℕ) {ωc : ℝ} (hωc : 0 < ωc) {Λ : ℂ} (hΛ : Λ.re < 0)
    (hdet : Matrix.det (1 + Λ • orientedTransferMatrix cut modal ωc) = 0) :
    let T := 60 / ((cut.numFlutes : ℝ) * lobeSpindleSpeed cut k ωc Λ);
    Matrix.det (1 + (-(((cut.numFlutes : ℝ) / (4 * Real.pi)) * lobeCritDepth cut Λ * cut.kt : ℂ) *
      (1 - Complex.exp (-Complex.I * ωc * T))) • orientedTransferMatrix cut modal ωc) = 0 := by
  intro T
  have hreg : -(((cut.numFlutes : ℝ) / (4 * Real.pi)) * lobeCritDepth cut Λ * cut.kt : ℂ) *
      (1 - Complex.exp (-Complex.I * ωc * T)) = Λ := regenerative_factor_eq_lambda hcut k hωc hΛ
  simpa only [hreg] using hdet

/-! ### Axisymmetric slot-milling closed form and continuum envelope -/

/-- Closed-form Altintas–Budak eigenvalue $\Lambda(\omega_c)$ for axisymmetric slot milling. -/
noncomputable def axisymSlotLambda (cut : CuttingConfig) (m : ModalMode) (ωc : ℝ) : ℂ :=
  ((m.stiffness / (Real.pi * (cut.kn ^ 2 + 1)) : ℝ) : ℂ) * ((cut.kn : ℂ) + Complex.I) *
    ((1 - (m.freqRatio ωc : ℂ) ^ 2) + Complex.I * (2 * m.dampingRatio * m.freqRatio ωc))
theorem axisymSlotLambda_def (cut : CuttingConfig) (m : ModalMode) (ωc : ℝ) :
    axisymSlotLambda cut m ωc = ((m.stiffness / (Real.pi * (cut.kn ^ 2 + 1)) : ℝ) : ℂ) *
      ((cut.kn : ℂ) + Complex.I) *
      ((1 - (m.freqRatio ωc : ℂ) ^ 2) + Complex.I * (2 * m.dampingRatio * m.freqRatio ωc)) := rfl
/-- Closed-form limiting axial depth of cut for axisymmetric slot milling at $\omega_c$. -/
noncomputable def axisymSlotCritDepth (cut : CuttingConfig) (m : ModalMode) (ωc : ℝ) : ℝ :=
  2 * m.stiffness / ((cut.numFlutes : ℝ) * cut.kt) * m.frfDenomSq ωc /
    (2 * m.dampingRatio * m.freqRatio ωc + cut.kn * (m.freqRatio ωc ^ 2 - 1))
theorem axisymSlotCritDepth_def (cut : CuttingConfig) (m : ModalMode) (ωc : ℝ) :
    axisymSlotCritDepth cut m ωc =
      2 * m.stiffness / ((cut.numFlutes : ℝ) * cut.kt) * m.frfDenomSq ωc /
        (2 * m.dampingRatio * m.freqRatio ωc + cut.kn * (m.freqRatio ωc ^ 2 - 1)) := rfl

private lemma dynamicFactor_eq_mk (m : ModalMode) (ω : ℝ) :
    (1 - (m.freqRatio ω : ℂ) ^ 2) + Complex.I * (2 * m.dampingRatio * m.freqRatio ω) =
      ⟨1 - m.freqRatio ω ^ 2, 2 * m.dampingRatio * m.freqRatio ω⟩ := by
  apply Complex.ext <;> simp [sq]
private lemma axisymSlotLambda_re (cut : CuttingConfig) (m : ModalMode) (ωc : ℝ) :
    (axisymSlotLambda cut m ωc).re = -(m.stiffness / (Real.pi * (cut.kn ^ 2 + 1))) *
      (2 * m.dampingRatio * m.freqRatio ωc + cut.kn * (m.freqRatio ωc ^ 2 - 1)) := by
  rw [axisymSlotLambda_def, dynamicFactor_eq_mk]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
private lemma axisymSlotLambda_im (cut : CuttingConfig) (m : ModalMode) (ωc : ℝ) :
    (axisymSlotLambda cut m ωc).im = (m.stiffness / (Real.pi * (cut.kn ^ 2 + 1))) *
      ((1 - m.freqRatio ωc ^ 2) + 2 * cut.kn * m.dampingRatio * m.freqRatio ωc) := by
  rw [axisymSlotLambda_def, dynamicFactor_eq_mk]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
private lemma normSq_axisymSlotLambda (cut : CuttingConfig) (m : ModalMode) (ωc : ℝ) :
    Complex.normSq (axisymSlotLambda cut m ωc) =
      m.stiffness ^ 2 * m.frfDenomSq ωc / (Real.pi ^ 2 * (cut.kn ^ 2 + 1)) := by
  rw [Complex.normSq_apply, axisymSlotLambda_re, axisymSlotLambda_im, ModalMode.frfDenomSq_def]
  have hkn : cut.kn ^ 2 + 1 ≠ 0 := by positivity
  field_simp [Real.pi_pos.ne', hkn]; ring

/-- `axisymSlotLambda` is an exact root of $\det(I + \Lambda G_0(\omega_c)) = 0$ for axisymmetric
full-immersion slot milling. -/
theorem det_one_add_axisymSlotLambda_smul_eq_zero {cut : CuttingConfig} {m : ModalMode}
    (hslot : cut.IsSlotMilling) (hm : m.IsPhysical) (ωc : ℝ) :
    Matrix.det (1 + axisymSlotLambda cut m ωc •
      orientedTransferMatrix cut (PlanarModal.axisymmetric m) ωc) = 0 := by
  rw [det_one_add_smul_orientedTransferMatrix, charA0_def, charA1_def,
    PlanarModal.axisymmetric_xMode, PlanarModal.axisymmetric_yMode,
    cut.alphaDet_of_isSlotMilling hslot, cut.alphaXX_of_isSlotMilling hslot,
    cut.alphaYY_of_isSlotMilling hslot]
  have hprod : axisymSlotLambda cut m ωc * m.modeFRF ωc =
      ((cut.kn : ℂ) + Complex.I) / ((Real.pi * (cut.kn ^ 2 + 1) : ℝ) : ℂ) := by
    rw [axisymSlotLambda_def, Complex.ofReal_div]
    linear_combination (((cut.kn : ℂ) + Complex.I) / ((Real.pi * (cut.kn ^ 2 + 1) : ℝ) : ℂ)) *
      m.mul_modeFRF_eq_one hm ωc
  rw [show ((Real.pi ^ 2 * (cut.kn ^ 2 + 1) : ℝ) : ℂ) * (m.modeFRF ωc * m.modeFRF ωc) *
        axisymSlotLambda cut m ωc ^ 2 + (((-Real.pi * cut.kn : ℝ) : ℂ) * m.modeFRF ωc +
        ((-Real.pi * cut.kn : ℝ) : ℂ) * m.modeFRF ωc) * axisymSlotLambda cut m ωc + 1 =
      ((Real.pi ^ 2 * (cut.kn ^ 2 + 1) : ℝ) : ℂ) * (axisymSlotLambda cut m ωc * m.modeFRF ωc) ^ 2 +
        ((-2 * Real.pi * cut.kn : ℝ) : ℂ) * (axisymSlotLambda cut m ωc * m.modeFRF ωc) + 1 by
      push_cast; ring, hprod]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hkn : ((cut.kn : ℂ) ^ 2 + 1) ≠ 0 := by
    simpa [Complex.ofReal_add, Complex.ofReal_pow] using
      (Complex.ofReal_ne_zero.mpr (by positivity : cut.kn ^ 2 + 1 ≠ 0))
  push_cast; field_simp [hπ, hkn]; linear_combination Complex.I_sq

/-- Above $\omega_n \le \omega_c$, `axisymSlotLambda` satisfies $\mathrm{Re}\,\Lambda < 0$. -/
theorem axisymSlotLambda_re_neg {cut : CuttingConfig} {m : ModalMode} (hcut : cut.IsPhysical)
    (hm : m.IsPhysical) {ωc : ℝ} (hω : m.angularNaturalFreq ≤ ωc) :
    (axisymSlotLambda cut m ωc).re < 0 := by
  rw [axisymSlotLambda_re]
  have hr1 : 1 ≤ m.freqRatio ωc := by
    rw [ModalMode.freqRatio_def]; exact (one_le_div (m.angularNaturalFreq_pos hm)).mpr hω
  have hpref : 0 < m.stiffness / (Real.pi * (cut.kn ^ 2 + 1)) :=
    div_pos (m.stiffness_pos hm) (mul_pos Real.pi_pos (by positivity))
  have hrsq : 0 ≤ m.freqRatio ωc ^ 2 - 1 := by nlinarith
  nlinarith [m.dampingRatio_pos hm, mul_nonneg (cut.kn_nonneg hcut) hrsq,
    show 0 < 2 * m.dampingRatio * m.freqRatio ωc + cut.kn * (m.freqRatio ωc ^ 2 - 1) by
      nlinarith [m.dampingRatio_pos hm, mul_nonneg (cut.kn_nonneg hcut) hrsq]]

/-- Exact reduction of `lobeCritDepth` on `axisymSlotLambda` to `axisymSlotCritDepth`. -/
theorem lobeCritDepth_axisymSlotLambda (cut : CuttingConfig) {m : ModalMode} (hm : m.IsPhysical)
    (ωc : ℝ) : lobeCritDepth cut (axisymSlotLambda cut m ωc) = axisymSlotCritDepth cut m ωc := by
  rw [lobeCritDepth_def, normSq_axisymSlotLambda, axisymSlotLambda_re, axisymSlotCritDepth_def]
  have hkn : cut.kn ^ 2 + 1 ≠ 0 := by positivity
  by_cases hden : (cut.numFlutes : ℝ) * cut.kt *
      (2 * m.dampingRatio * m.freqRatio ωc + cut.kn * (m.freqRatio ωc ^ 2 - 1)) = 0
  · rcases mul_eq_zero.mp hden with hNtkt | hD
    · rcases mul_eq_zero.mp hNtkt with hNt | hkt <;> [simp [hNt]; simp [hkt]]
    · simp [hD]
  · field_simp [(m.stiffness_pos hm).ne', Real.pi_pos.ne', hkn, left_ne_zero_of_mul hden,
      right_ne_zero_of_mul hden]
/-- Strict positivity of `axisymSlotCritDepth` for $\omega_n \le \omega_c$. -/
theorem axisymSlotCritDepth_pos {cut : CuttingConfig} {m : ModalMode} (hcut : cut.IsPhysical)
    (hm : m.IsPhysical) {ωc : ℝ} (hω : m.angularNaturalFreq ≤ ωc) :
    0 < axisymSlotCritDepth cut m ωc := by
  rw [← lobeCritDepth_axisymSlotLambda cut hm ωc]
  exact lobeCritDepth_pos hcut (axisymSlotLambda_re_neg hcut hm hω)

/-- Intermediate Value Theorem surjectivity: every positive spindle speed $\Omega > 0$ is attained
by at least one axisymmetric slot-milling lobe $k \in \mathbb{N}$ at some $\omega_c \ge
\omega_n$. -/
theorem exists_axisymSlot_lobe_at_spindleSpeed {cut : CuttingConfig} {m : ModalMode}
    (hcut : cut.IsPhysical) (hm : m.IsPhysical) {Ω : ℝ} (hΩ : 0 < Ω) :
    ∃ k : ℕ, ∃ ωc ≥ m.angularNaturalFreq,
      lobeSpindleSpeed cut k ωc (axisymSlotLambda cut m ωc) = Ω := by
  have hNt : 0 < (cut.numFlutes : ℝ) := Nat.cast_pos.mpr (cut.numFlutes_pos hcut)
  have hωn : 0 < m.angularNaturalFreq := m.angularNaturalFreq_pos hm
  obtain ⟨k, hk⟩ := exists_nat_gt (60 * m.angularNaturalFreq / (2 * Real.pi * cut.numFlutes * Ω))
  have hk_pos : 0 < (k : ℝ) := lt_trans (by positivity) hk
  let ωhi : ℝ := max m.angularNaturalFreq (Ω * (cut.numFlutes : ℝ) * (2 * Real.pi * (k + 1)) / 60)
  have hωle : m.angularNaturalFreq ≤ ωhi := le_max_left _ _
  let f : ℝ → ℝ := fun ωc ↦ lobeSpindleSpeed cut k ωc (axisymSlotLambda cut m ωc)
  have hfreq_c : Continuous (fun ωc ↦ m.freqRatio ωc) := by
    simp only [ModalMode.freqRatio_def]; fun_prop
  have hre_c : Continuous (fun ωc ↦ (axisymSlotLambda cut m ωc).re) := by
    simp only [axisymSlotLambda_re]; fun_prop
  have him_c : Continuous (fun ωc ↦ (axisymSlotLambda cut m ωc).im) := by
    simp only [axisymSlotLambda_im]; fun_prop
  have hph_c : ContinuousOn (fun ωc ↦ lobePhase (axisymSlotLambda cut m ωc))
      (Set.Icc m.angularNaturalFreq ωhi) :=
    continuousOn_const.sub (continuousOn_const.mul (Real.continuous_arctan.comp_continuousOn
      (him_c.continuousOn.div hre_c.continuousOn
        fun ωc hωc ↦ (axisymSlotLambda_re_neg hcut hm hωc.1).ne)))
  have hf_c : ContinuousOn f (Set.Icc m.angularNaturalFreq ωhi) :=
    (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.mul (hph_c.add continuousOn_const)) fun ωc _ ↦
      (mul_pos hNt (by linarith [(lobePhase_mem_Ioo (axisymSlotLambda cut m ωc)).1,
        show (0 : ℝ) ≤ 2 * Real.pi * k by positivity])).ne'
  have hflo : f m.angularNaturalFreq ≤ Ω := by
    have h1 : f m.angularNaturalFreq <
        60 * m.angularNaturalFreq / ((cut.numFlutes : ℝ) * (2 * Real.pi * k)) := by
      dsimp [f]; rw [lobeSpindleSpeed_def]
      exact div_lt_div_of_pos_left (by positivity) (by positivity) (mul_lt_mul_of_pos_left
        (by linarith [(lobePhase_mem_Ioo (axisymSlotLambda cut m m.angularNaturalFreq)).1]) hNt)
    have h2 : 60 * m.angularNaturalFreq / ((cut.numFlutes : ℝ) * (2 * Real.pi * k)) < Ω := by
      rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by positivity)).mp hk]
    exact (lt_trans h1 h2).le
  have hfhi : Ω ≤ f ωhi := by
    have hωhi_pos : 0 < ωhi := lt_of_lt_of_le hωn hωle
    have hden_pos : 0 < (cut.numFlutes : ℝ) *
        (lobePhase (axisymSlotLambda cut m ωhi) + 2 * Real.pi * k) :=
      mul_pos hNt (by linarith [(lobePhase_mem_Ioo (axisymSlotLambda cut m ωhi)).1,
        show (0 : ℝ) ≤ 2 * Real.pi * k by positivity])
    have h1 : 60 * ωhi / ((cut.numFlutes : ℝ) * (2 * Real.pi * (k + 1))) < f ωhi := by
      dsimp [f]; rw [lobeSpindleSpeed_def]
      exact div_lt_div_of_pos_left (by positivity) hden_pos (mul_lt_mul_of_pos_left
        (by nlinarith [Real.pi_pos, (lobePhase_mem_Ioo (axisymSlotLambda cut m ωhi)).2]) hNt)
    have h2 : Ω ≤ 60 * ωhi / ((cut.numFlutes : ℝ) * (2 * Real.pi * (k + 1))) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [le_max_right m.angularNaturalFreq
        (Ω * (cut.numFlutes : ℝ) * (2 * Real.pi * (k + 1)) / 60)]
    exact (lt_of_le_of_lt h2 h1).le
  obtain ⟨ωc, hωc_mem, hωc_eq⟩ := intermediate_value_Icc hωle hf_c ⟨hflo, hfhi⟩
  exact ⟨k, ωc, hωc_mem.1, hωc_eq⟩

private lemma scaleStiffness_freqRatio_eq (c : ℝ) (m : ModalMode) (ω : ℝ) :
    (m.scaleStiffness c).freqRatio ω = m.freqRatio ω := by
  rw [ModalMode.freqRatio_def, ModalMode.angularNaturalFreq_def,
    ModalMode.scaleStiffness_naturalFreq, ← ModalMode.angularNaturalFreq_def,
    ← ModalMode.freqRatio_def]
private lemma scaleNaturalFreq_freqRatio_eq {c : ℝ} (hc : 0 < c) (m : ModalMode) (ω : ℝ) :
    (m.scaleNaturalFreq c).freqRatio (c * ω) = m.freqRatio ω := by
  rw [ModalMode.freqRatio_def, ModalMode.angularNaturalFreq_def,
    ModalMode.scaleNaturalFreq_naturalFreq,
    show 2 * Real.pi * (c * m.naturalFreq) = c * (2 * Real.pi * m.naturalFreq) by ring,
    mul_div_mul_left _ _ hc.ne', ← ModalMode.angularNaturalFreq_def, ← ModalMode.freqRatio_def]
/-- Exact linear homogeneity of `axisymSlotCritDepth` under modal stiffness scaling. -/
theorem axisymSlotCritDepth_scaleStiffness (c : ℝ) (cut : CuttingConfig) (m : ModalMode) (ωc : ℝ) :
    axisymSlotCritDepth cut (m.scaleStiffness c) ωc = c * axisymSlotCritDepth cut m ωc := by
  rw [axisymSlotCritDepth_def, axisymSlotCritDepth_def, ModalMode.frfDenomSq_def,
    ModalMode.frfDenomSq_def, ModalMode.scaleStiffness_stiffness,
    ModalMode.scaleStiffness_dampingRatio, scaleStiffness_freqRatio_eq c m ωc]; ring
/-- Joint frequency-dilation invariance of `axisymSlotLambda`. -/
theorem axisymSlotLambda_scaleNaturalFreq {c : ℝ} (hc : 0 < c) (cut : CuttingConfig)
    (m : ModalMode) (ωc : ℝ) :
    axisymSlotLambda cut (m.scaleNaturalFreq c) (c * ωc) = axisymSlotLambda cut m ωc := by
  rw [axisymSlotLambda_def, axisymSlotLambda_def, ModalMode.scaleNaturalFreq_stiffness,
    ModalMode.scaleNaturalFreq_dampingRatio, scaleNaturalFreq_freqRatio_eq hc m ωc]
/-- Joint frequency-dilation invariance of `axisymSlotCritDepth`. -/
theorem axisymSlotCritDepth_scaleNaturalFreq {c : ℝ} (hc : 0 < c) (cut : CuttingConfig)
    (m : ModalMode) (ωc : ℝ) :
    axisymSlotCritDepth cut (m.scaleNaturalFreq c) (c * ωc) = axisymSlotCritDepth cut m ωc := by
  rw [axisymSlotCritDepth_def, axisymSlotCritDepth_def, ModalMode.frfDenomSq_def,
    ModalMode.frfDenomSq_def, ModalMode.scaleNaturalFreq_stiffness,
    ModalMode.scaleNaturalFreq_dampingRatio, scaleNaturalFreq_freqRatio_eq hc m ωc]
/-- Scaling natural frequency and chatter frequency by $c > 0$ scales lobe spindle speed by $c$. -/
theorem lobeSpindleSpeed_axisymSlotLambda_scaleNaturalFreq {c : ℝ} (hc : 0 < c)
    (cut : CuttingConfig) (k : ℕ) (m : ModalMode) (ωc : ℝ) :
    lobeSpindleSpeed cut k (c * ωc) (axisymSlotLambda cut (m.scaleNaturalFreq c) (c * ωc)) =
      c * lobeSpindleSpeed cut k ωc (axisymSlotLambda cut m ωc) := by
  rw [axisymSlotLambda_scaleNaturalFreq hc, lobeSpindleSpeed_def, lobeSpindleSpeed_def]; ring

/-! ### Continuous 2-DOF multi-lobe harmonic SLD evaluator -/

/-- Tooth-harmonic chatter frequency $\omega_{c,k}(\Omega) = (k + 3/4)(2\pi N_t \Omega / 60)$. -/
noncomputable def harmonicChatterFreq (cut : CuttingConfig) (k : ℕ) (Ω : ℝ) : ℝ :=
  ((k : ℝ) + 3 / 4) * (2 * Real.pi * (cut.numFlutes : ℝ) * Ω / 60)
theorem harmonicChatterFreq_def (cut : CuttingConfig) (k : ℕ) (Ω : ℝ) : harmonicChatterFreq cut k Ω
    = ((k : ℝ) + 3 / 4) * (2 * Real.pi * (cut.numFlutes : ℝ) * Ω / 60) := rfl
/-- Squared 2-DOF directional Frobenius receptance gain. -/
noncomputable def orientedGainSq (cut : CuttingConfig) (modal : PlanarModal) (ω : ℝ) : ℝ :=
  ((cut.alphaXX ^ 2 + cut.alphaYX ^ 2) * Complex.normSq (modal.xMode.modeFRF ω) +
    (cut.alphaXY ^ 2 + cut.alphaYY ^ 2) * Complex.normSq (modal.yMode.modeFRF ω)) / 2
theorem orientedGainSq_def (cut : CuttingConfig) (modal : PlanarModal) (ω : ℝ) :
    orientedGainSq cut modal ω =
      ((cut.alphaXX ^ 2 + cut.alphaYX ^ 2) * Complex.normSq (modal.xMode.modeFRF ω) +
        (cut.alphaXY ^ 2 + cut.alphaYY ^ 2) * Complex.normSq (modal.yMode.modeFRF ω)) / 2 := rfl
/-- 2-DOF directional Frobenius receptance gain $\sqrt{\mathrm{orientedGainSq}}$. -/
noncomputable def orientedGain (cut : CuttingConfig) (modal : PlanarModal) (ω : ℝ) : ℝ :=
  Real.sqrt (orientedGainSq cut modal ω)
theorem orientedGain_def (cut : CuttingConfig) (modal : PlanarModal) (ω : ℝ) :
    orientedGain cut modal ω = Real.sqrt (orientedGainSq cut modal ω) := rfl
/-- Single-lobe harmonic critical axial depth of cut $b_k(\Omega)$. -/
noncomputable def harmonicLobeDepth (cut : CuttingConfig) (k : ℕ) (modal : PlanarModal)
    (Ω : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.pi /
    ((cut.numFlutes : ℝ) * cut.kt * orientedGain cut modal (harmonicChatterFreq cut k Ω))
theorem harmonicLobeDepth_def (cut : CuttingConfig) (k : ℕ) (modal : PlanarModal) (Ω : ℝ) :
    harmonicLobeDepth cut k modal Ω = 2 * Real.sqrt 2 * Real.pi /
      ((cut.numFlutes : ℝ) * cut.kt * orientedGain cut modal (harmonicChatterFreq cut k Ω)) := rfl
/-- Multi-lobe stability envelope $b_{\lim}(\Omega) = \min_{0 \le k \le K} b_k(\Omega)$. -/
noncomputable def sldDepth (cut : CuttingConfig) (numLobes : ℕ) (modal : PlanarModal) (Ω : ℝ) : ℝ :=
  (Finset.range (numLobes + 1)).inf' Finset.nonempty_range_add_one
    (fun k ↦ harmonicLobeDepth cut k modal Ω)
theorem sldDepth_def (cut : CuttingConfig) (numLobes : ℕ) (modal : PlanarModal) (Ω : ℝ) :
    sldDepth cut numLobes modal Ω = (Finset.range (numLobes + 1)).inf'
      Finset.nonempty_range_add_one (fun k ↦ harmonicLobeDepth cut k modal Ω) := rfl
@[simp, grind =] theorem sldDepth_zero (cut : CuttingConfig) (modal : PlanarModal) (Ω : ℝ) :
    sldDepth cut 0 modal Ω = harmonicLobeDepth cut 0 modal Ω := by simp [sldDepth_def]

/-- Single-spindle-speed SLD evaluator on `EuclideanSpace ℝ (Fin 6)` via `planarModalEquiv`. -/
noncomputable def sldDepthVec (cut : CuttingConfig) (numLobes : ℕ) (Ω : ℝ)
    (v : EuclideanSpace ℝ (Fin 6)) : ℝ := sldDepth cut numLobes (planarModalEquiv.symm v) Ω
theorem sldDepthVec_def (cut : CuttingConfig) (numLobes : ℕ) (Ω : ℝ)
    (v : EuclideanSpace ℝ (Fin 6)) :
    sldDepthVec cut numLobes Ω v = sldDepth cut numLobes (planarModalEquiv.symm v) Ω := rfl
@[simp, grind =] theorem sldDepthVec_planarModalEquiv (cut : CuttingConfig) (numLobes : ℕ) (Ω : ℝ)
    (modal : PlanarModal) :
    sldDepthVec cut numLobes Ω (planarModalEquiv modal) = sldDepth cut numLobes modal Ω := by
  simp [sldDepthVec_def]
/-- Grid SLD evaluator mapping $v \in \mathbb{R}^6$ to $(b_1^*, \dots, b_n^*)$ across spindle
speeds $\Omega : \mathrm{Fin}\,n \to \mathbb{R}$. -/
noncomputable def sldDepthGrid {n : ℕ} (cut : CuttingConfig) (numLobes : ℕ) (Ω : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin 6)) : Fin n → ℝ :=
  fun i ↦ sldDepth cut numLobes (planarModalEquiv.symm v) (Ω i)
theorem sldDepthGrid_def {n : ℕ} (cut : CuttingConfig) (numLobes : ℕ) (Ω : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin 6)) :
    sldDepthGrid cut numLobes Ω v =
      fun i ↦ sldDepth cut numLobes (planarModalEquiv.symm v) (Ω i) := rfl
@[simp, grind =] theorem sldDepthGrid_apply {n : ℕ} (cut : CuttingConfig) (numLobes : ℕ)
    (Ω : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin 6)) (i : Fin n) :
    sldDepthGrid cut numLobes Ω v i = sldDepth cut numLobes (planarModalEquiv.symm v) (Ω i) := rfl

/-! ### Positivity, axisymmetric slot-milling agreement, scaling, and continuity -/

private lemma normSq_modeFRF_pos {m : ModalMode} (hm : m.IsPhysical) (ω : ℝ) :
    0 < Complex.normSq (m.modeFRF ω) :=
  Complex.normSq_pos.mpr (right_ne_zero_of_mul_eq_one (m.mul_modeFRF_eq_one hm ω))
/-- Strict positivity of `orientedGainSq` for physical cutting and planar modal parameters. -/
theorem orientedGainSq_pos {cut : CuttingConfig} {modal : PlanarModal} (hcut : cut.IsPhysical)
    (hmodal : modal.IsPhysical) (ω : ℝ) : 0 < orientedGainSq cut modal ω := by
  rw [orientedGainSq_def]
  have hx := normSq_modeFRF_pos (modal.xMode_isPhysical hmodal) ω
  have hy := normSq_modeFRF_pos (modal.yMode_isPhysical hmodal) ω
  have hcx : 0 ≤ cut.alphaXX ^ 2 + cut.alphaYX ^ 2 := by positivity
  have hcy : 0 ≤ cut.alphaXY ^ 2 + cut.alphaYY ^ 2 := by positivity
  have hdisj : 0 < cut.alphaXX ^ 2 + cut.alphaYX ^ 2 ∨ 0 < cut.alphaXY ^ 2 + cut.alphaYY ^ 2 := by
    by_contra! h; linarith [cut.directional_frobenius_pos hcut]
  rcases hdisj with ha | hb
  · exact half_pos (by nlinarith [mul_pos ha hx, mul_nonneg hcy hy.le])
  · exact half_pos (by nlinarith [mul_pos hb hy, mul_nonneg hcx hx.le])
/-- Strict positivity of `orientedGain` for physical cutting and planar modal parameters. -/
theorem orientedGain_pos {cut : CuttingConfig} {modal : PlanarModal} (hcut : cut.IsPhysical)
    (hmodal : modal.IsPhysical) (ω : ℝ) : 0 < orientedGain cut modal ω :=
  Real.sqrt_pos.mpr (orientedGainSq_pos hcut hmodal ω)
/-- Strict positivity of `harmonicLobeDepth` for physical cutting and planar modal parameters. -/
theorem harmonicLobeDepth_pos {cut : CuttingConfig} {modal : PlanarModal} (hcut : cut.IsPhysical)
    (hmodal : modal.IsPhysical) (k : ℕ) (Ω : ℝ) : 0 < harmonicLobeDepth cut k modal Ω := by
  rw [harmonicLobeDepth_def]
  exact div_pos (by positivity) (mul_pos
    (mul_pos (Nat.cast_pos.mpr (cut.numFlutes_pos hcut)) (cut.kt_pos hcut))
    (orientedGain_pos hcut hmodal _))
/-- Strict positivity of `sldDepth` for physical cutting and planar modal parameters. -/
theorem sldDepth_pos {cut : CuttingConfig} {modal : PlanarModal} (hcut : cut.IsPhysical)
    (hmodal : modal.IsPhysical) (numLobes : ℕ) (Ω : ℝ) :
    0 < sldDepth cut numLobes modal Ω := by
  rw [sldDepth_def, Finset.lt_inf'_iff]; exact fun k _ ↦ harmonicLobeDepth_pos hcut hmodal k Ω

/-- Exact evaluation of `orientedGain` for an axisymmetric mode under full-immersion slot milling:
$\mathrm{orientedGain}(\omega) = \pi\sqrt{k_n^2 + 1}\,\|G(\omega)\|$. -/
theorem orientedGain_axisymmetric_of_isSlotMilling {cut : CuttingConfig} (hslot : cut.IsSlotMilling)
    (m : ModalMode) (ω : ℝ) :
    orientedGain cut (PlanarModal.axisymmetric m) ω =
      Real.pi * Real.sqrt (cut.kn ^ 2 + 1) * ‖m.modeFRF ω‖ := by
  rw [orientedGain_def, orientedGainSq_def, PlanarModal.axisymmetric_xMode,
    PlanarModal.axisymmetric_yMode, cut.alphaColSqX_of_isSlotMilling hslot,
    cut.alphaColSqY_of_isSlotMilling hslot, Complex.normSq_eq_norm_sq,
    show (Real.pi ^ 2 * (cut.kn ^ 2 + 1) * ‖m.modeFRF ω‖ ^ 2 +
        Real.pi ^ 2 * (cut.kn ^ 2 + 1) * ‖m.modeFRF ω‖ ^ 2) / 2 =
      (Real.pi * Real.sqrt (cut.kn ^ 2 + 1) * ‖m.modeFRF ω‖) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring,
    Real.sqrt_sq (by positivity)]

/-- In axisymmetric slot milling, $\|\Lambda(\omega)\| = \mathrm{orientedGain}(\omega)^{-1}$. -/
theorem norm_axisymSlotLambda_eq_inv_orientedGain {cut : CuttingConfig} {m : ModalMode}
    (hslot : cut.IsSlotMilling) (hm : m.IsPhysical) (ω : ℝ) :
    ‖axisymSlotLambda cut m ω‖ = (orientedGain cut (PlanarModal.axisymmetric m) ω)⁻¹ := by
  rw [orientedGain_axisymmetric_of_isSlotMilling hslot]
  have hrec := congrArg Complex.normSq (m.mul_modeFRF_eq_one hm ω)
  rw [map_mul, map_one, map_mul, Complex.normSq_ofReal, dynamicFactor_eq_mk, Complex.normSq_apply,
    Complex.normSq_eq_norm_sq] at hrec
  dsimp only at hrec
  have hsq : ‖axisymSlotLambda cut m ω‖ ^ 2 =
      ((Real.pi * Real.sqrt (cut.kn ^ 2 + 1) * ‖m.modeFRF ω‖)⁻¹) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_axisymSlotLambda, inv_eq_one_div, div_pow, one_pow,
      mul_pow, mul_pow, Real.sq_sqrt (by positivity), ModalMode.frfDenomSq_def]
    have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hkn : cut.kn ^ 2 + 1 ≠ 0 := by positivity
    have hG : ‖m.modeFRF ω‖ ≠ 0 := fun h0 ↦ by simp [h0] at hrec
    field_simp [hπ, hkn, hG]; linear_combination hrec
  nlinarith [norm_nonneg (axisymSlotLambda cut m ω),
    show (0 : ℝ) ≤ (Real.pi * Real.sqrt (cut.kn ^ 2 + 1) * ‖m.modeFRF ω‖)⁻¹ by positivity]

/-- Exact agreement of `harmonicChatterFreq` and `harmonicLobeDepth` with (`lobePhase`,
`lobeSpindleSpeed`, `lobeCritDepth`) at canonical phase $-\pi / 4$ ($\mathrm{Im}\,\Lambda =
-\mathrm{Re}\,\Lambda > 0$) and $\|\Lambda\| = \mathrm{orientedGain}^{-1}$. -/
theorem harmonicLobe_eq_parametric_at_neg_quarter_pi {cut : CuttingConfig} {modal : PlanarModal}
    (hcut : cut.IsPhysical) (hmodal : modal.IsPhysical) (k : ℕ) (Ω : ℝ) {Λ : ℂ}
    (hre : Λ.re < 0) (him : Λ.im = -Λ.re)
    (hnorm : ‖Λ‖ = (orientedGain cut modal (harmonicChatterFreq cut k Ω))⁻¹) :
    lobePhase Λ = 3 * Real.pi / 2 ∧
      lobeSpindleSpeed cut k (harmonicChatterFreq cut k Ω) Λ = Ω ∧
      lobeCritDepth cut Λ = harmonicLobeDepth cut k modal Ω := by
  have hre_ne : Λ.re ≠ 0 := hre.ne
  have hphase : lobePhase Λ = 3 * Real.pi / 2 := by
    rw [lobePhase_def, him, neg_div_self hre_ne, Real.arctan_neg, Real.arctan_one]; ring
  have hNt : (cut.numFlutes : ℝ) ≠ 0 := (Nat.cast_pos.mpr (cut.numFlutes_pos hcut)).ne'
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hphk : 3 * Real.pi / 2 + 2 * Real.pi * (k : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < _).ne'
  have hspeed : lobeSpindleSpeed cut k (harmonicChatterFreq cut k Ω) Λ = Ω := by
    rw [lobeSpindleSpeed_def, hphase, harmonicChatterFreq_def]; field_simp [hNt, hπ, hphk]; ring
  have hnormSq : Complex.normSq Λ = 2 * Λ.re ^ 2 := by rw [Complex.normSq_apply, him]; ring
  have hnorm_re : ‖Λ‖ = -Real.sqrt 2 * Λ.re := by
    have hsq : ‖Λ‖ ^ 2 = (-Real.sqrt 2 * Λ.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hnormSq, mul_pow, neg_sq, Real.sq_sqrt zero_le_two]
    nlinarith [norm_nonneg Λ, mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (Real.sqrt_nonneg 2)) hre.le]
  have hgain : orientedGain cut modal (harmonicChatterFreq cut k Ω) ≠ 0 :=
    (orientedGain_pos hcut hmodal _).ne'
  have hkt : cut.kt ≠ 0 := (cut.kt_pos hcut).ne'
  refine ⟨hphase, hspeed, ?_⟩
  rw [lobeCritDepth_def, hnormSq, harmonicLobeDepth_def]
  have hre_gain : -Real.sqrt 2 * Λ.re *
      orientedGain cut modal (harmonicChatterFreq cut k Ω) = 1 := by
    rw [← hnorm_re, hnorm, inv_mul_cancel₀ hgain]
  field_simp [hNt, hkt, hre_ne, hgain]
  linear_combination Real.sqrt 2 * hre_gain +
    Λ.re * orientedGain cut modal (harmonicChatterFreq cut k Ω) * (Real.sq_sqrt zero_le_two)

private lemma orientedGain_scaleStiffness {c : ℝ} (hc : 0 < c) (cut : CuttingConfig)
    (modal : PlanarModal) (ω : ℝ) :
    orientedGain cut (modal.scaleStiffness c) ω = c⁻¹ * orientedGain cut modal ω := by
  have hcsq : Complex.normSq ((c : ℂ)⁻¹) = c⁻¹ ^ 2 := by rw [map_inv₀, Complex.normSq_ofReal]; ring
  have hgainSq : orientedGainSq cut (modal.scaleStiffness c) ω =
      c⁻¹ ^ 2 * orientedGainSq cut modal ω := by
    rw [orientedGainSq_def, orientedGainSq_def, PlanarModal.scaleStiffness_xMode,
      PlanarModal.scaleStiffness_yMode, ModalMode.scaleStiffness_modeFRF hc.ne',
      ModalMode.scaleStiffness_modeFRF hc.ne', map_mul, map_mul, hcsq]; ring
  rw [orientedGain_def, orientedGain_def, hgainSq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hc.le)]
private lemma harmonicLobeDepth_scaleStiffness {c : ℝ} (hc : 0 < c) (cut : CuttingConfig) (k : ℕ)
    (modal : PlanarModal) (Ω : ℝ) :
    harmonicLobeDepth cut k (modal.scaleStiffness c) Ω = c * harmonicLobeDepth cut k modal Ω := by
  rw [harmonicLobeDepth_def, harmonicLobeDepth_def, orientedGain_scaleStiffness hc]
  by_cases hden :
      (cut.numFlutes : ℝ) * cut.kt * orientedGain cut modal (harmonicChatterFreq cut k Ω) = 0
  · rcases mul_eq_zero.mp hden with hNtkt | hgain
    · rcases mul_eq_zero.mp hNtkt with hNt | hkt <;> [simp [hNt]; simp [hkt]]
    · simp [hgain]
  · field_simp [hc.ne', left_ne_zero_of_mul hden, right_ne_zero_of_mul hden]
private lemma finset_inf'_const_mul {α : Type*} (s : Finset α) (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (f : α → ℝ) : s.inf' hs (fun k ↦ c * f k) = c * s.inf' hs f := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.inf'_cons ht, Finset.inf'_cons ht, ih]
    exact (mul_min_of_nonneg (f a) (t.inf' ht f) hc).symm
/-- Exact linear stiffness homogeneity of the multi-lobe SLD envelope `sldDepth`. -/
theorem sldDepth_scaleStiffness {c : ℝ} (hc : 0 < c) (cut : CuttingConfig) (numLobes : ℕ)
    (modal : PlanarModal) (Ω : ℝ) :
    sldDepth cut numLobes (modal.scaleStiffness c) Ω = c * sldDepth cut numLobes modal Ω := by
  rw [sldDepth_def, sldDepth_def]; simp only [harmonicLobeDepth_scaleStiffness hc]
  exact finset_inf'_const_mul _ _ hc.le _
private lemma harmonicLobeDepth_scaleNaturalFreq {c : ℝ} (hc : 0 < c) (cut : CuttingConfig) (k : ℕ)
    (modal : PlanarModal) (Ω : ℝ) :
    harmonicLobeDepth cut k (modal.scaleNaturalFreq c) (c * Ω) =
      harmonicLobeDepth cut k modal Ω := by
  have hω : harmonicChatterFreq cut k (c * Ω) = c * harmonicChatterFreq cut k Ω := by
    rw [harmonicChatterFreq_def, harmonicChatterFreq_def]; ring
  rw [harmonicLobeDepth_def, harmonicLobeDepth_def, hω, orientedGain_def, orientedGain_def,
    orientedGainSq_def, orientedGainSq_def, PlanarModal.scaleNaturalFreq_xMode,
    PlanarModal.scaleNaturalFreq_yMode, ModalMode.scaleNaturalFreq_modeFRF hc,
    ModalMode.scaleNaturalFreq_modeFRF hc]
/-- Exact natural-frequency / spindle-speed covariance of `sldDepth`: rescaling $(f_{nx}, f_{ny})$
by $c > 0$ dilates the SLD horizontally in spindle speed by $c$ without altering limiting depths. -/
theorem sldDepth_scaleNaturalFreq {c : ℝ} (hc : 0 < c) (cut : CuttingConfig) (numLobes : ℕ)
    (modal : PlanarModal) (Ω : ℝ) :
    sldDepth cut numLobes (modal.scaleNaturalFreq c) (c * Ω) = sldDepth cut numLobes modal Ω := by
  rw [sldDepth_def, sldDepth_def]; simp only [harmonicLobeDepth_scaleNaturalFreq hc]
/-- In full-immersion slot milling, `sldDepth` is invariant under exchanging `xMode` and `yMode`. -/
theorem sldDepth_swap_of_isSlotMilling {cut : CuttingConfig} (hslot : cut.IsSlotMilling)
    (numLobes : ℕ) (modal : PlanarModal) (Ω : ℝ) :
    sldDepth cut numLobes ⟨modal.yMode, modal.xMode⟩ Ω = sldDepth cut numLobes modal Ω := by
  have hlobe : ∀ k, harmonicLobeDepth cut k ⟨modal.yMode, modal.xMode⟩ Ω =
      harmonicLobeDepth cut k modal Ω := fun k ↦ by
    rw [harmonicLobeDepth_def, harmonicLobeDepth_def, orientedGain_def, orientedGain_def,
      orientedGainSq_def, orientedGainSq_def, cut.alphaColSqX_of_isSlotMilling hslot,
      cut.alphaColSqY_of_isSlotMilling hslot, add_comm]
  rw [sldDepth_def, sldDepth_def]; simp only [hlobe]
private lemma continuousOn_finset_inf' {E α : Type*} [TopologicalSpace E] (s : Finset α)
    (hs : s.Nonempty) {U : Set E} {f : α → E → ℝ} (hf : ∀ k ∈ s, ContinuousOn (f k) U) :
    ContinuousOn (fun x ↦ s.inf' hs (fun k ↦ f k x)) U := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have heq : (fun x ↦ (t.cons a hat).inf' (Finset.cons_nonempty hat) (fun k ↦ f k x)) =
        fun x ↦ min (f a x) (t.inf' ht (fun k ↦ f k x)) := funext fun _ ↦ Finset.inf'_cons ht _
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).inf (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

/-- Parameter-space continuity of `sldDepthVec` on $\{v \in \mathbb{R}^6 \mid \forall j,\, 0 <
v_j\}$. -/
theorem continuousOn_sldDepthVec {cut : CuttingConfig} (hcut : cut.IsPhysical) (numLobes : ℕ)
    (Ω : ℝ) : ContinuousOn (sldDepthVec cut numLobes Ω)
      {v : EuclideanSpace ℝ (Fin 6) | ∀ j : Fin 6, 0 < v j} := by
  let U : Set (EuclideanSpace ℝ (Fin 6)) := {v | ∀ j : Fin 6, 0 < v j}
  refine continuousOn_finset_inf' (Finset.range (numLobes + 1)) Finset.nonempty_range_add_one
    fun k _ ↦ ?_
  let ω := harmonicChatterFreq cut k Ω
  have hx := (continuous_norm.pow 2).comp_continuousOn
    (continuousOn_planarModalEquiv_symm_xMode_modeFRF ω)
  have hy := (continuous_norm.pow 2).comp_continuousOn
    (continuousOn_planarModalEquiv_symm_yMode_modeFRF ω)
  have hgainSq : ContinuousOn (fun v ↦ orientedGainSq cut (planarModalEquiv.symm v) ω) U := by
    rw [show (fun v ↦ orientedGainSq cut (planarModalEquiv.symm v) ω) =
        fun v ↦ ((cut.alphaXX ^ 2 + cut.alphaYX ^ 2) *
          ‖(planarModalEquiv.symm v).xMode.modeFRF ω‖ ^ 2 + (cut.alphaXY ^ 2 + cut.alphaYY ^ 2) *
          ‖(planarModalEquiv.symm v).yMode.modeFRF ω‖ ^ 2) / 2 from
      funext fun v ↦ by simp [orientedGainSq_def, Complex.normSq_eq_norm_sq]]
    exact ((continuousOn_const.mul hx).add (continuousOn_const.mul hy)).div_const 2
  have hNt : 0 < (cut.numFlutes : ℝ) := Nat.cast_pos.mpr (cut.numFlutes_pos hcut)
  refine continuousOn_const.div (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
    hgainSq)) fun v hv ↦ ?_
  exact (mul_pos (mul_pos hNt (cut.kt_pos hcut))
    (orientedGain_pos hcut ((isPhysical_planarModalEquiv_symm_iff v).mpr hv) ω)).ne'
/-- Parameter-space continuity of the grid SLD map `sldDepthGrid` on $\{v \in \mathbb{R}^6 \mid
\forall j,\, 0 < v_j\}$ for any physical cutting configuration. -/
theorem continuousOn_sldDepthGrid {n : ℕ} {cut : CuttingConfig} (hcut : cut.IsPhysical)
    (numLobes : ℕ) (Ω : Fin n → ℝ) : ContinuousOn (sldDepthGrid cut numLobes Ω)
      {v : EuclideanSpace ℝ (Fin 6) | ∀ j : Fin 6, 0 < v j} :=
  continuousOn_pi.mpr fun i ↦ continuousOn_sldDepthVec hcut numLobes (Ω i)

/-! ### Benchmark instantiations on synthetic and Eynian milling datasets -/

/-- Strict positivity of `sldDepth` on Synthetic Examples 1 and 3. -/
theorem synthetic_benchmarks_sldDepth_pos (numLobes : ℕ) (Ω : ℝ) :
    0 < sldDepth ex1Cutting numLobes ex1TargetModal Ω ∧
      0 < sldDepth ex3Cutting numLobes ex3TargetModal Ω :=
  ⟨sldDepth_pos ex1Cutting_isPhysical ex1TargetModal_isPhysical numLobes Ω,
    sldDepth_pos ex3Cutting_isPhysical ex3TargetModal_isPhysical numLobes Ω⟩
/-- Eynian in-process natural-frequency reduction ($4103.4\,\mathrm{Hz} < 4182\,\mathrm{Hz}$)
shifts the stability lobe diagram strictly leftward in spindle speed ($c\Omega < \Omega$ for every
$\Omega > 0$) while preserving the limiting depth at the rescaled speed. -/
theorem eynian_inProcess_leftward_shift (numLobes : ℕ) (modal : PlanarModal) {Ω : ℝ} (hΩ : 0 < Ω) :
    let c := eynianNewtonMode.naturalFreq / (eynianIdleMode 1).xMode.naturalFreq
    0 < c ∧ c * Ω < Ω ∧ sldDepth eynianCutting numLobes (modal.scaleNaturalFreq c) (c * Ω) =
      sldDepth eynianCutting numLobes modal Ω := by
  intro c
  have hfn_idle := (eynianIdleMode 1).xMode.naturalFreq_pos (eynianIdleMode_isPhysical 1).1
  have hc_pos : 0 < c :=
    div_pos (eynianNewtonMode.naturalFreq_pos eynianNewtonMode_isPhysical) hfn_idle
  exact ⟨hc_pos,
    mul_lt_of_lt_one_left hΩ ((div_lt_one hfn_idle).mpr eynianNewtonMode_naturalFreq_lt),
    sldDepth_scaleNaturalFreq hc_pos eynianCutting numLobes modal Ω⟩
end Papers.arxiv_2407_10202
