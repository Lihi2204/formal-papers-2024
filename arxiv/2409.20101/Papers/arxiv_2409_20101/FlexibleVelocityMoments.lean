module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Raghurama Rao, K. S. Shrinath, Ankit
   Ruhi, Veeredhi Vasudeva Rao, "A Flexible Velocity Boltzmann Scheme for Convection-Diffusion
   Equations", arXiv:2409.20101, https://arxiv.org/abs/2409.20101. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.NumericalAnalysis.FiniteVolume.KineticFlux
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Flexible Velocity Boltzmann Moments, Gaussian Integrals, and Upwind Split Fluxes

This module formalizes the kinetic moment foundations of `arXiv:2409.20101v1`
(`TV-KFDS_V1.1.tex`, Sections 2, 3.1--3.4, Appendix A, and Appendix B) under standard Lean
axioms, stated directly on canonical `MeasureTheory`, `Matrix`, `TauCeti.PDE`, and
`NumericalAnalysis.FiniteVolume` carriers:

1. **Gaussian velocity moments and Dirac sifting (Appendix A)**:
   full-line and half-line Gaussian integrals `gaussianMomentFull`, `gaussianMomentPos`, and
   `gaussianMomentNeg`, parity decomposition `gaussianMomentNeg_eq_neg_one_pow_mul`, exact
   evaluations for orders $n = 0, 1, 2, 3, 4$, a counterexample noting the duplicated
   $J_1, J_2$ subscript typo on lines 2366--2367, and Dirac sifting, normalization, linear
   pushforward scaling `map_mul_dirac`, and rescaled integral identity `dirac_rescaling_integral`
   on `MeasureTheory.Measure.dirac`.
2. **Continuous BGK scalar Maxwellian moments (Sections 2 and 3.1)**:
   the BGK collision term `bgkCollision` and its vanishing zeroth moment
   `integral_bgkCollision_eq_zero`, proof that the unit-variance Gaussian kernel
   `unitGaussianKernel` satisfies `NumericalAnalysis.FiniteVolume.IsKineticKernel`, the scalar
   Maxwellian `scalarMaxwellian` bridged to `gibbsMaxwellian`, exact zeroth and first Lebesgue
   moments, the drift relation $\tilde{u} = g(u) / u$ (`effectiveDrift`), specialization to
   `TauCeti.PDE.burgersFlux`, and classical conservation recovery
   `isClassicalConservationSolution_of_boltzmann_moments` with linear-advection Maxwellian
   witnesses.
3. **Two-velocity Dirac equilibria and flexible-velocity Boltzmann moments (Sections 3.2--3.4,
   Appendix B, and Appendix C viscous moments)**:
   Dirac two-velocity moments `twoVelDiracMoment`, unique asymmetric two-velocity equilibrium
   `twoVelEquilibriumGen`, symmetric flexible-velocity equilibrium `fvEquilibrium`, diagonal
   velocity matrices `fvVelMatrix`, `fvVelMatrixAbs`, `fvVelMatrixPos`, `fvVelMatrixNeg`, the
   summation moment functional `fvMoment`, viscous correction `fvViscousEquilibrium` and
   discrete Chapman--Enskog distribution `fvChapmanEnskog`, split macroscopic fluxes
   `fvSplitFluxPos` and `fvSplitFluxNeg`, constant- and variable-velocity conservation recovery
   (`isClassicalConservationSolution_of_fvEquilibrium`,
   `isClassicalConservationSolution_of_fvEquilibrium_var`, and witnesses), and the
   kinetic/macroscopic upwind interface fluxes `kfdsKineticFlux` and `kfdsInterfaceFlux`
   bridged to `laxFriedrichsFlux` and `rusanovFlux`.

## Main declarations

* `Papers.arxiv_2409_20101.gaussianMomentFull`, `gaussianMomentPos`, `gaussianMomentNeg`,
  `dirac_rescaling_integral`
* `Papers.arxiv_2409_20101.unitGaussianKernel`, `isKineticKernel_unitGaussianKernel`,
  `scalarMaxwellian`, `effectiveDrift`, `integral_bgkCollision_eq_zero`,
  `isClassicalConservationSolution_of_boltzmann_moments`
* `Papers.arxiv_2409_20101.twoVelEquilibriumGen`, `fvEquilibrium`, `fvMoment`,
  `fvVelMatrix`, `fvVelMatrixPos`, `fvVelMatrixNeg`, `fvVelMatrixAbs`,
  `isClassicalConservationSolution_of_fvEquilibrium_var`
* `Papers.arxiv_2409_20101.fvViscousEquilibrium`, `fvChapmanEnskog`,
  `fvSplitFluxPos`, `fvSplitFluxNeg`, `kfdsKineticFlux`, `kfdsInterfaceFlux`

## Source correspondence

* `TV-KFDS_V1.1.tex` (`arXiv:2409.20101v1`):
  * Sections 2 and 3.1 (lines 117--218, `\label{BE_as_moments}`, `\label{1D_BE_for_scalar}`,
    `\label{1D_moments_scalar}`): `bgkCollision`, `integral_bgkCollision_eq_zero`,
    `isClassicalConservationSolution_of_boltzmann_moments`, `scalarMaxwellian`, `effectiveDrift`.
  * Sections 3.2--3.3 (lines 220--372, `\label{simple_DVs_1D_scalar}`, `\label{DVBE_1D_scalar}`,
    `\label{disc_defns}`, `\label{P_moment_scalar}`): `twoVelDiracMoment`, `twoVelEquilibriumGen`,
    `fvEquilibrium`, `fvVelMatrix`, `fvMoment`, `isClassicalConservationSolution_of_fvEquilibrium`,
    `isClassicalConservationSolution_of_fvEquilibrium_var`,
    `isClassicalConservationSolution_of_fvEquilibrium_witness`.
  * Section 3.4 & Appendix B (lines 373--514, 2393--2418, `\label{DV_splitting_1D_2VM}`,
    `\label{mod_lambda}`, `\label{2Vel_KFDS}`): `fvVelMatrixPos`, `fvVelMatrixNeg`,
    `fvVelMatrixAbs`, `fvSplitFluxPos`, `fvSplitFluxNeg`, `kfdsKineticFlux`, `kfdsInterfaceFlux`.
  * Appendix A (lines 2347--2390): `gaussianMomentFull`, `gaussianMomentPos`,
    `gaussianMomentNeg`, `integral_dirac_sifting`, `map_mul_dirac`, `dirac_rescaling_integral`.
  * Appendix C moments (lines 2575--2648): `fvViscousEquilibrium`, `fvChapmanEnskog` and moment
    identities.

## Source discrepancies

* Appendix A, Table of Integrals (`TV-KFDS_V1.1.tex`, lines 2366--2367, `arXiv:2409.20101v1`):
  the fourth and fifth rows print $J_1, J_1^+$ and $J_2 = \frac{3}{4}\sqrt{\pi},
  J_2^+ = \frac{3}{8}\sqrt{\pi}$ in place of $J_3, J_3^+$ and $J_4, J_4^+$
  (recorded in `gaussianMomentFull_two_ne_three_quarters_sqrt_pi` and repaired in
  `gaussianMomentFull_three`, `gaussianMomentPos_three`, `gaussianMomentFull_four`,
  `gaussianMomentPos_four`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_20101

open Filter MeasureTheory Set Matrix NumericalAnalysis.FiniteVolume TauCeti.PDE
open scoped Real Topology

/-! ### 1. Appendix A: Gaussian Moment Integrals and Dirac Measure Identities -/

/-- Full-line Gaussian velocity moment $J_n = \int_{-\infty}^{\infty} w^n e^{-w^2}\,dw$. -/
def gaussianMomentFull (n : ℕ) : ℝ := ∫ w : ℝ, w ^ n * Real.exp (-w ^ 2)

/-- Positive half-line Gaussian moment $J_n^+ = \int_0^{\infty} w^n e^{-w^2}\,dw$. -/
def gaussianMomentPos (n : ℕ) : ℝ := ∫ w in Ioi (0 : ℝ), w ^ n * Real.exp (-w ^ 2)

/-- Negative half-line Gaussian moment $J_n^- = \int_{-\infty}^0 w^n e^{-w^2}\,dw$. -/
def gaussianMomentNeg (n : ℕ) : ℝ := ∫ w in Iio (0 : ℝ), w ^ n * Real.exp (-w ^ 2)

theorem gaussianMomentFull_def (n : ℕ) :
    gaussianMomentFull n = ∫ w : ℝ, w ^ n * Real.exp (-w ^ 2) := rfl
theorem gaussianMomentPos_def (n : ℕ) :
    gaussianMomentPos n = ∫ w in Ioi (0 : ℝ), w ^ n * Real.exp (-w ^ 2) := rfl
theorem gaussianMomentNeg_def (n : ℕ) :
    gaussianMomentNeg n = ∫ w in Iio (0 : ℝ), w ^ n * Real.exp (-w ^ 2) := rfl

private lemma integrable_pow_mul_exp_neg_sq (n : ℕ) :
    Integrable (fun w : ℝ ↦ w ^ n * Real.exp (-w ^ 2)) volume := by
  have hs : (-1 : ℝ) < (n : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  exact (integrable_rpow_mul_exp_neg_mul_sq one_pos hs).congr
    (Filter.Eventually.of_forall fun w ↦ by simp)

private lemma integrableOn_Ioi_pow_mul_exp_neg_sq (n : ℕ) :
    IntegrableOn (fun w : ℝ ↦ w ^ n * Real.exp (-w ^ 2)) (Ioi 0) volume :=
  (integrable_pow_mul_exp_neg_sq n).integrableOn

private lemma tendsto_pow_mul_exp_neg_sq_atTop (n : ℕ) :
    Tendsto (fun w : ℝ ↦ w ^ n * Real.exp (-w ^ 2)) atTop (𝓝 0) := by
  have h := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg one_pos (n : ℝ)).tendsto_zero_of_tendsto
    (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))
  exact h.congr' (Filter.eventually_atTop.mpr ⟨0, fun w _ ↦ by simp⟩)

/-- Decomposition $J_n^+ + J_n^- = J_n$ of the full Gaussian moment into positive and negative
half-line integrals. -/
theorem gaussianMomentPos_add_gaussianMomentNeg (n : ℕ) :
    gaussianMomentPos n + gaussianMomentNeg n = gaussianMomentFull n := by
  rw [gaussianMomentPos_def, gaussianMomentNeg_def, gaussianMomentFull_def,
    setIntegral_congr_set Ioi_ae_eq_Ici, ← compl_Ici]
  exact integral_add_compl measurableSet_Ici (integrable_pow_mul_exp_neg_sq n)

/-- Parity relation $J_n^- = (-1)^n J_n^+$ relating the negative and positive half-line Gaussian
moments. -/
theorem gaussianMomentNeg_eq_neg_one_pow_mul (n : ℕ) :
    gaussianMomentNeg n = (-1 : ℝ) ^ n * gaussianMomentPos n := by
  rw [gaussianMomentNeg_def, gaussianMomentPos_def, ← integral_indicator measurableSet_Iio,
    ← integral_indicator measurableSet_Ioi]
  have hneg : (∫ w : ℝ, (Iio (0 : ℝ)).indicator (fun x ↦ x ^ n * Real.exp (-x ^ 2)) w) =
      ∫ w : ℝ, (Iio (0 : ℝ)).indicator (fun x ↦ x ^ n * Real.exp (-x ^ 2)) (-w) := by
    symm
    simpa [div_neg, div_one] using Measure.integral_comp_div
      ((Iio (0 : ℝ)).indicator (fun x : ℝ ↦ x ^ n * Real.exp (-x ^ 2))) (-1 : ℝ)
  rw [hneg, ← integral_const_mul]
  congr 1; funext w
  by_cases hw : (0 : ℝ) < w
  · have hnw : -w < 0 := neg_lt_zero.mpr hw
    rw [indicator_of_mem hnw, indicator_of_mem hw, neg_sq, neg_pow w n, mul_assoc]
  · have hnw : ¬ (-w < 0) := fun h ↦ hw (neg_lt_zero.mp h)
    rw [indicator_of_notMem hnw, indicator_of_notMem hw, mul_zero]

/-- Full-line Gaussian moment in terms of the positive half-line moment:
$J_n = (1 + (-1)^n) J_n^+$. -/
theorem gaussianMomentFull_eq_one_add_pow_mul_pos (n : ℕ) :
    gaussianMomentFull n = (1 + (-1 : ℝ) ^ n) * gaussianMomentPos n := by
  rw [← gaussianMomentPos_add_gaussianMomentNeg, gaussianMomentNeg_eq_neg_one_pow_mul]; ring

/-- Zeroth positive half-line Gaussian moment: $J_0^+ = \frac{1}{2}\sqrt{\pi}$. -/
theorem gaussianMomentPos_zero : gaussianMomentPos 0 = (1 / 2) * Real.sqrt Real.pi := by
  rw [gaussianMomentPos_def]
  have h := integral_gaussian_Ioi 1
  simp only [neg_one_mul, div_one] at h
  simp only [pow_zero, one_mul, h]; ring

/-- Zeroth full-line Gaussian moment: $J_0 = \sqrt{\pi}$. -/
theorem gaussianMomentFull_zero : gaussianMomentFull 0 = Real.sqrt Real.pi := by
  rw [gaussianMomentFull_eq_one_add_pow_mul_pos, gaussianMomentPos_zero]; ring

/-- First positive half-line Gaussian moment: $J_1^+ = \frac{1}{2}$. -/
theorem gaussianMomentPos_one : gaussianMomentPos 1 = 1 / 2 := by
  rw [gaussianMomentPos_def]
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun w : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-w ^ 2))
        (x ^ 1 * Real.exp (-x ^ 2)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun w : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-w ^ 2))
        (-(1 / 2 : ℝ) * (Real.exp (-x ^ 2) * -(2 * x ^ (2 - 1)))) x :=
      (((hasDerivAt_pow 2 x).neg).exp).const_mul (-(1 / 2 : ℝ))
    exact h1.congr_deriv (by ring)
  have hlim : Tendsto (fun w : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-w ^ 2)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_mul_exp_neg_sq_atTop 0
    simp only [pow_zero, one_mul] at h0
    simpa using h0.const_mul (-(1 / 2 : ℝ))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_Ioi_pow_mul_exp_neg_sq 1) hlim]
  norm_num

/-- First full-line Gaussian moment vanishes by oddness: $J_1 = 0$. -/
theorem gaussianMomentFull_one : gaussianMomentFull 1 = 0 := by
  rw [gaussianMomentFull_eq_one_add_pow_mul_pos]; ring

/-- Second positive half-line Gaussian moment: $J_2^+ = \frac{1}{4}\sqrt{\pi}$. -/
theorem gaussianMomentPos_two : gaussianMomentPos 2 = (1 / 4) * Real.sqrt Real.pi := by
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun w : ℝ ↦ -(1 / 2 : ℝ) * (w ^ 1 * Real.exp (-w ^ 2)))
        ((-(1 / 2 : ℝ)) * (x ^ 0 * Real.exp (-x ^ 2)) + x ^ 2 * Real.exp (-x ^ 2)) x :=
    fun x _ ↦ by
      have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-w ^ 2))
          (Real.exp (-x ^ 2) * -(2 * x ^ (2 - 1))) x := ((hasDerivAt_pow 2 x).neg).exp
      exact (((hasDerivAt_pow 1 x).mul hexp).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  have hint : IntegrableOn
      (fun x : ℝ ↦ (-(1 / 2 : ℝ)) * (x ^ 0 * Real.exp (-x ^ 2)) + x ^ 2 * Real.exp (-x ^ 2))
      (Ioi 0) volume :=
    ((integrableOn_Ioi_pow_mul_exp_neg_sq 0).const_mul _).add
      (integrableOn_Ioi_pow_mul_exp_neg_sq 2)
  have hlim : Tendsto (fun w : ℝ ↦ -(1 / 2 : ℝ) * (w ^ 1 * Real.exp (-w ^ 2))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_sq_atTop 1).const_mul (-(1 / 2 : ℝ))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  rw [integral_add ((integrableOn_Ioi_pow_mul_exp_neg_sq 0).const_mul _)
    (integrableOn_Ioi_pow_mul_exp_neg_sq 2), integral_const_mul, ← gaussianMomentPos_def,
    ← gaussianMomentPos_def, gaussianMomentPos_zero] at hftc
  norm_num at hftc; linarith

/-- Second full-line Gaussian moment: $J_2 = \frac{1}{2}\sqrt{\pi}$. -/
theorem gaussianMomentFull_two : gaussianMomentFull 2 = (1 / 2) * Real.sqrt Real.pi := by
  rw [gaussianMomentFull_eq_one_add_pow_mul_pos, gaussianMomentPos_two]; ring

/-- Third positive half-line Gaussian moment: $J_3^+ = \frac{1}{2}$
(printed with subscript $J_1^+$ on line 2366 of Appendix A). -/
theorem gaussianMomentPos_three : gaussianMomentPos 3 = 1 / 2 := by
  rw [gaussianMomentPos_def]
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun w : ℝ ↦ -(1 / 2 : ℝ) * (w ^ 2 * Real.exp (-w ^ 2) + Real.exp (-w ^ 2)))
        (x ^ 3 * Real.exp (-x ^ 2)) x := fun x _ ↦ by
    have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-w ^ 2))
        (Real.exp (-x ^ 2) * -(2 * x ^ (2 - 1))) x := ((hasDerivAt_pow 2 x).neg).exp
    exact ((((hasDerivAt_pow 2 x).mul hexp).add hexp).const_mul (-(1 / 2 : ℝ))).congr_deriv
      (by ring)
  have hlim : Tendsto (fun w : ℝ ↦ -(1 / 2 : ℝ) * (w ^ 2 * Real.exp (-w ^ 2) + Real.exp (-w ^ 2)))
      atTop (𝓝 0) := by
    have h0 := tendsto_pow_mul_exp_neg_sq_atTop 0
    simp only [pow_zero, one_mul] at h0
    simpa using ((tendsto_pow_mul_exp_neg_sq_atTop 2).add h0).const_mul (-(1 / 2 : ℝ))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_Ioi_pow_mul_exp_neg_sq 3) hlim]
  norm_num

/-- Third full-line Gaussian moment vanishes by oddness: $J_3 = 0$. -/
theorem gaussianMomentFull_three : gaussianMomentFull 3 = 0 := by
  rw [gaussianMomentFull_eq_one_add_pow_mul_pos]; ring

/-- Fourth positive half-line Gaussian moment: $J_4^+ = \frac{3}{8}\sqrt{\pi}$
(printed with subscript $J_2^+$ on line 2367 of Appendix A). -/
theorem gaussianMomentPos_four : gaussianMomentPos 4 = (3 / 8) * Real.sqrt Real.pi := by
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun w : ℝ ↦ -(1 / 2 : ℝ) * (w ^ 3 * Real.exp (-w ^ 2)))
        ((-(3 / 2 : ℝ)) * (x ^ 2 * Real.exp (-x ^ 2)) + x ^ 4 * Real.exp (-x ^ 2)) x :=
    fun x _ ↦ by
      have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-w ^ 2))
          (Real.exp (-x ^ 2) * -(2 * x ^ (2 - 1))) x := ((hasDerivAt_pow 2 x).neg).exp
      exact (((hasDerivAt_pow 3 x).mul hexp).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  have hint : IntegrableOn
      (fun x : ℝ ↦ (-(3 / 2 : ℝ)) * (x ^ 2 * Real.exp (-x ^ 2)) + x ^ 4 * Real.exp (-x ^ 2))
      (Ioi 0) volume :=
    ((integrableOn_Ioi_pow_mul_exp_neg_sq 2).const_mul _).add
      (integrableOn_Ioi_pow_mul_exp_neg_sq 4)
  have hlim : Tendsto (fun w : ℝ ↦ -(1 / 2 : ℝ) * (w ^ 3 * Real.exp (-w ^ 2))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_sq_atTop 3).const_mul (-(1 / 2 : ℝ))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  rw [integral_add ((integrableOn_Ioi_pow_mul_exp_neg_sq 2).const_mul _)
    (integrableOn_Ioi_pow_mul_exp_neg_sq 4), integral_const_mul, ← gaussianMomentPos_def,
    ← gaussianMomentPos_def, gaussianMomentPos_two] at hftc
  norm_num at hftc; linarith

/-- Fourth full-line Gaussian moment: $J_4 = \frac{3}{4}\sqrt{\pi}$. -/
theorem gaussianMomentFull_four : gaussianMomentFull 4 = (3 / 4) * Real.sqrt Real.pi := by
  rw [gaussianMomentFull_eq_one_add_pow_mul_pos, gaussianMomentPos_four]; ring

/-- Counterexample for the subscript typo on line 2367 of Appendix A: $J_2 = \frac{1}{2}\sqrt{\pi}$
does not equal $\frac{3}{4}\sqrt{\pi}$ (which is $J_4$). -/
theorem gaussianMomentFull_two_ne_three_quarters_sqrt_pi :
    gaussianMomentFull 2 ≠ (3 / 4) * Real.sqrt Real.pi := by
  rw [gaussianMomentFull_two]; intro h; linarith [Real.sqrt_pos.mpr Real.pi_pos]

/-- Dirac sifting (selector) property on `MeasureTheory.Measure.dirac`:
$\int_{\mathbb{R}} f(x)\,d\delta_{\alpha}(x) = f(\alpha)$. -/
theorem integral_dirac_sifting (f : ℝ → ℝ) (α : ℝ) :
    (∫ x : ℝ, f x ∂Measure.dirac α) = f α := integral_dirac f α

/-- Dirac normalization property: $\int_{\mathbb{R}} 1\,d\delta_{\alpha}(x) = 1$. -/
theorem integral_dirac_normalization (α : ℝ) :
    (∫ _ : ℝ, (1 : ℝ) ∂Measure.dirac α) = 1 := integral_dirac (fun _ ↦ (1 : ℝ)) α

/-- Linear rescaling of a Dirac point mass: pushing forward $\delta_{\alpha / a}$ under
$x \mapsto a x$ for $a \neq 0$ yields $\delta_{\alpha}$. -/
theorem map_mul_dirac {a : ℝ} (ha : a ≠ 0) (α : ℝ) :
    Measure.map (fun x : ℝ ↦ a * x) (Measure.dirac (α / a)) = Measure.dirac α := by
  rw [Measure.map_dirac' (measurable_const_mul a), mul_div_cancel₀ α ha]

/-- Rescaled Dirac delta identity (Appendix A, Eq. (2388)):
$\delta(a x - \alpha) = \frac{1}{|a|}\delta(x - \alpha / a)$, expressed both on test-function
integrals and as a scaled pushforward of `MeasureTheory.Measure.dirac`. -/
theorem dirac_rescaling_integral {a : ℝ} (ha : a ≠ 0) (α : ℝ) (φ : ℝ → ℝ) :
    (1 / |a|) * (∫ y : ℝ, φ (y / a) ∂Measure.dirac α) =
        ∫ x : ℝ, φ x ∂((ENNReal.ofReal |a|⁻¹) • Measure.dirac (α / a)) ∧
      Measure.map (fun x : ℝ ↦ a * x) ((ENNReal.ofReal |a|⁻¹) • Measure.dirac (α / a)) =
        (ENNReal.ofReal |a|⁻¹) • Measure.dirac α := by
  refine ⟨?_, ?_⟩
  · rw [integral_dirac (fun y : ℝ ↦ φ (y / a)) α,
      integral_smul_measure φ (ENNReal.ofReal |a|⁻¹),
      integral_dirac φ (α / a), smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg a)), one_div]
  · rw [Measure.map_smul _ (measurable_const_mul a).aemeasurable, map_mul_dirac ha α]

/-! ### 2. Continuous BGK Collision Term and Scalar Maxwellian Moments -/

/-- Bhatnagar--Gross--Krook (BGK) relaxation collision term
$J_{\mathrm{BGK}}(\varepsilon, f, f^{\mathrm{eq}}) =
-\frac{1}{\varepsilon}(f - f^{\mathrm{eq}})$. -/
def bgkCollision (ε f feq : ℝ) : ℝ := -(1 / ε) * (f - feq)

theorem bgkCollision_def (ε f feq : ℝ) : bgkCollision ε f feq = -(1 / ε) * (f - feq) := rfl

@[simp, grind =] theorem bgkCollision_self (ε feq : ℝ) : bgkCollision ε feq feq = 0 := by
  simp [bgkCollision]

/-- Standard unit-variance Gaussian kinetic kernel
$\chi_{\mathrm{Gauss}}(w) = \frac{1}{\sqrt{2\pi}} e^{-w^2 / 2}$. -/
def unitGaussianKernel (w : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * w ^ 2)

theorem unitGaussianKernel_def (w : ℝ) :
    unitGaussianKernel w = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * w ^ 2) := rfl

/-- The standard unit-variance Gaussian `unitGaussianKernel` is a genuine kinetic equilibrium
kernel satisfying `NumericalAnalysis.FiniteVolume.IsKineticKernel` (measurable, non-negative, even,
unit mass, and unit second moment). -/
theorem isKineticKernel_unitGaussianKernel : IsKineticKernel unitGaussianKernel := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hmeas : Measurable unitGaussianKernel := by unfold unitGaussianKernel; fun_prop
  have hint0 : Integrable (fun w : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * w ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hint1 : Integrable (fun w : ℝ ↦ w * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) volume :=
    integrable_mul_exp_neg_mul_sq (by norm_num)
  have hint2 : Integrable (fun w : ℝ ↦ w ^ 2 * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) volume := by
    have h0 := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
    exact h0.congr (Filter.Eventually.of_forall fun w ↦ by simp)
  refine ⟨hmeas, fun w ↦ by unfold unitGaussianKernel; positivity,
    fun w ↦ by unfold unitGaussianKernel; rw [neg_sq],
    hint0.const_mul (1 / Real.sqrt (2 * Real.pi)), ?_,
    (hint1.const_mul (1 / Real.sqrt (2 * Real.pi))).congr (Filter.Eventually.of_forall fun w ↦ by
      unfold unitGaussianKernel; ring),
    (hint2.const_mul (1 / Real.sqrt (2 * Real.pi))).congr (Filter.Eventually.of_forall fun w ↦ by
      unfold unitGaussianKernel; ring), ?_⟩
  · unfold unitGaussianKernel
    rw [integral_const_mul, integral_gaussian (1 / 2),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
    exact one_div_mul_cancel (Real.sqrt_pos.mpr h2pi_pos).ne'
  · have hsub : (∫ x : ℝ, x ^ 2 * unitGaussianKernel x) =
        (1 / Real.sqrt (2 * Real.pi)) * ((2 * Real.sqrt 2) * gaussianMomentFull 2) := by
      have hchg := Measure.integral_comp_div
        (fun y : ℝ ↦ y ^ 2 * Real.exp (-y ^ 2)) (Real.sqrt 2)
      rw [smul_eq_mul, abs_of_pos hsqrt2] at hchg
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      have hcongr : (fun x : ℝ ↦ x ^ 2 * unitGaussianKernel x) =
          fun x : ℝ ↦ (2 / Real.sqrt (2 * Real.pi)) *
            ((x / Real.sqrt 2) ^ 2 * Real.exp (-(x / Real.sqrt 2) ^ 2)) := by
        funext x; unfold unitGaussianKernel; rw [div_pow, hsq2]; field_simp [hsqrt2.ne']
      rw [hcongr, integral_const_mul, hchg, gaussianMomentFull_def]; ring
    rw [hsub, gaussianMomentFull_two, Real.sqrt_mul two_pos.le]
    field_simp [hsqrt2.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Scalar Maxwellian equilibrium distribution
$f^{\mathrm{eq}}(u, \tilde{u}, v) = u \frac{1}{\sqrt{2\pi}} e^{-\frac{1}{2}(v - \tilde{u})^2}$
from Section 3.1 (`TV-KFDS_V1.1.tex`, lines 138 and 179). -/
def scalarMaxwellian (u uTilde v : ℝ) : ℝ :=
  u * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * (v - uTilde) ^ 2)

theorem scalarMaxwellian_def (u uTilde v : ℝ) :
    scalarMaxwellian u uTilde v =
      u * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2) * (v - uTilde) ^ 2) := rfl

/-- Exact bridge from `scalarMaxwellian` to the shared `gibbsMaxwellian` carrier with unit thermal
spread $c = 1$. -/
theorem scalarMaxwellian_eq_gibbsMaxwellian (u uTilde v : ℝ) :
    scalarMaxwellian u uTilde v = gibbsMaxwellian unitGaussianKernel u uTilde 1 v := by
  rw [scalarMaxwellian_def, gibbsMaxwellian_def, unitGaussianKernel_def]; ring_nf

/-- Zeroth velocity moment of `scalarMaxwellian`:
$\int_{-\infty}^{\infty} f^{\mathrm{eq}}(u, \tilde{u}, v)\,dv = u$. -/
theorem integral_scalarMaxwellian (u uTilde : ℝ) :
    (∫ v : ℝ, scalarMaxwellian u uTilde v) = u := by
  simp_rw [scalarMaxwellian_eq_gibbsMaxwellian]
  exact integral_gibbsMaxwellian isKineticKernel_unitGaussianKernel u uTilde one_pos

/-- First velocity moment of `scalarMaxwellian`:
$\int_{-\infty}^{\infty} v f^{\mathrm{eq}}(u, \tilde{u}, v)\,dv = u \tilde{u}$. -/
theorem integral_mul_scalarMaxwellian (u uTilde : ℝ) :
    (∫ v : ℝ, v * scalarMaxwellian u uTilde v) = u * uTilde := by
  simp_rw [scalarMaxwellian_eq_gibbsMaxwellian]
  exact integral_mul_gibbsMaxwellian isKineticKernel_unitGaussianKernel u uTilde one_pos

/-- Effective macroscopic drift velocity $\tilde{u}(u) = g(u) / u$ matching the scalar flux $g(u)$
in Section 3.1 (`TV-KFDS_V1.1.tex`, Eq. (213)). -/
def effectiveDrift (g : ℝ → ℝ) (u : ℝ) : ℝ := g u / u

@[simp, grind =] theorem effectiveDrift_apply (g : ℝ → ℝ) (u : ℝ) :
    effectiveDrift g u = g u / u := rfl

/-- For any $u \neq 0$, setting $\tilde{u} = g(u) / u$ makes the first velocity moment of
`scalarMaxwellian` recover the nonlinear flux $g(u)$. -/
theorem integral_mul_scalarMaxwellian_effectiveDrift (g : ℝ → ℝ) {u : ℝ} (hu : u ≠ 0) :
    (∫ v : ℝ, v * scalarMaxwellian u (effectiveDrift g u) v) = g u := by
  rw [integral_mul_scalarMaxwellian, effectiveDrift_apply, mul_div_cancel₀ _ hu]

/-- For the inviscid Burgers flux $g(u) = \frac{1}{2} u^2$ and $u \neq 0$, the effective drift is
$\tilde{u} = \frac{1}{2} u$ (`TV-KFDS_V1.1.tex`, Eq. (217)). -/
theorem effectiveDrift_burgersFlux {u : ℝ} (hu : u ≠ 0) :
    effectiveDrift burgersFlux u = (1 / 2) * u := by
  rw [effectiveDrift_apply, burgersFlux_apply]; field_simp [hu]

/-- For integrable `f` and `feq` with matching zeroth velocity moments
$\int f\,dv = \int f^{\mathrm{eq}}\,dv$, the zeroth moment of the BGK collision term vanishes:
$\int J_{\mathrm{BGK}}(\varepsilon, f, f^{\mathrm{eq}})\,dv = 0$
(`TV-KFDS_V1.1.tex`, lines 125--176). -/
theorem integral_bgkCollision_eq_zero (ε : ℝ) {f feq : ℝ → ℝ}
    (hf : Integrable f volume) (hfeq : Integrable feq volume)
    (hmom : (∫ v : ℝ, f v) = ∫ v : ℝ, feq v) :
    (∫ v : ℝ, bgkCollision ε (f v) (feq v)) = 0 := by
  have hfun : (fun v : ℝ ↦ bgkCollision ε (f v) (feq v)) =
      fun v : ℝ ↦ -(1 / ε) * (f v - feq v) := by
    funext v; exact bgkCollision_def ε (f v) (feq v)
  rw [hfun, integral_const_mul, integral_sub hf hfeq, hmom, sub_self, mul_zero]

/-- Continuous Boltzmann moment recovery (`TV-KFDS_V1.1.tex`, lines 125--176,
Eqs. (`\ref{BE_as_moments}`), (`\ref{1D_BE_for_scalar}`), (`\ref{1D_moments_scalar}`)):
if $u$ and $g(u)$ are differentiable in $t$ and $x$ on $I \times \Omega$ with derivatives equal
to the velocity moments $\int \mathrm{ft}\,dv$ and $\int \mathrm{vfx}\,dv$ of an integrable
kinetic balance $\mathrm{ft} + \mathrm{vfx} = J_{\mathrm{BGK}}(\varepsilon, f, f^{\mathrm{eq}})$
whose collision moment vanishes, then $u$ is a classical conservation-law solution
$\partial_t u + \partial_x(g(u)) = 0$. -/
theorem isClassicalConservationSolution_of_boltzmann_moments {ε : ℝ}
    {f feq ft vfx : ℝ × ℝ → ℝ → ℝ} {g : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hft_int : ∀ t ∈ I, ∀ x ∈ Ω, Integrable (ft (t, x)) volume)
    (hvfx_int : ∀ t ∈ I, ∀ x ∈ Ω, Integrable (vfx (t, x)) volume)
    (hut : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hgx : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ g (u (t, y))) x)
    (hut_eq : ∀ t ∈ I, ∀ x ∈ Ω, deriv (fun s ↦ u (s, x)) t = ∫ v : ℝ, ft (t, x) v)
    (hgx_eq : ∀ t ∈ I, ∀ x ∈ Ω, deriv (fun y ↦ g (u (t, y))) x = ∫ v : ℝ, vfx (t, x) v)
    (hboltz : ∀ t ∈ I, ∀ x ∈ Ω, ∀ v : ℝ,
      ft (t, x) v + vfx (t, x) v = bgkCollision ε (f (t, x) v) (feq (t, x) v))
    (hbgk : ∀ t ∈ I, ∀ x ∈ Ω, (∫ v : ℝ, bgkCollision ε (f (t, x) v) (feq (t, x) v)) = 0) :
    IsClassicalConservationSolution g I Ω u := by
  rw [isClassicalConservationSolution_iff]
  intro t ht x hx
  refine ⟨hut t ht x hx, hgx t ht x hx, ?_⟩
  rw [hut_eq t ht x hx, hgx_eq t ht x hx,
    ← integral_add (hft_int t ht x hx) (hvfx_int t ht x hx)]
  simp_rw [hboltz t ht x hx]
  exact hbgk t ht x hx

/-- Linear advection witness for `isClassicalConservationSolution_of_boltzmann_moments` and
`integral_bgkCollision_eq_zero`: for flux $g(w) = c w$, traveling wave $u(t, x) = x - c t$,
Maxwellian equilibrium `scalarMaxwellian (u (t, x)) c v`, and non-equilibrium distribution
$f(t, x, v) = f^{\mathrm{eq}}(t, x, v) - \varepsilon (v - c)\chi_{\mathrm{Gauss}}(v - c)$
($\varepsilon \neq 0$), all integrability, moment-matching, kinetic derivative, BGK balance, and
classical conservation hypotheses are jointly satisfied with $f \neq f^{\mathrm{eq}}$. -/
theorem isClassicalConservationSolution_of_boltzmann_moments_advection (c : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) :
    let g : ℝ → ℝ := fun w ↦ c * w
    let u : ℝ × ℝ → ℝ := fun q ↦ q.2 - c * q.1
    let feq : ℝ × ℝ → ℝ → ℝ := fun q v ↦ scalarMaxwellian (u q) c v
    let f : ℝ × ℝ → ℝ → ℝ := fun q v ↦ feq q v - ε * ((v - c) * unitGaussianKernel (v - c))
    let ft : ℝ × ℝ → ℝ → ℝ := fun _ v ↦ (-c) * unitGaussianKernel (v - c)
    let vfx : ℝ × ℝ → ℝ → ℝ := fun _ v ↦ v * unitGaussianKernel (v - c)
    (∀ t x : ℝ, Integrable (f (t, x)) volume ∧ Integrable (feq (t, x)) volume ∧
      Integrable (ft (t, x)) volume ∧ Integrable (vfx (t, x)) volume) ∧
    (∀ t x : ℝ, (∫ v : ℝ, f (t, x) v) = u (t, x) ∧ (∫ v : ℝ, feq (t, x) v) = u (t, x)) ∧
    (∀ t x v : ℝ, HasDerivAt (fun s ↦ f (s, x) v) (ft (t, x) v) t ∧
      HasDerivAt (fun y ↦ v * f (t, y) v) (vfx (t, x) v) x ∧
      ft (t, x) v + vfx (t, x) v = bgkCollision ε (f (t, x) v) (feq (t, x) v)) ∧
    (∀ t x : ℝ, (∫ v : ℝ, bgkCollision ε (f (t, x) v) (feq (t, x) v)) = 0) ∧
    f ≠ feq ∧
    IsClassicalConservationSolution g univ univ u := by
  intro g u feq f ft vfx
  have hχ := isKineticKernel_unitGaussianKernel
  have hker_int : Integrable (fun v : ℝ ↦ unitGaussianKernel (v - c)) volume :=
    hχ.integrable.comp_sub_right c
  have hsub_int : Integrable (fun v : ℝ ↦ (v - c) * unitGaussianKernel (v - c)) volume :=
    hχ.integrable_mul.comp_sub_right c
  have hv_eq : (fun v : ℝ ↦ v * unitGaussianKernel (v - c)) =
      fun v : ℝ ↦ (v - c) * unitGaussianKernel (v - c) + c * unitGaussianKernel (v - c) := by
    funext v; ring
  have hv_int : Integrable (fun v : ℝ ↦ v * unitGaussianKernel (v - c)) volume := by
    rw [hv_eq]; exact hsub_int.add (hker_int.const_mul c)
  have hker_val : (∫ v : ℝ, unitGaussianKernel (v - c)) = 1 := by
    rw [integral_sub_right_eq_self unitGaussianKernel c, hχ.integral_eq_one]
  have hsub_val : (∫ v : ℝ, (v - c) * unitGaussianKernel (v - c)) = 0 := by
    rw [integral_sub_right_eq_self (fun w : ℝ ↦ w * unitGaussianKernel w) c,
      hχ.integral_mul_eq_zero]
  have hv_val : (∫ v : ℝ, v * unitGaussianKernel (v - c)) = c := by
    rw [hv_eq, integral_add hsub_int (hker_int.const_mul c), hsub_val, zero_add,
      integral_const_mul, hker_val, mul_one]
  have hfeq_mul : ∀ q : ℝ × ℝ, ∀ v : ℝ, feq q v = u q * unitGaussianKernel (v - c) :=
    fun q v ↦ by rw [show feq q v = scalarMaxwellian (u q) c v from rfl,
      scalarMaxwellian_def, unitGaussianKernel_def]; ring
  have hint : ∀ t x : ℝ, Integrable (f (t, x)) volume ∧ Integrable (feq (t, x)) volume ∧
      Integrable (ft (t, x)) volume ∧ Integrable (vfx (t, x)) volume := fun t x ↦ by
    have hfeq_int : Integrable (feq (t, x)) volume := by
      simpa [funext (hfeq_mul (t, x))] using hker_int.const_mul (u (t, x))
    have hf_int : Integrable (f (t, x)) volume := hfeq_int.sub (hsub_int.const_mul ε)
    exact ⟨hf_int, hfeq_int, hker_int.const_mul (-c), hv_int⟩
  have hmom : ∀ t x : ℝ, (∫ v : ℝ, f (t, x) v) = u (t, x) ∧
      (∫ v : ℝ, feq (t, x) v) = u (t, x) := fun t x ↦ by
    have hfeq_val : (∫ v : ℝ, feq (t, x) v) = u (t, x) := integral_scalarMaxwellian (u (t, x)) c
    have hf_val : (∫ v : ℝ, f (t, x) v) = u (t, x) := by
      change (∫ v : ℝ, feq (t, x) v - ε * ((v - c) * unitGaussianKernel (v - c))) = u (t, x)
      rw [integral_sub (hint t x).2.1 (hsub_int.const_mul ε), integral_const_mul,
        hfeq_val, hsub_val, mul_zero, sub_zero]
    exact ⟨hf_val, hfeq_val⟩
  have hkderiv : ∀ t x v : ℝ, HasDerivAt (fun s ↦ f (s, x) v) (ft (t, x) v) t ∧
      HasDerivAt (fun y ↦ v * f (t, y) v) (vfx (t, x) v) x ∧
      ft (t, x) v + vfx (t, x) v = bgkCollision ε (f (t, x) v) (feq (t, x) v) := fun t x v ↦ by
    have hus : HasDerivAt (fun s : ℝ ↦ u (s, x)) (-c) t :=
      (((hasDerivAt_id t).const_mul c).const_sub x).congr_deriv (by ring)
    have huy : HasDerivAt (fun y : ℝ ↦ u (t, y)) 1 x :=
      ((hasDerivAt_id x).sub_const (c * t))
    have hf_s_eq : (fun s ↦ f (s, x) v) = fun s ↦
        u (s, x) * unitGaussianKernel (v - c) - ε * ((v - c) * unitGaussianKernel (v - c)) :=
      funext fun s ↦ by dsimp only [f]; rw [hfeq_mul]
    have hvf_y_eq : (fun y ↦ v * f (t, y) v) = fun y ↦
        v * (u (t, y) * unitGaussianKernel (v - c) -
          ε * ((v - c) * unitGaussianKernel (v - c))) :=
      funext fun y ↦ by dsimp only [f]; rw [hfeq_mul]
    have h1 : HasDerivAt (fun s ↦ f (s, x) v) (ft (t, x) v) t := by
      rw [hf_s_eq]
      exact (hus.mul_const (unitGaussianKernel (v - c))).sub_const
        (ε * ((v - c) * unitGaussianKernel (v - c)))
    have h2 : HasDerivAt (fun y ↦ v * f (t, y) v) (vfx (t, x) v) x := by
      rw [hvf_y_eq]
      exact (((huy.mul_const (unitGaussianKernel (v - c))).sub_const
        (ε * ((v - c) * unitGaussianKernel (v - c)))).const_mul v).congr_deriv
          (by dsimp only [vfx]; ring)
    have h3 : ft (t, x) v + vfx (t, x) v = bgkCollision ε (f (t, x) v) (feq (t, x) v) := by
      simp only [ft, vfx, bgkCollision_def, f]; field_simp [hε]; ring
    exact ⟨h1, h2, h3⟩
  have hbgk : ∀ t x : ℝ, (∫ v : ℝ, bgkCollision ε (f (t, x) v) (feq (t, x) v)) = 0 :=
    fun t x ↦ integral_bgkCollision_eq_zero ε (hint t x).1 (hint t x).2.1
      ((hmom t x).1.trans (hmom t x).2.symm)
  have hne : f ≠ feq := by
    intro heq
    have hpt := congrFun (congrFun heq (0, 0)) (c + 1)
    have hker1 : 0 < unitGaussianKernel 1 := by
      rw [unitGaussianKernel_def]; positivity
    have hzero : ε * (((c + 1) - c) * unitGaussianKernel ((c + 1) - c)) = 0 := by
      have hdiff : feq (0, 0) (c + 1) - ε * (((c + 1) - c) * unitGaussianKernel ((c + 1) - c)) =
          feq (0, 0) (c + 1) := hpt
      linarith
    have hpos : ε * (((c + 1) - c) * unitGaussianKernel ((c + 1) - c)) ≠ 0 := by
      have h1 : (c + 1) - c = 1 := by ring
      rw [h1, one_mul]
      exact mul_ne_zero hε hker1.ne'
    exact hpos hzero
  have hut : ∀ t ∈ (univ : Set ℝ), ∀ x ∈ (univ : Set ℝ),
      DifferentiableAt ℝ (fun s ↦ u (s, x)) t := fun t _ x _ ↦
    (((hasDerivAt_id t).const_mul c).const_sub x).differentiableAt
  have hgx : ∀ t ∈ (univ : Set ℝ), ∀ x ∈ (univ : Set ℝ),
      DifferentiableAt ℝ (fun y ↦ g (u (t, y))) x := fun t _ x _ ↦
    (((hasDerivAt_id x).sub_const (c * t)).const_mul c).differentiableAt
  have hut_eq : ∀ t ∈ (univ : Set ℝ), ∀ x ∈ (univ : Set ℝ),
      deriv (fun s ↦ u (s, x)) t = ∫ v : ℝ, ft (t, x) v := fun t _ x _ ↦ by
    have hus : HasDerivAt (fun s : ℝ ↦ u (s, x)) (-c) t :=
      (((hasDerivAt_id t).const_mul c).const_sub x).congr_deriv (by ring)
    rw [hus.deriv]
    change -c = ∫ v : ℝ, (-c) * unitGaussianKernel (v - c)
    rw [integral_const_mul, hker_val, mul_one]
  have hgx_eq : ∀ t ∈ (univ : Set ℝ), ∀ x ∈ (univ : Set ℝ),
      deriv (fun y ↦ g (u (t, y))) x = ∫ v : ℝ, vfx (t, x) v := fun t _ x _ ↦ by
    have huy : HasDerivAt (fun y : ℝ ↦ g (u (t, y))) c x :=
      (((hasDerivAt_id x).sub_const (c * t)).const_mul c).congr_deriv (by ring)
    rw [huy.deriv, hv_val]
  exact ⟨hint, hmom, hkderiv, hbgk, hne,
    isClassicalConservationSolution_of_boltzmann_moments
      (fun t _ x _ ↦ (hint t x).2.2.1) (fun t _ x _ ↦ (hint t x).2.2.2)
      hut hgx hut_eq hgx_eq (fun t _ x _ v ↦ (hkderiv t x v).2.2) (fun t _ x _ ↦ hbgk t x)⟩

/-- Unconditional non-vacuity witness for `isClassicalConservationSolution_of_boltzmann_moments`
and `integral_bgkCollision_eq_zero` at $c = 1, \varepsilon = 1$. -/
theorem isClassicalConservationSolution_of_boltzmann_moments_witness :
    let g : ℝ → ℝ := fun w ↦ 1 * w
    let u : ℝ × ℝ → ℝ := fun q ↦ q.2 - 1 * q.1
    let feq : ℝ × ℝ → ℝ → ℝ := fun q v ↦ scalarMaxwellian (u q) 1 v
    let f : ℝ × ℝ → ℝ → ℝ := fun q v ↦ feq q v - 1 * ((v - 1) * unitGaussianKernel (v - 1))
    let ft : ℝ × ℝ → ℝ → ℝ := fun _ v ↦ (-1) * unitGaussianKernel (v - 1)
    let vfx : ℝ × ℝ → ℝ → ℝ := fun _ v ↦ v * unitGaussianKernel (v - 1)
    (∀ t x : ℝ, Integrable (f (t, x)) volume ∧ Integrable (feq (t, x)) volume ∧
      Integrable (ft (t, x)) volume ∧ Integrable (vfx (t, x)) volume) ∧
    (∀ t x : ℝ, (∫ v : ℝ, f (t, x) v) = u (t, x) ∧ (∫ v : ℝ, feq (t, x) v) = u (t, x)) ∧
    (∀ t x v : ℝ, HasDerivAt (fun s ↦ f (s, x) v) (ft (t, x) v) t ∧
      HasDerivAt (fun y ↦ v * f (t, y) v) (vfx (t, x) v) x ∧
      ft (t, x) v + vfx (t, x) v = bgkCollision 1 (f (t, x) v) (feq (t, x) v)) ∧
    (∀ t x : ℝ, (∫ v : ℝ, bgkCollision 1 (f (t, x) v) (feq (t, x) v)) = 0) ∧
    f ≠ feq ∧
    IsClassicalConservationSolution g univ univ u :=
  isClassicalConservationSolution_of_boltzmann_moments_advection 1 one_ne_zero

/-! ### 3. Two-Velocity Dirac Equilibria and Flexible-Velocity Boltzmann Moments -/

/-- Moment of a two-velocity Dirac combination $f_+ \delta_{\lambda_+} + f_- \delta_{\lambda_-}$
against a velocity test function $\varphi : \mathbb{R} \to \mathbb{R}$. -/
def twoVelDiracMoment (fPlus fMinus lamPlus lamMinus : ℝ) (φ : ℝ → ℝ) : ℝ :=
  fPlus * (∫ v : ℝ, φ v ∂Measure.dirac lamPlus) +
    fMinus * (∫ v : ℝ, φ v ∂Measure.dirac lamMinus)

theorem twoVelDiracMoment_def (fPlus fMinus lamPlus lamMinus : ℝ) (φ : ℝ → ℝ) :
    twoVelDiracMoment fPlus fMinus lamPlus lamMinus φ =
      fPlus * (∫ v : ℝ, φ v ∂Measure.dirac lamPlus) +
        fMinus * (∫ v : ℝ, φ v ∂Measure.dirac lamMinus) := rfl

/-- Evaluating `twoVelDiracMoment` against $\varphi \equiv 1$ yields $f_+ + f_-$
(`TV-KFDS_V1.1.tex`, lines 242--250). -/
@[simp, grind =] theorem twoVelDiracMoment_const_one (fPlus fMinus lamPlus lamMinus : ℝ) :
    twoVelDiracMoment fPlus fMinus lamPlus lamMinus (fun _ ↦ 1) = fPlus + fMinus := by
  simp [twoVelDiracMoment]

/-- Evaluating `twoVelDiracMoment` against $\varphi(v) = v$ yields $f_+ \lambda_+ + f_- \lambda_-$
(`TV-KFDS_V1.1.tex`, lines 252--263). -/
@[simp, grind =] theorem twoVelDiracMoment_id (fPlus fMinus lamPlus lamMinus : ℝ) :
    twoVelDiracMoment fPlus fMinus lamPlus lamMinus id = fPlus * lamPlus + fMinus * lamMinus := by
  simp [twoVelDiracMoment]

/-- General asymmetric two-velocity equilibrium vector
$(f^{\mathrm{eq}}_+, f^{\mathrm{eq}}_-) =
\left(\frac{-\lambda_- u + g(u)}{\lambda_+ - \lambda_-},
\frac{\lambda_+ u - g(u)}{\lambda_+ - \lambda_-}\right)$
from Section 3.2 (`TV-KFDS_V1.1.tex`, Eqs. (267)--(268)). -/
def twoVelEquilibriumGen (g : ℝ → ℝ) (lamPlus lamMinus u : ℝ) : Fin 2 → ℝ :=
  ![(-lamMinus * u + g u) / (lamPlus - lamMinus),
    (lamPlus * u - g u) / (lamPlus - lamMinus)]

theorem twoVelEquilibriumGen_def (g : ℝ → ℝ) (lamPlus lamMinus u : ℝ) :
    twoVelEquilibriumGen g lamPlus lamMinus u =
      ![(-lamMinus * u + g u) / (lamPlus - lamMinus),
        (lamPlus * u - g u) / (lamPlus - lamMinus)] := rfl

/-- Unique characterization of the two-velocity equilibrium: for distinct velocities
$\lambda_+ \neq \lambda_-$, a pair $f : \mathrm{Fin}\;2 \to \mathbb{R}$ satisfies the zeroth and
first moment equations $f_0 + f_1 = u$ and $\lambda_+ f_0 + \lambda_- f_1 = g(u)$ if and only if
$f = \mathrm{twoVelEquilibriumGen}\;g\;\lambda_+\;\lambda_-\;u$. -/
theorem eq_twoVelEquilibriumGen_iff (g : ℝ → ℝ) {lamPlus lamMinus : ℝ}
    (hne : lamPlus ≠ lamMinus) (u : ℝ) (f : Fin 2 → ℝ) :
    (f 0 + f 1 = u ∧ lamPlus * f 0 + lamMinus * f 1 = g u) ↔
      f = twoVelEquilibriumGen g lamPlus lamMinus u := by
  have hsub : lamPlus - lamMinus ≠ 0 := sub_ne_zero.mpr hne
  constructor
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, twoVelEquilibriumGen_def, Matrix.cons_val_zero]
      rw [eq_div_iff hsub]
      calc f 0 * (lamPlus - lamMinus)
          = (lamPlus * f 0 + lamMinus * f 1) - lamMinus * (f 0 + f 1) := by ring
        _ = -lamMinus * u + g u := by rw [h0, h1]; ring
    · simp only [Fin.mk_one, twoVelEquilibriumGen_def, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [eq_div_iff hsub]
      calc f 1 * (lamPlus - lamMinus)
          = lamPlus * (f 0 + f 1) - (lamPlus * f 0 + lamMinus * f 1) := by ring
        _ = lamPlus * u - g u := by rw [h0, h1]
  · rintro rfl
    simp only [twoVelEquilibriumGen_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> (field_simp [hsub]; ring)

/-- Symmetric flexible-velocity equilibrium vector
$\mathbf{f}^{\mathrm{eq}}(u) = \left[\frac{1}{2} u + \frac{1}{2\lambda} g(u),\;
\frac{1}{2} u - \frac{1}{2\lambda} g(u)\right]^T$
for flexible speeds $\lambda_{\pm} = \pm \lambda$ (`TV-KFDS_V1.1.tex`, Eqs. (272) and (316)). -/
def fvEquilibrium (g : ℝ → ℝ) (lam u : ℝ) : Fin 2 → ℝ :=
  ![(1 / 2) * u + (1 / (2 * lam)) * g u, (1 / 2) * u - (1 / (2 * lam)) * g u]

theorem fvEquilibrium_def (g : ℝ → ℝ) (lam u : ℝ) :
    fvEquilibrium g lam u =
      ![(1 / 2) * u + (1 / (2 * lam)) * g u, (1 / 2) * u - (1 / (2 * lam)) * g u] := rfl

@[simp, grind =] theorem fvEquilibrium_zero (g : ℝ → ℝ) (lam u : ℝ) :
    fvEquilibrium g lam u 0 = (1 / 2) * u + (1 / (2 * lam)) * g u := rfl

@[simp, grind =] theorem fvEquilibrium_one (g : ℝ → ℝ) (lam u : ℝ) :
    fvEquilibrium g lam u 1 = (1 / 2) * u - (1 / (2 * lam)) * g u := rfl

/-- Specialization of `twoVelEquilibriumGen` at symmetric velocities $\lambda_{\pm} = \pm\lambda$
equals `fvEquilibrium` for all $\lambda \neq 0$. -/
theorem twoVelEquilibriumGen_symm (g : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (u : ℝ) :
    twoVelEquilibriumGen g lam (-lam) u = fvEquilibrium g lam u := by
  ext i; fin_cases i <;>
    (simp only [twoVelEquilibriumGen_def, fvEquilibrium_def, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hlam]; ring)

/-- Summation moment functional $\mathbf{P}\mathbf{f} = f_0 + f_1$ (Eq. (321)). -/
def fvMoment (f : Fin 2 → ℝ) : ℝ := f 0 + f 1

theorem fvMoment_apply (f : Fin 2 → ℝ) : fvMoment f = f 0 + f 1 := rfl
theorem fvMoment_add (f₁ f₂ : Fin 2 → ℝ) :
    fvMoment (f₁ + f₂) = fvMoment f₁ + fvMoment f₂ := by simp [fvMoment]; ring
theorem fvMoment_sub (f₁ f₂ : Fin 2 → ℝ) :
    fvMoment (f₁ - f₂) = fvMoment f₁ - fvMoment f₂ := by simp [fvMoment]; ring
theorem fvMoment_smul (c : ℝ) (f : Fin 2 → ℝ) :
    fvMoment (c • f) = c * fvMoment f := by simp [fvMoment]; ring

/-- Diagonal velocity matrix $\Lambda = \mathrm{diag}(\lambda, -\lambda)$ (Eq. (314)). -/
def fvVelMatrix (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![lam, -lam]

/-- Absolute velocity matrix $|\Lambda| = \mathrm{diag}(|\lambda|, |\lambda|)$ (Eq. (399)). -/
def fvVelMatrixAbs (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![|lam|, |lam|]

/-- Positive split velocity matrix $\Lambda^+ = \frac{1}{2}(\Lambda + |\Lambda|)$
(`TV-KFDS_V1.1.tex`, Eq. (821)). -/
def fvVelMatrixPos (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (fvVelMatrix lam + fvVelMatrixAbs lam)

/-- Negative split velocity matrix $\Lambda^- = \frac{1}{2}(\Lambda - |\Lambda|)$
(`TV-KFDS_V1.1.tex`, Eq. (821)). -/
def fvVelMatrixNeg (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (fvVelMatrix lam - fvVelMatrixAbs lam)

theorem fvVelMatrix_def (lam : ℝ) : fvVelMatrix lam = Matrix.diagonal ![lam, -lam] := rfl
theorem fvVelMatrixAbs_def (lam : ℝ) : fvVelMatrixAbs lam = Matrix.diagonal ![|lam|, |lam|] := rfl

theorem fvVelMatrixPos_def (lam : ℝ) :
    fvVelMatrixPos lam = (1 / 2 : ℝ) • (fvVelMatrix lam + fvVelMatrixAbs lam) := rfl

theorem fvVelMatrixNeg_def (lam : ℝ) :
    fvVelMatrixNeg lam = (1 / 2 : ℝ) • (fvVelMatrix lam - fvVelMatrixAbs lam) := rfl

/-- Exact velocity splitting $\Lambda^+ + \Lambda^- = \Lambda$ (`TV-KFDS_V1.1.tex`, Eq. (395)). -/
@[simp] theorem fvVelMatrixPos_add_fvVelMatrixNeg (lam : ℝ) :
    fvVelMatrixPos lam + fvVelMatrixNeg lam = fvVelMatrix lam := by
  ext i j; simp [fvVelMatrixPos_def, fvVelMatrixNeg_def]; ring

/-- Exact absolute-velocity identity $\Lambda^+ - \Lambda^- = |\Lambda|$
(`TV-KFDS_V1.1.tex`, Eqs. (399) and (828)). -/
@[simp] theorem fvVelMatrixPos_sub_fvVelMatrixNeg (lam : ℝ) :
    fvVelMatrixPos lam - fvVelMatrixNeg lam = fvVelMatrixAbs lam := by
  ext i j; simp [fvVelMatrixPos_def, fvVelMatrixNeg_def]; ring

/-- For $\lambda \ge 0$, $\Lambda^+ = \mathrm{diag}(\lambda, 0)$ (`TV-KFDS_V1.1.tex`, Eq. (825)). -/
theorem fvVelMatrixPos_of_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    fvVelMatrixPos lam = Matrix.diagonal ![lam, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fvVelMatrixPos_def, fvVelMatrix_def, fvVelMatrixAbs_def, abs_of_nonneg hlam]
  ring

/-- For $\lambda \ge 0$, $\Lambda^- = \mathrm{diag}(0, -\lambda)$
(`TV-KFDS_V1.1.tex`, Eq. (826)). -/
theorem fvVelMatrixNeg_of_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    fvVelMatrixNeg lam = Matrix.diagonal ![0, -lam] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fvVelMatrixNeg_def, fvVelMatrix_def, fvVelMatrixAbs_def, abs_of_nonneg hlam]
  ring

/-- Square of the flexible-velocity matrix: $\Lambda^2 = \mathrm{diag}(\lambda^2, \lambda^2)$. -/
theorem fvVelMatrix_sq (lam : ℝ) :
    fvVelMatrix lam ^ 2 = Matrix.diagonal ![lam ^ 2, lam ^ 2] := by
  rw [sq, fvVelMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp [sq]

/-- Zeroth moment of `fvEquilibrium`: $\mathbf{P}\mathbf{f}^{\mathrm{eq}} = u$
(`TV-KFDS_V1.1.tex`, Eq. (325)). -/
@[simp, grind =] theorem fvMoment_fvEquilibrium (g : ℝ → ℝ) (lam u : ℝ) :
    fvMoment (fvEquilibrium g lam u) = u := by simp [fvMoment, fvEquilibrium]; ring

/-- First moment of `fvEquilibrium` for $\lambda \neq 0$:
$\mathbf{P}\Lambda\mathbf{f}^{\mathrm{eq}} = g(u)$ (`TV-KFDS_V1.1.tex`, Eq. (325)). -/
theorem fvMoment_fvVelMatrix_fvEquilibrium (g : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (u : ℝ) :
    fvMoment (fvVelMatrix lam *ᵥ fvEquilibrium g lam u) = g u := by
  simp only [fvMoment_apply, fvVelMatrix_def, mulVec_diagonal, fvEquilibrium_zero,
    fvEquilibrium_one, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hlam]; ring

/-- Second moment of `fvEquilibrium`:
$\mathbf{P}\Lambda^2\mathbf{f}^{\mathrm{eq}} = \lambda^2 u$ (`TV-KFDS_V1.1.tex`, Eq. (782)). -/
theorem fvMoment_fvVelMatrix_sq_fvEquilibrium (g : ℝ → ℝ) (lam u : ℝ) :
    fvMoment ((fvVelMatrix lam ^ 2) *ᵥ fvEquilibrium g lam u) = lam ^ 2 * u := by
  rw [fvVelMatrix_sq]
  simp only [fvMoment_apply, mulVec_diagonal, fvEquilibrium_zero, fvEquilibrium_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Absolute-velocity moment of `fvEquilibrium`:
$\mathbf{P}|\Lambda|\mathbf{f}^{\mathrm{eq}} = |\lambda| u$. -/
theorem fvMoment_fvVelMatrixAbs_fvEquilibrium (g : ℝ → ℝ) (lam u : ℝ) :
    fvMoment (fvVelMatrixAbs lam *ᵥ fvEquilibrium g lam u) = |lam| * u := by
  simp only [fvMoment_apply, fvVelMatrixAbs_def, mulVec_diagonal, fvEquilibrium_zero,
    fvEquilibrium_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Positive split macroscopic flux $g^+(u) = \frac{1}{2} g(u) + \frac{|\lambda|}{2} u$
(`TV-KFDS_V1.1.tex`, Appendix B Eq. (2405) with speed $|\lambda|$). -/
def fvSplitFluxPos (g : ℝ → ℝ) (lam u : ℝ) : ℝ := (1 / 2) * g u + (|lam| / 2) * u

/-- Negative split macroscopic flux $g^-(u) = \frac{1}{2} g(u) - \frac{|\lambda|}{2} u$
(`TV-KFDS_V1.1.tex`, Appendix B Eq. (2417) with speed $|\lambda|$). -/
def fvSplitFluxNeg (g : ℝ → ℝ) (lam u : ℝ) : ℝ := (1 / 2) * g u - (|lam| / 2) * u

theorem fvSplitFluxPos_def (g : ℝ → ℝ) (lam u : ℝ) :
    fvSplitFluxPos g lam u = (1 / 2) * g u + (|lam| / 2) * u := rfl

theorem fvSplitFluxNeg_def (g : ℝ → ℝ) (lam u : ℝ) :
    fvSplitFluxNeg g lam u = (1 / 2) * g u - (|lam| / 2) * u := rfl

/-- Exact Appendix B derivation of $g^+(u)$:
$\mathbf{P}\Lambda^+\mathbf{f}^{\mathrm{eq}} = \frac{1}{2} g(u) + \frac{|\lambda|}{2} u$ for
$\lambda \neq 0$. -/
theorem fvMoment_fvVelMatrixPos_fvEquilibrium (g : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (u : ℝ) :
    fvMoment (fvVelMatrixPos lam *ᵥ fvEquilibrium g lam u) = fvSplitFluxPos g lam u := by
  rw [fvVelMatrixPos_def, smul_mulVec, add_mulVec, fvMoment_smul, fvMoment_add,
    fvMoment_fvVelMatrix_fvEquilibrium g hlam u, fvMoment_fvVelMatrixAbs_fvEquilibrium,
    fvSplitFluxPos_def]; ring

/-- Exact Appendix B derivation of $g^-(u)$:
$\mathbf{P}\Lambda^-\mathbf{f}^{\mathrm{eq}} = \frac{1}{2} g(u) - \frac{|\lambda|}{2} u$ for
$\lambda \neq 0$. -/
theorem fvMoment_fvVelMatrixNeg_fvEquilibrium (g : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (u : ℝ) :
    fvMoment (fvVelMatrixNeg lam *ᵥ fvEquilibrium g lam u) = fvSplitFluxNeg g lam u := by
  rw [fvVelMatrixNeg_def, smul_mulVec, sub_mulVec, fvMoment_smul, fvMoment_sub,
    fvMoment_fvVelMatrix_fvEquilibrium g hlam u, fvMoment_fvVelMatrixAbs_fvEquilibrium,
    fvSplitFluxNeg_def]; ring

/-- Split macroscopic flux consistency: $g^+(u) + g^-(u) = g(u)$. -/
@[simp, grind =] theorem fvSplitFluxPos_add_fvSplitFluxNeg (g : ℝ → ℝ) (lam u : ℝ) :
    fvSplitFluxPos g lam u + fvSplitFluxNeg g lam u = g u := by
  rw [fvSplitFluxPos_def, fvSplitFluxNeg_def]; ring

/-- Instantaneous-relaxation moment theorem (Section 3.3, Eqs. (358)--(370)): if
$\mathbf{f}(t, x) = \mathbf{f}^{\mathrm{eq}}(u(t, x))$ for constant $\lambda \neq 0$ satisfies
$\partial_t \mathbf{f} + \partial_x(\Lambda\mathbf{f}) = 0$ componentwise on $I \times \Omega$,
then $u$ is a classical solution of $\partial_t u + \partial_x(g(u)) = 0$. -/
theorem isClassicalConservationSolution_of_fvEquilibrium {g : ℝ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hft : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun s ↦ fvEquilibrium g lam (u (s, x)) i) t)
    (hfx : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun y ↦ (fvVelMatrix lam *ᵥ fvEquilibrium g lam (u (t, y))) i) x)
    (hbal : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i : Fin 2,
      deriv (fun s ↦ fvEquilibrium g lam (u (s, x)) i) t +
        deriv (fun y ↦ (fvVelMatrix lam *ᵥ fvEquilibrium g lam (u (t, y))) i) x = 0) :
    IsClassicalConservationSolution g I Ω u := by
  rw [isClassicalConservationSolution_iff]
  intro t ht x hx
  have hu_eq : (fun s ↦ u (s, x)) =
      (fun s ↦ fvEquilibrium g lam (u (s, x)) 0) +
        (fun s ↦ fvEquilibrium g lam (u (s, x)) 1) := by
    funext s; exact (fvMoment_fvEquilibrium g lam (u (s, x))).symm
  have hg_eq : (fun y ↦ g (u (t, y))) =
      (fun y ↦ (fvVelMatrix lam *ᵥ fvEquilibrium g lam (u (t, y))) 0) +
        (fun y ↦ (fvVelMatrix lam *ᵥ fvEquilibrium g lam (u (t, y))) 1) := by
    funext y; exact (fvMoment_fvVelMatrix_fvEquilibrium g hlam (u (t, y))).symm
  refine ⟨by rw [hu_eq]; exact (hft t ht x hx 0).add (hft t ht x hx 1),
    by rw [hg_eq]; exact (hfx t ht x hx 0).add (hfx t ht x hx 1), ?_⟩
  rw [hu_eq, hg_eq, ((hft t ht x hx 0).hasDerivAt.add (hft t ht x hx 1).hasDerivAt).deriv,
    ((hfx t ht x hx 0).hasDerivAt.add (hfx t ht x hx 1).hasDerivAt).deriv]
  linarith [hbal t ht x hx 0, hbal t ht x hx 1]

/-- Space-time varying flexible-velocity conservation theorem (`TV-KFDS_V1.1.tex`, lines 155
and 328--371): if $\mathbf{f}(t, x) = \mathbf{f}^{\mathrm{eq}}(\lambda(t, x), u(t, x))$
with $\lambda(t, x) \neq 0$ on $I \times \Omega$ ($\Omega$ open) satisfies the componentwise
balance $\partial_t \mathbf{f} + \partial_x(\Lambda(t, x)\mathbf{f}) = 0$, then $u$ is a
classical conservation-law solution $\partial_t u + \partial_x(g(u)) = 0$ on $I \times \Omega$.
-/
theorem isClassicalConservationSolution_of_fvEquilibrium_var {g : ℝ → ℝ}
    {lam : ℝ × ℝ → ℝ} {I Ω : Set ℝ} (hΩ : IsOpen Ω)
    (hlam : ∀ t ∈ I, ∀ x ∈ Ω, lam (t, x) ≠ 0) {u : ℝ × ℝ → ℝ}
    (hft : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) i) t)
    (hfx : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i : Fin 2,
      DifferentiableAt ℝ
        (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ fvEquilibrium g (lam (t, y)) (u (t, y))) i) x)
    (hbal : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i : Fin 2,
      deriv (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) i) t +
        deriv (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ
          fvEquilibrium g (lam (t, y)) (u (t, y))) i) x = 0) :
    IsClassicalConservationSolution g I Ω u := by
  rw [isClassicalConservationSolution_iff]
  intro t ht x hx
  have hu_eq : (fun s ↦ u (s, x)) =
      (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) 0) +
        (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) 1) := by
    funext s; exact (fvMoment_fvEquilibrium g (lam (s, x)) (u (s, x))).symm
  have hg_eq : (fun y ↦ g (u (t, y))) =ᶠ[𝓝 x]
      (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ fvEquilibrium g (lam (t, y)) (u (t, y))) 0) +
        (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ fvEquilibrium g (lam (t, y)) (u (t, y))) 1) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦
      (fvMoment_fvVelMatrix_fvEquilibrium g (hlam t ht y hy) (u (t, y))).symm
  have hut_has : HasDerivAt (fun s ↦ u (s, x))
      (deriv (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) 0) t +
        deriv (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) 1) t) t := by
    rw [hu_eq]
    exact (hft t ht x hx 0).hasDerivAt.add (hft t ht x hx 1).hasDerivAt
  have hgx_has : HasDerivAt (fun y ↦ g (u (t, y)))
      (deriv (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ
          fvEquilibrium g (lam (t, y)) (u (t, y))) 0) x +
        deriv (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ
          fvEquilibrium g (lam (t, y)) (u (t, y))) 1) x) x :=
    ((hfx t ht x hx 0).hasDerivAt.add (hfx t ht x hx 1).hasDerivAt).congr_of_eventuallyEq hg_eq
  refine ⟨hut_has.differentiableAt, hgx_has.differentiableAt, ?_⟩
  rw [hut_has.deriv, hgx_has.deriv]
  linarith [hbal t ht x hx 0, hbal t ht x hx 1]

/-- General linear advection witness for `isClassicalConservationSolution_of_fvEquilibrium` and
`isClassicalConservationSolution_of_fvEquilibrium_var`: for $g(v) = c v$, $u(t, x) = x - c t$,
and $\lambda = c \neq 0$, all componentwise balance hypotheses and classical conservation hold. -/
theorem isClassicalConservationSolution_of_fvEquilibrium_advection {c : ℝ} (hc : c ≠ 0) :
    let g : ℝ → ℝ := fun v ↦ c * v
    let u : ℝ × ℝ → ℝ := fun q ↦ q.2 - c * q.1
    (∀ t x : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun s ↦ fvEquilibrium g c (u (s, x)) i) t) ∧
    (∀ t x : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun y ↦ (fvVelMatrix c *ᵥ fvEquilibrium g c (u (t, y))) i) x) ∧
    (∀ t x : ℝ, ∀ i : Fin 2,
      deriv (fun s ↦ fvEquilibrium g c (u (s, x)) i) t +
        deriv (fun y ↦ (fvVelMatrix c *ᵥ fvEquilibrium g c (u (t, y))) i) x = 0) ∧
    IsClassicalConservationSolution g univ univ u := by
  intro g u
  have hf0 : ∀ t x : ℝ, fvEquilibrium g c (u (t, x)) 0 = u (t, x) := fun t x ↦ by
    simp only [fvEquilibrium_zero, g]; field_simp [hc]; ring
  have hf1 : ∀ t x : ℝ, fvEquilibrium g c (u (t, x)) 1 = 0 := fun t x ↦ by
    simp only [fvEquilibrium_one, g]; field_simp [hc]; ring
  have hL0 : ∀ t x : ℝ, (fvVelMatrix c *ᵥ fvEquilibrium g c (u (t, x))) 0 = c * u (t, x) :=
    fun t x ↦ by
      simp only [fvVelMatrix_def, mulVec_diagonal, Matrix.cons_val_zero, hf0 t x]
  have hL1 : ∀ t x : ℝ, (fvVelMatrix c *ᵥ fvEquilibrium g c (u (t, x))) 1 = 0 :=
    fun t x ↦ by
      simp only [fvVelMatrix_def, mulVec_diagonal, Matrix.cons_val_one, hf1 t x, mul_zero]
  have hut_has : ∀ t x : ℝ, HasDerivAt (fun s ↦ u (s, x)) (-c) t := fun t x ↦
    (((hasDerivAt_id t).const_mul c).const_sub x).congr_deriv (by ring)
  have hux_has : ∀ t x : ℝ, HasDerivAt (fun y ↦ c * u (t, y)) c x := fun t x ↦
    (((hasDerivAt_id x).sub_const (c * t)).const_mul c).congr_deriv (by ring)
  have hft0_eq : ∀ x : ℝ, (fun s ↦ fvEquilibrium g c (u (s, x)) 0) = fun s ↦ u (s, x) :=
    fun x ↦ funext fun s ↦ hf0 s x
  have hft1_eq : ∀ x : ℝ, (fun s ↦ fvEquilibrium g c (u (s, x)) 1) = fun _ ↦ (0 : ℝ) :=
    fun x ↦ funext fun s ↦ hf1 s x
  have hfx0_eq : ∀ t : ℝ,
      (fun y ↦ (fvVelMatrix c *ᵥ fvEquilibrium g c (u (t, y))) 0) = fun y ↦ c * u (t, y) :=
    fun t ↦ funext fun y ↦ hL0 t y
  have hfx1_eq : ∀ t : ℝ,
      (fun y ↦ (fvVelMatrix c *ᵥ fvEquilibrium g c (u (t, y))) 1) = fun _ ↦ (0 : ℝ) :=
    fun t ↦ funext fun y ↦ hL1 t y
  have hft : ∀ t x : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun s ↦ fvEquilibrium g c (u (s, x)) i) t := fun t x i ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [hft0_eq x]; exact (hut_has t x).differentiableAt
    · rw [hft1_eq x]; exact differentiableAt_const (0 : ℝ)
  have hfx : ∀ t x : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun y ↦ (fvVelMatrix c *ᵥ fvEquilibrium g c (u (t, y))) i) x :=
    fun t x i ↦ by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [hfx0_eq t]; exact (hux_has t x).differentiableAt
      · rw [hfx1_eq t]; exact differentiableAt_const (0 : ℝ)
  have hbal : ∀ t x : ℝ, ∀ i : Fin 2,
      deriv (fun s ↦ fvEquilibrium g c (u (s, x)) i) t +
        deriv (fun y ↦ (fvVelMatrix c *ᵥ fvEquilibrium g c (u (t, y))) i) x = 0 :=
    fun t x i ↦ by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [hft0_eq x, hfx0_eq t, (hut_has t x).deriv, (hux_has t x).deriv]; ring
      · rw [hft1_eq x, hfx1_eq t, deriv_const, deriv_const]; ring
  refine ⟨hft, hfx, hbal, isClassicalConservationSolution_of_fvEquilibrium hc
    (fun t _ x _ ↦ hft t x) (fun t _ x _ ↦ hfx t x) (fun t _ x _ ↦ hbal t x)⟩

/-- Unconditional non-vacuity witness for `isClassicalConservationSolution_of_fvEquilibrium`
on linear advection $g(v) = 1 \cdot v$, traveling wave $u(t, x) = x - 1 \cdot t$, and
flexible speed $\lambda = 1$ (notice componentwise equilibrium balance with constant $\lambda = 1$
requires unit wave speed $c = \pm 1$; general speeds $c \neq 0$ use $\lambda = c$ in
`isClassicalConservationSolution_of_fvEquilibrium_advection`). -/
theorem isClassicalConservationSolution_of_fvEquilibrium_witness :
    let g : ℝ → ℝ := fun v ↦ (1 : ℝ) * v
    let u : ℝ × ℝ → ℝ := fun q ↦ q.2 - (1 : ℝ) * q.1
    let lam : ℝ := 1
    lam ≠ 0 ∧
    (∀ t x : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun s ↦ fvEquilibrium g lam (u (s, x)) i) t) ∧
    (∀ t x : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun y ↦ (fvVelMatrix lam *ᵥ fvEquilibrium g lam (u (t, y))) i) x) ∧
    (∀ t x : ℝ, ∀ i : Fin 2,
      deriv (fun s ↦ fvEquilibrium g lam (u (s, x)) i) t +
        deriv (fun y ↦ (fvVelMatrix lam *ᵥ fvEquilibrium g lam (u (t, y))) i) x = 0) ∧
    IsClassicalConservationSolution g univ univ u := by
  have hw := isClassicalConservationSolution_of_fvEquilibrium_advection (c := 1) one_ne_zero
  exact ⟨one_ne_zero, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-- Unconditional space-time varying non-vacuity witness for
`isClassicalConservationSolution_of_fvEquilibrium_var`, with genuinely non-constant
$\lambda(t, x) = 2 + (x - t)^2 \ge 2$, $g(v) = v$, and
$u(t, x) = \frac{2\lambda(t, x)}{\lambda(t, x)^2 - 1}$. -/
theorem isClassicalConservationSolution_of_fvEquilibrium_var_witness :
    let g : ℝ → ℝ := fun v ↦ v
    let lam : ℝ × ℝ → ℝ := fun q ↦ 2 + (q.2 - q.1) ^ 2
    let u : ℝ × ℝ → ℝ := fun q ↦ 2 * lam q / (lam q ^ 2 - 1)
    IsOpen (univ : Set ℝ) ∧
    (∀ t ∈ (univ : Set ℝ), ∀ x ∈ (univ : Set ℝ), lam (t, x) ≠ 0) ∧
    (lam (0, 0) ≠ lam (0, 1) ∧ lam (0, 0) ≠ lam (1, 0)) ∧
    (∀ t x : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) i) t) ∧
    (∀ t x : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ
        (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ fvEquilibrium g (lam (t, y)) (u (t, y))) i) x) ∧
    (∀ t x : ℝ, ∀ i : Fin 2,
      deriv (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) i) t +
        deriv (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ
          fvEquilibrium g (lam (t, y)) (u (t, y))) i) x = 0) ∧
    IsClassicalConservationSolution g univ univ u := by
  intro g lam u
  have hlam_ge : ∀ q : ℝ × ℝ, 2 ≤ lam q := fun q ↦ by
    dsimp only [lam]; linarith [sq_nonneg (q.2 - q.1)]
  have hlam_ne : ∀ q : ℝ × ℝ, lam q ≠ 0 := fun q ↦ by linarith [hlam_ge q]
  have hm1 : ∀ q : ℝ × ℝ, 1 + (q.2 - q.1) ^ 2 ≠ 0 := fun q ↦ by positivity
  have hp1 : ∀ q : ℝ × ℝ, 3 + (q.2 - q.1) ^ 2 ≠ 0 := fun q ↦ by positivity
  have hf0 : ∀ t x : ℝ,
      fvEquilibrium g (lam (t, x)) (u (t, x)) 0 = (1 + (x - t) ^ 2)⁻¹ := fun t x ↦ by
    have hL : lam (t, x) = 2 + (x - t) ^ 2 := rfl
    have hne0 := hlam_ne (t, x)
    have hne1 : lam (t, x) - 1 ≠ 0 := by linarith [hlam_ge (t, x)]
    have hne2 : lam (t, x) + 1 ≠ 0 := by linarith [hlam_ge (t, x)]
    have hsq : lam (t, x) ^ 2 - 1 ≠ 0 := by
      have : lam (t, x) ^ 2 - 1 = (lam (t, x) - 1) * (lam (t, x) + 1) := by ring
      rw [this]; exact mul_ne_zero hne1 hne2
    simp only [fvEquilibrium_zero, g, u]
    have h1 : (1 / 2 : ℝ) * (2 * lam (t, x) / (lam (t, x) ^ 2 - 1)) +
        1 / (2 * lam (t, x)) * (2 * lam (t, x) / (lam (t, x) ^ 2 - 1)) =
        (lam (t, x) - 1)⁻¹ := by
      field_simp [hne0, hsq, hne1]; ring
    rw [h1, hL]; congr 1; ring
  have hf1 : ∀ t x : ℝ,
      fvEquilibrium g (lam (t, x)) (u (t, x)) 1 = (3 + (x - t) ^ 2)⁻¹ := fun t x ↦ by
    have hL : lam (t, x) = 2 + (x - t) ^ 2 := rfl
    have hne0 := hlam_ne (t, x)
    have hne1 : lam (t, x) - 1 ≠ 0 := by linarith [hlam_ge (t, x)]
    have hne2 : lam (t, x) + 1 ≠ 0 := by linarith [hlam_ge (t, x)]
    have hsq : lam (t, x) ^ 2 - 1 ≠ 0 := by
      have : lam (t, x) ^ 2 - 1 = (lam (t, x) - 1) * (lam (t, x) + 1) := by ring
      rw [this]; exact mul_ne_zero hne1 hne2
    simp only [fvEquilibrium_one, g, u]
    have h1 : (1 / 2 : ℝ) * (2 * lam (t, x) / (lam (t, x) ^ 2 - 1)) -
        1 / (2 * lam (t, x)) * (2 * lam (t, x) / (lam (t, x) ^ 2 - 1)) =
        (lam (t, x) + 1)⁻¹ := by
      field_simp [hne0, hsq, hne2]; ring
    rw [h1, hL]; congr 1; ring
  have hL0 : ∀ t x : ℝ,
      (fvVelMatrix (lam (t, x)) *ᵥ fvEquilibrium g (lam (t, x)) (u (t, x))) 0 =
        1 + (1 + (x - t) ^ 2)⁻¹ := fun t x ↦ by
    simp only [fvVelMatrix_def, mulVec_diagonal, Matrix.cons_val_zero, hf0 t x, lam]
    field_simp [hm1 (t, x)]; ring
  have hL1 : ∀ t x : ℝ,
      (fvVelMatrix (lam (t, x)) *ᵥ fvEquilibrium g (lam (t, x)) (u (t, x))) 1 =
        -1 + (3 + (x - t) ^ 2)⁻¹ := fun t x ↦ by
    simp only [fvVelMatrix_def, mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_zero,
      hf1 t x, lam]
    field_simp [hp1 (t, x)]; ring
  have hft0 : ∀ t x : ℝ,
      HasDerivAt (fun s ↦ (1 + (x - s) ^ 2)⁻¹)
        (2 * (x - t) / (1 + (x - t) ^ 2) ^ 2) t := fun t x ↦
    (((((hasDerivAt_id t).const_sub x).pow 2).const_add (1 : ℝ)).inv
      (by dsimp; positivity)).congr_deriv (by dsimp; simp only [pow_one]; ring)
  have hft1 : ∀ t x : ℝ,
      HasDerivAt (fun s ↦ (3 + (x - s) ^ 2)⁻¹)
        (2 * (x - t) / (3 + (x - t) ^ 2) ^ 2) t := fun t x ↦
    (((((hasDerivAt_id t).const_sub x).pow 2).const_add (3 : ℝ)).inv
      (by dsimp; positivity)).congr_deriv (by dsimp; simp only [pow_one]; ring)
  have hfx0 : ∀ t x : ℝ,
      HasDerivAt (fun y ↦ 1 + (1 + (y - t) ^ 2)⁻¹)
        (-(2 * (x - t) / (1 + (x - t) ^ 2) ^ 2)) x := fun t x ↦
    ((((((hasDerivAt_id x).sub_const t).pow 2).const_add (1 : ℝ)).inv
      (by dsimp; positivity)).const_add (1 : ℝ)).congr_deriv
        (by dsimp; simp only [pow_one]; ring)
  have hfx1 : ∀ t x : ℝ,
      HasDerivAt (fun y ↦ -1 + (3 + (y - t) ^ 2)⁻¹)
        (-(2 * (x - t) / (3 + (x - t) ^ 2) ^ 2)) x := fun t x ↦
    ((((((hasDerivAt_id x).sub_const t).pow 2).const_add (3 : ℝ)).inv
      (by dsimp; positivity)).const_add (-1 : ℝ)).congr_deriv
        (by dsimp; simp only [pow_one]; ring)
  have hft0_eq : ∀ x : ℝ,
      (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) 0) = fun s ↦ (1 + (x - s) ^ 2)⁻¹ :=
    fun x ↦ funext fun s ↦ hf0 s x
  have hft1_eq : ∀ x : ℝ,
      (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) 1) = fun s ↦ (3 + (x - s) ^ 2)⁻¹ :=
    fun x ↦ funext fun s ↦ hf1 s x
  have hfx0_eq : ∀ t : ℝ,
      (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ fvEquilibrium g (lam (t, y)) (u (t, y))) 0) =
        fun y ↦ 1 + (1 + (y - t) ^ 2)⁻¹ := fun t ↦ funext fun y ↦ hL0 t y
  have hfx1_eq : ∀ t : ℝ,
      (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ fvEquilibrium g (lam (t, y)) (u (t, y))) 1) =
        fun y ↦ -1 + (3 + (y - t) ^ 2)⁻¹ := fun t ↦ funext fun y ↦ hL1 t y
  have hft_all : ∀ t x : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) i) t := fun t x i ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [hft0_eq x]; exact (hft0 t x).differentiableAt
    · rw [hft1_eq x]; exact (hft1 t x).differentiableAt
  have hfx_all : ∀ t x : ℝ, ∀ i : Fin 2,
      DifferentiableAt ℝ
        (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ fvEquilibrium g (lam (t, y)) (u (t, y))) i) x :=
    fun t x i ↦ by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [hfx0_eq t]; exact (hfx0 t x).differentiableAt
      · rw [hfx1_eq t]; exact (hfx1 t x).differentiableAt
  have hbal_all : ∀ t x : ℝ, ∀ i : Fin 2,
      deriv (fun s ↦ fvEquilibrium g (lam (s, x)) (u (s, x)) i) t +
        deriv (fun y ↦ (fvVelMatrix (lam (t, y)) *ᵥ
          fvEquilibrium g (lam (t, y)) (u (t, y))) i) x = 0 := fun t x i ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [hft0_eq x, hfx0_eq t, (hft0 t x).deriv, (hfx0 t x).deriv]; ring
    · rw [hft1_eq x, hfx1_eq t, (hft1 t x).deriv, (hfx1 t x).deriv]; ring
  have hlam_all : ∀ t ∈ (univ : Set ℝ), ∀ x ∈ (univ : Set ℝ), lam (t, x) ≠ 0 :=
    fun t _ x _ ↦ hlam_ne (t, x)
  have hvar_diff : lam (0, 0) ≠ lam (0, 1) ∧ lam (0, 0) ≠ lam (1, 0) := by
    simp only [lam]; norm_num
  exact ⟨isOpen_univ, hlam_all, hvar_diff, hft_all, hfx_all, hbal_all,
    isClassicalConservationSolution_of_fvEquilibrium_var isOpen_univ hlam_all
      (fun t _ x _ ↦ hft_all t x) (fun t _ x _ ↦ hfx_all t x) (fun t _ x _ ↦ hbal_all t x)⟩

/-! ### 4. Viscous Chapman--Enskog Moments and Upwind KFDS Interface Fluxes -/

/-- Viscous distribution correction
$\mathbf{f}^{\mathrm{eq}}_v = \frac{1}{2}\nu u_x
\left[\frac{1}{\lambda},\; -\frac{1}{\lambda}\right]^T$
(`TV-KFDS_V1.1.tex`, Eqs. (980) and (2569)). -/
def fvViscousEquilibrium (ν ux lam : ℝ) : Fin 2 → ℝ :=
  ![(1 / 2) * ν * ux * (1 / lam), -((1 / 2) * ν * ux * (1 / lam))]

/-- Discrete Chapman--Enskog distribution
$\mathbf{f}^{\mathrm{CE}} = \mathbf{f}^{\mathrm{eq}} - \mathbf{f}^{\mathrm{eq}}_v$
(`TV-KFDS_V1.1.tex`, Eqs. (979) and (2565)). -/
def fvChapmanEnskog (g : ℝ → ℝ) (lam ν u ux : ℝ) : Fin 2 → ℝ :=
  fvEquilibrium g lam u - fvViscousEquilibrium ν ux lam

theorem fvViscousEquilibrium_def (ν ux lam : ℝ) :
    fvViscousEquilibrium ν ux lam =
      ![(1 / 2) * ν * ux * (1 / lam), -((1 / 2) * ν * ux * (1 / lam))] := rfl

theorem fvChapmanEnskog_def (g : ℝ → ℝ) (lam ν u ux : ℝ) :
    fvChapmanEnskog g lam ν u ux = fvEquilibrium g lam u - fvViscousEquilibrium ν ux lam := rfl

/-- Zeroth moment of `fvViscousEquilibrium`: $\mathbf{P}\mathbf{f}^{\mathrm{eq}}_v = 0$
(`TV-KFDS_V1.1.tex`, Eq. (2596)). -/
@[simp, grind =] theorem fvMoment_fvViscousEquilibrium (ν ux lam : ℝ) :
    fvMoment (fvViscousEquilibrium ν ux lam) = 0 := by simp [fvMoment, fvViscousEquilibrium]

/-- First moment of `fvViscousEquilibrium` for $\lambda \neq 0$:
$\mathbf{P}\Lambda\mathbf{f}^{\mathrm{eq}}_v = \nu u_x$ (`TV-KFDS_V1.1.tex`, Eq. (2610)). -/
theorem fvMoment_fvVelMatrix_fvViscousEquilibrium (ν ux : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    fvMoment (fvVelMatrix lam *ᵥ fvViscousEquilibrium ν ux lam) = ν * ux := by
  simp only [fvMoment_apply, fvVelMatrix_def, mulVec_diagonal, fvViscousEquilibrium_def,
    Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hlam]; ring

/-- Second moment of `fvViscousEquilibrium` vanishes identically:
$\mathbf{P}\Lambda^2\mathbf{f}^{\mathrm{eq}}_v = 0$ (`TV-KFDS_V1.1.tex`, Eq. (2621)). -/
@[simp, grind =] theorem fvMoment_fvVelMatrix_sq_fvViscousEquilibrium (ν ux lam : ℝ) :
    fvMoment ((fvVelMatrix lam ^ 2) *ᵥ fvViscousEquilibrium ν ux lam) = 0 := by
  rw [fvVelMatrix_sq]; simp [fvMoment, fvViscousEquilibrium, mulVec_diagonal]

/-- Absolute-velocity moment of `fvViscousEquilibrium` vanishes:
$\mathbf{P}|\Lambda|\mathbf{f}^{\mathrm{eq}}_v = 0$. -/
@[simp, grind =] theorem fvMoment_fvVelMatrixAbs_fvViscousEquilibrium (ν ux lam : ℝ) :
    fvMoment (fvVelMatrixAbs lam *ᵥ fvViscousEquilibrium ν ux lam) = 0 := by
  simp [fvMoment, fvVelMatrixAbs, fvViscousEquilibrium, mulVec_diagonal]

/-- Positive split moment of `fvViscousEquilibrium` for $\lambda \neq 0$:
$\mathbf{P}\Lambda^+\mathbf{f}^{\mathrm{eq}}_v = \frac{1}{2}\nu u_x$
(`TV-KFDS_V1.1.tex`, Eq. (2641)). -/
theorem fvMoment_fvVelMatrixPos_fvViscousEquilibrium (ν ux : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    fvMoment (fvVelMatrixPos lam *ᵥ fvViscousEquilibrium ν ux lam) = (1 / 2) * (ν * ux) := by
  rw [fvVelMatrixPos_def, smul_mulVec, add_mulVec, fvMoment_smul, fvMoment_add,
    fvMoment_fvVelMatrix_fvViscousEquilibrium ν ux hlam,
    fvMoment_fvVelMatrixAbs_fvViscousEquilibrium, add_zero]

/-- Negative split moment of `fvViscousEquilibrium` for $\lambda \neq 0$:
$\mathbf{P}\Lambda^-\mathbf{f}^{\mathrm{eq}}_v = \frac{1}{2}\nu u_x$
(`TV-KFDS_V1.1.tex`, Eq. (2641)). -/
theorem fvMoment_fvVelMatrixNeg_fvViscousEquilibrium (ν ux : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    fvMoment (fvVelMatrixNeg lam *ᵥ fvViscousEquilibrium ν ux lam) = (1 / 2) * (ν * ux) := by
  rw [fvVelMatrixNeg_def, smul_mulVec, sub_mulVec, fvMoment_smul, fvMoment_sub,
    fvMoment_fvVelMatrix_fvViscousEquilibrium ν ux hlam,
    fvMoment_fvVelMatrixAbs_fvViscousEquilibrium, sub_zero]

/-- Zeroth moment of `fvChapmanEnskog`: $\mathbf{P}\mathbf{f}^{\mathrm{CE}} = u$
(`TV-KFDS_V1.1.tex`, Eq. (2645)). -/
@[simp, grind =] theorem fvMoment_fvChapmanEnskog (g : ℝ → ℝ) (lam ν u ux : ℝ) :
    fvMoment (fvChapmanEnskog g lam ν u ux) = u := by
  rw [fvChapmanEnskog_def, fvMoment_sub, fvMoment_fvEquilibrium, fvMoment_fvViscousEquilibrium,
    sub_zero]

/-- First moment of `fvChapmanEnskog` for $\lambda \neq 0$:
$\mathbf{P}\Lambda\mathbf{f}^{\mathrm{CE}} = g(u) - \nu u_x$
(`TV-KFDS_V1.1.tex`, Eq. (2646)). -/
theorem fvMoment_fvVelMatrix_fvChapmanEnskog (g : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (ν u ux : ℝ) :
    fvMoment (fvVelMatrix lam *ᵥ fvChapmanEnskog g lam ν u ux) = g u - ν * ux := by
  rw [fvChapmanEnskog_def, mulVec_sub, fvMoment_sub,
    fvMoment_fvVelMatrix_fvEquilibrium g hlam u,
    fvMoment_fvVelMatrix_fvViscousEquilibrium ν ux hlam]

/-- Kinetic upwind interface flux
$\mathbf{h}_{j+1/2} = \Lambda^+ \mathbf{f}_L + \Lambda^- \mathbf{f}_R$
(`TV-KFDS_V1.1.tex`, Eq. (403)). -/
def kfdsKineticFlux (lam : ℝ) (fL fR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fvVelMatrixPos lam *ᵥ fL + fvVelMatrixNeg lam *ᵥ fR

theorem kfdsKineticFlux_def (lam : ℝ) (fL fR : Fin 2 → ℝ) :
    kfdsKineticFlux lam fL fR = fvVelMatrixPos lam *ᵥ fL + fvVelMatrixNeg lam *ᵥ fR := rfl

/-- Average-minus-diffusive decomposition of the kinetic upwind interface flux:
$\mathbf{h}_{j+1/2} = \frac{1}{2}(\Lambda\mathbf{f}_R + \Lambda\mathbf{f}_L)
- \frac{1}{2}|\Lambda|(\mathbf{f}_R - \mathbf{f}_L)$ (`TV-KFDS_V1.1.tex`, Eq. (411)). -/
theorem kfdsKineticFlux_eq_avg_sub_diffusive (lam : ℝ) (fL fR : Fin 2 → ℝ) :
    kfdsKineticFlux lam fL fR =
      (1 / 2 : ℝ) • (fvVelMatrix lam *ᵥ fR + fvVelMatrix lam *ᵥ fL) -
        (1 / 2 : ℝ) • (fvVelMatrixAbs lam *ᵥ (fR - fL)) := by
  rw [kfdsKineticFlux_def, fvVelMatrixPos_def, fvVelMatrixNeg_def, smul_mulVec, smul_mulVec,
    add_mulVec, sub_mulVec, mulVec_sub]
  ext i; simp; ring

/-- Macroscopic Kinetic Flux Difference Splitting (KFDS) interface flux
$g_{j+1/2}^{\mathrm{KFDS}} = \frac{1}{2}(g(u_L) + g(u_R)) - \frac{1}{2}|\lambda|(u_R - u_L)$
(`TV-KFDS_V1.1.tex`, Eqs. (434)--(438) and (595)). -/
def kfdsInterfaceFlux (g : ℝ → ℝ) (lam uL uR : ℝ) : ℝ :=
  (1 / 2) * (g uL + g uR) - (1 / 2) * |lam| * (uR - uL)

theorem kfdsInterfaceFlux_def (g : ℝ → ℝ) (lam uL uR : ℝ) :
    kfdsInterfaceFlux g lam uL uR =
      (1 / 2) * (g uL + g uR) - (1 / 2) * |lam| * (uR - uL) := rfl

@[simp, grind =] theorem kfdsInterfaceFlux_self (g : ℝ → ℝ) (lam u : ℝ) :
    kfdsInterfaceFlux g lam u u = g u := by rw [kfdsInterfaceFlux_def]; ring

/-- Split-flux representation $g_{j+1/2}^{\mathrm{KFDS}} = g^+(u_L) + g^-(u_R)$
(`TV-KFDS_V1.1.tex`, Eq. (590)). -/
theorem kfdsInterfaceFlux_eq_split_sum (g : ℝ → ℝ) (lam uL uR : ℝ) :
    kfdsInterfaceFlux g lam uL uR = fvSplitFluxPos g lam uL + fvSplitFluxNeg g lam uR := by
  rw [kfdsInterfaceFlux_def, fvSplitFluxPos_def, fvSplitFluxNeg_def]; ring

/-- Moment recovery: for $\lambda \neq 0$, taking `fvMoment` of `kfdsKineticFlux` on
`fvEquilibrium` recovers `kfdsInterfaceFlux` (`TV-KFDS_V1.1.tex`, lines 428--440). -/
theorem fvMoment_kfdsKineticFlux_fvEquilibrium (g : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (uL uR : ℝ) :
    fvMoment (kfdsKineticFlux lam (fvEquilibrium g lam uL) (fvEquilibrium g lam uR)) =
      kfdsInterfaceFlux g lam uL uR := by
  rw [kfdsKineticFlux_def, fvMoment_add, fvMoment_fvVelMatrixPos_fvEquilibrium g hlam uL,
    fvMoment_fvVelMatrixNeg_fvEquilibrium g hlam uR, kfdsInterfaceFlux_eq_split_sum]

/-- Exact bridge to `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` with speed $|\lambda|$. -/
theorem kfdsInterfaceFlux_eq_laxFriedrichsFlux (g : ℝ → ℝ) (lam uL uR : ℝ) :
    kfdsInterfaceFlux g lam uL uR = laxFriedrichsFlux g |lam| uL uR := by
  rw [kfdsInterfaceFlux_def, laxFriedrichsFlux_def]; simp only [smul_eq_mul]; ring

/-- Exact bridge to `rusanovFlux` with dissipation $|\lambda|$. -/
theorem kfdsInterfaceFlux_eq_rusanovFlux (g : ℝ → ℝ) (lam uL uR : ℝ) :
    kfdsInterfaceFlux g lam uL uR = rusanovFlux g |lam| uL uR := by
  rw [kfdsInterfaceFlux_def, rusanovFlux_def]; ring

end Papers.arxiv_2409_20101
