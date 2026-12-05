module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Farrell, D. Eaton, P. Chitnelawong,
   K. Bencheikh, B. P. van Zyl, "Preserving the Hermiticity of the One-Body Density Matrix for a
   Non-Interacting Fermi Gas", arXiv:2402.02206v1, https://arxiv.org/abs/2402.02206, DOI:
   https://doi.org/10.1088/1751-8121/ad74be. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02206.DensityMatrixDefs
public import PaperLib.Analysis.Fourier.RadialBessel
public import PaperLib.Analysis.StokesOseenExterior.DyadicMultiplier
public import TauCeti.Analysis.Fourier.L2Multiplier

import Papers.arxiv_2402_02206.BesselMoments
import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Free Fermi-Sea Fourier Projector and Thomas--Fermi Kernel Representation

This module formalizes the exact $d$-dimensional free Fermi-sea Fourier multiplier projector on
$L^2(\mathbb{R}^d, \mathbb{C})$, proves its self-adjointness and idempotency, evaluates the exact
inverse Fourier transform of the Fermi ball as the Thomas--Fermi Kirzhnits zeroth-order kernel
`kodmA0` ($g = 1$) in every spatial dimension $d \ge 1$, and establishes the integral-kernel
representation on Schwartz wavefunctions for `arXiv:2402.02206v1` under standard Lean axioms.

## Main declarations

* `fermiSeaSymbol`, `fermiSeaSymbol_def`, `coeFn_fermiSeaSymbol`: $L^\infty$ Fourier symbol
  $\mathbf{1}_{\|\mathbf{p}\| \le \hbar k_F} = \mathbf{1}_{\overline{B}(0, k_F / (2\pi))}$.
* `fermiSeaProjector`, `fermiSeaProjector_def`, `fermiSeaProjector_apply`,
  `fermiSeaProjector_isSelfAdjoint`, `fermiSeaProjector_idempotent`,
  `fermiSeaProjector_idempotent_apply`: exact $L^2(\mathbb{R}^d, \mathbb{C})$ Fermi-sea
  orthogonal projector and its Hermiticity ($\hat{\rho}^\dagger = \hat{\rho}$) and idempotency
  ($\hat{\rho}^2 = \hat{\rho}$).
* `fourierInv_fermiBall_eq_kodmA0_of_pos`, `fourierInv_fermiBall_eq_kodmA0`: exact inverse Fourier
  transform of the Fermi ball indicator in all dimensions $d \ge 1$.
* `fermiSeaProjector_coeFn_eq_integral_kodmA0`, `gvodmCartesian_const_eq_kodmA0`,
  `fermiSeaProjector_coeFn_eq_integral_gvodmCartesian`: integral-kernel representation of
  `fermiSeaProjector` on Schwartz functions $\varphi \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$
  against `kodmA0` and uniform-$V_0$ `gvodmCartesian`.

## Source correspondence

* `section_Introduction.tex:18-19`,
  `section_Summary.tex:4`: Hermiticity and idempotency
  ($\hat{\rho}^2 = \hat{\rho}$) of the exact zero-temperature free Fermi-gas one-body density
  matrix operator and its identification with `kodmA0` / `gvodmCartesian` at constant potential.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_02206

open Filter InnerProductSpace Laplacian MeasureTheory Set
open scoped Real FourierTransform ENNReal Gradient InnerProductSpace RealInnerProductSpace
open scoped SchwartzMap

/-! ### 1. Fermi-Sea $L^\infty$ Symbol and $L^2$ Projector -/

/-- The $L^\infty(\mathbb{R}^d; \mathbb{C})$ Fermi-sea indicator symbol
$\mathbf{1}_{\overline{B}(0, k_F / (2\pi))}$. -/
def fermiSeaSymbol (d : ℕ) (kF : ℝ) : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.PDE.indicatorSymbolLp
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (kF / (2 * Real.pi)))
    measurableSet_closedBall

/-- Function-level unfolding of `fermiSeaSymbol`. -/
theorem fermiSeaSymbol_def (d : ℕ) (kF : ℝ) :
    fermiSeaSymbol d kF =
      TauCeti.PDE.indicatorSymbolLp
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (kF / (2 * Real.pi)))
        measurableSet_closedBall := by
  rfl

/-- Almost-everywhere pointwise value of `fermiSeaSymbol`. -/
theorem coeFn_fermiSeaSymbol (d : ℕ) (kF : ℝ) :
    (fermiSeaSymbol d kF : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (kF / (2 * Real.pi))).indicator
        (fun _ ↦ (1 : ℂ)) :=
  TauCeti.PDE.coeFn_indicatorSymbolLp _ _

private lemma star_fermiSeaSymbol (d : ℕ) (kF : ℝ) :
    star (fermiSeaSymbol d kF) = fermiSeaSymbol d kF := by
  apply Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_star (fermiSeaSymbol d kF),
    coeFn_fermiSeaSymbol d kF] with ξ hstar hcoe
  rw [hstar, Pi.star_apply, hcoe]
  by_cases hξ : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (kF / (2 * Real.pi)) <;>
    simp [hξ]

private lemma fermiSeaSymbol_smul_self (d : ℕ) (kF : ℝ) :
    (fermiSeaSymbol d kF • fermiSeaSymbol d kF :
        Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      fermiSeaSymbol d kF := by
  apply Lp.ext
  filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := ∞) (fermiSeaSymbol d kF)
      (fermiSeaSymbol d kF), coeFn_fermiSeaSymbol d kF] with ξ hsmul hcoe
  rw [hsmul, Pi.smul_apply', smul_eq_mul, hcoe]
  by_cases hξ : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (kF / (2 * Real.pi)) <;>
    simp [hξ]

/-- The free Fermi-sea $L^2(\mathbb{R}^d, \mathbb{C})$ Fourier-multiplier projector
$\hat{\rho} = \mathcal{F}^{-1} \circ M_{\mathbf{1}_{\overline{B}(0, k_F/(2\pi))}} \circ
\mathcal{F}$. -/
def fermiSeaProjector (d : ℕ) (kF : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  MeasureTheory.Lp.fourierMultiplierCLM ℂ (fermiSeaSymbol d kF)

/-- Function-level unfolding of `fermiSeaProjector`. -/
theorem fermiSeaProjector_def (d : ℕ) (kF : ℝ) :
    fermiSeaProjector d kF = MeasureTheory.Lp.fourierMultiplierCLM ℂ (fermiSeaSymbol d kF) := by
  rfl

/-- Pointwise evaluation of `fermiSeaProjector`. -/
@[simp, grind =]
theorem fermiSeaProjector_apply (d : ℕ) (kF : ℝ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    fermiSeaProjector d kF ψ =
      MeasureTheory.Lp.fourierMultiplierCLM ℂ (fermiSeaSymbol d kF) ψ := by
  rfl

/-- Hermiticity (self-adjointness) of the exact free Fermi-sea projector on
$L^2(\mathbb{R}^d, \mathbb{C})$. -/
theorem fermiSeaProjector_isSelfAdjoint (d : ℕ) (kF : ℝ) :
    IsSelfAdjoint (fermiSeaProjector d kF) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', fermiSeaProjector_def,
    MeasureTheory.Lp.adjoint_fourierMultiplierCLM, star_fermiSeaSymbol]

/-- Operator idempotency $\hat{\rho}^2 = \hat{\rho}$ of the exact free Fermi-sea projector on
$L^2(\mathbb{R}^d, \mathbb{C})$. -/
theorem fermiSeaProjector_idempotent (d : ℕ) (kF : ℝ) :
    fermiSeaProjector d kF ∘L fermiSeaProjector d kF = fermiSeaProjector d kF := by
  rw [fermiSeaProjector_def, MeasureTheory.Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM,
    fermiSeaSymbol_smul_self]

/-- Pointwise idempotency $\hat{\rho}(\hat{\rho}\,\psi) = \hat{\rho}\,\psi$ of the exact free
Fermi-sea projector. -/
theorem fermiSeaProjector_idempotent_apply (d : ℕ) (kF : ℝ)
    (ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    fermiSeaProjector d kF (fermiSeaProjector d kF ψ) = fermiSeaProjector d kF ψ := by
  change (fermiSeaProjector d kF ∘L fermiSeaProjector d kF) ψ = fermiSeaProjector d kF ψ
  rw [fermiSeaProjector_idempotent]

/-! ### 2. Exact Inverse Fourier Transform of the Fermi Ball -/

private lemma fourierInv_fermiBall_finOne {kF : ℝ} (hkF : 0 < kF)
    {s : EuclideanSpace ℝ (Fin 1)} (hs : s ≠ 0) :
    𝓕⁻ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (kF / (2 * π))).indicator
        (fun _ ↦ (1 : ℂ))) s =
      ((kF ^ 1 / (2 * π * (kF * ‖s‖)) ^ ((1 : ℝ) / 2) *
          Real.besselJ ((1 : ℝ) / 2) (kF * ‖s‖) : ℝ) : ℂ) := by
  have hs0 : s 0 ≠ 0 := by
    intro h0
    apply hs
    ext i
    fin_cases i
    exact h0
  have hnorm : ‖s‖ = |s 0| := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  set R : ℝ := kF / (2 * π)
  have hR_pos : 0 < R := by positivity
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have he_apply : ∀ t : ℝ, e t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := fun t ↦ rfl
  have hdist : ∀ t : ℝ, e t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R ↔
      t ∈ Set.Icc (-R) R := by
    intro t
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, he_apply]
    simp [Real.sqrt_sq_eq_abs, abs_le]
  have hinner : ∀ t : ℝ, ⟪e t, s⟫_ℝ = t * s 0 := by
    intro t
    rw [PiLp.inner_apply, he_apply]
    simp [mul_comm]
  have hf_int : 𝓕⁻ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R).indicator
      (fun _ ↦ (1 : ℂ))) s =
      ∫ t : ℝ, (Set.Icc (-R) R).indicator
        (fun u ↦ Complex.exp (((2 * π * s 0 : ℝ) : ℂ) * Complex.I * (u : ℂ))) t := by
    rw [Real.fourierInv_eq', ← he.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    by_cases ht : t ∈ Set.Icc (-R) R
    · have ht' : e t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R := (hdist t).mpr ht
      simp only [Set.indicator_of_mem ht, Set.indicator_of_mem ht', smul_eq_mul, mul_one,
        hinner t]
      congr 1; push_cast; ring
    · have ht' : e t ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R := by
        simpa [hdist t] using ht
      simp [ht, ht']
  have hc_ne : (((2 * π * s 0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hs0
  have hIcc : (∫ t : ℝ, (Set.Icc (-R) R).indicator
      (fun u ↦ Complex.exp (((2 * π * s 0 : ℝ) : ℂ) * Complex.I * (u : ℂ))) t) =
      Complex.sin ((kF * s 0 : ℝ) : ℂ) / ((π * s 0 : ℝ) : ℂ) := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), integral_exp_mul_complex hc_ne]
    have harg1 : ((2 * π * s 0 : ℝ) : ℂ) * Complex.I * (R : ℂ) =
        ((kF * s 0 : ℝ) : ℂ) * Complex.I := by
      simp only [R]; push_cast; field_simp [Real.pi_ne_zero]
    have harg2 : ((2 * π * s 0 : ℝ) : ℂ) * Complex.I * ((-R : ℝ) : ℂ) =
        -((kF * s 0 : ℝ) : ℂ) * Complex.I := by
      simp only [R]; push_cast; field_simp [Real.pi_ne_zero]
    rw [harg1, harg2, Complex.exp_mul_I, show -((kF * s 0 : ℝ) : ℂ) * Complex.I =
      (-((kF * s 0 : ℝ) : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    have hden : ((π * s 0 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hs0)
    push_cast
    field_simp [hden, Complex.I_ne_zero]
    ring
  rw [hf_int, hIcc]
  have hsabs_pos : 0 < |s 0| := abs_pos.mpr hs0
  have hz_pos : 0 < kF * ‖s‖ := by rw [hnorm]; positivity
  have hreal : kF ^ 1 / (2 * π * (kF * ‖s‖)) ^ ((1 : ℝ) / 2) *
      Real.besselJ ((1 : ℝ) / 2) (kF * ‖s‖) =
      Real.sin (kF * s 0) / (π * s 0) := by
    rw [pow_one, Real.besselJ_one_half hz_pos, ← Real.sqrt_eq_rpow, hnorm]
    have hsq : √(2 / (π * (kF * |s 0|))) / √(2 * π * (kF * |s 0|)) =
        (π * (kF * |s 0|))⁻¹ := by
      rw [← Real.sqrt_div (by positivity),
        show (2 / (π * (kF * |s 0|))) / (2 * π * (kF * |s 0|)) =
          ((π * (kF * |s 0|))⁻¹) ^ 2 by field_simp,
        Real.sqrt_sq (by positivity)]
    have hrhs : Real.sin (kF * |s 0|) / (π * |s 0|) = Real.sin (kF * s 0) / (π * s 0) := by
      rcases le_or_gt 0 (s 0) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, mul_neg, Real.sin_neg, neg_div_neg_eq]
    calc
      kF / √(2 * π * (kF * |s 0|)) * (√(2 / (π * (kF * |s 0|))) * Real.sin (kF * |s 0|))
        = kF * (√(2 / (π * (kF * |s 0|))) / √(2 * π * (kF * |s 0|))) * Real.sin (kF * |s 0|) := by
          ring
      _ = kF * (π * (kF * |s 0|))⁻¹ * Real.sin (kF * |s 0|) := by rw [hsq]
      _ = Real.sin (kF * |s 0|) / (π * |s 0|) := by
          field_simp [hkF.ne', Real.pi_ne_zero, hsabs_pos.ne']
      _ = Real.sin (kF * s 0) / (π * s 0) := hrhs
  rw [hreal]
  push_cast
  rfl

private lemma integral_rpow_mul_besselJ_sub_one {d : ℕ} (hd : 2 ≤ d) {z : ℝ} (hz : 0 < z) :
    ∫ u in (0 : ℝ)..z, u ^ ((d : ℝ) / 2) * Real.besselJ (((d : ℝ) - 2) / 2) u =
      z ^ ((d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2) z := by
  let ν : ℝ := (d : ℝ) / 2
  have hν_sub : ν - 1 = ((d : ℝ) - 2) / 2 := by simp only [ν]; ring
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hν_ne : ν ≠ 0 := by simp only [ν]; positivity
  let F : ℝ → ℝ := fun u ↦ (2 : ℝ) ^ (-ν) * u ^ d * Real.besselJOrderReduced ν (u ^ 2)
  let f : ℝ → ℝ := fun u ↦ (2 : ℝ) ^ (-(ν - 1)) * u ^ (d - 1) *
    Real.besselJOrderReduced (ν - 1) (u ^ 2)
  have hF_eq : ∀ u : ℝ, 0 ≤ u → F u = u ^ ν * Real.besselJ ν u := by
    intro u hu
    rw [Real.besselJ_eq_rpow_mul_besselJOrderReduced]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hd0 : d ≠ 0 := by omega
      simp [F, hd0, Real.zero_rpow hν_ne]
    · have hpow : u ^ ν * (u / 2) ^ ν = (2 : ℝ) ^ (-ν) * u ^ d := by
        rw [div_eq_mul_inv, Real.mul_rpow hu (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), ← mul_assoc, ← Real.rpow_add hu_pos,
          show ν + ν = (d : ℝ) by simp only [ν]; ring, Real.rpow_natCast]
        ring
      simp only [F]
      rw [← mul_assoc, hpow]
  have hf_eq : ∀ u : ℝ, 0 ≤ u → f u = u ^ ν * Real.besselJ (ν - 1) u := by
    intro u hu
    rw [Real.besselJ_eq_rpow_mul_besselJOrderReduced]
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hd1 : d - 1 ≠ 0 := by omega
      simp [f, hd1, Real.zero_rpow hν_ne]
    · have hpow : u ^ ν * (u / 2) ^ (ν - 1) = (2 : ℝ) ^ (-(ν - 1)) * u ^ (d - 1) := by
        rw [div_eq_mul_inv, Real.mul_rpow hu (by positivity), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), ← mul_assoc, ← Real.rpow_add hu_pos,
          show ν + (ν - 1) = ((d - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; simp only [ν]; ring,
          Real.rpow_natCast]
        ring
      simp only [f]
      rw [← mul_assoc, hpow]
  have hF_zero : F 0 = 0 := by
    have hd0 : d ≠ 0 := by omega
    simp [F, hd0]
  have hF_cont : Continuous F :=
    ((continuous_const.mul (continuous_pow d)).mul
      ((Real.contDiff_besselJOrderReduced ν).continuous.comp (continuous_pow 2)))
  have hf_cont : Continuous f :=
    ((continuous_const.mul (continuous_pow (d - 1))).mul
      ((Real.contDiff_besselJOrderReduced (ν - 1)).continuous.comp (continuous_pow 2)))
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) z, HasDerivAt F (f u) u := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    rw [hf_eq u hu_pos.le]
    refine (hasDerivAt_rpow_mul_besselJ_of_pos ν hu_pos).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hu_pos] with w hw
    exact hF_eq w (le_of_lt hw)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hz hderiv
    (hf_cont.intervalIntegrable 0 z)
    (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hF_zero, sub_zero, hF_eq z hz.le] at hftc
  rw [← hν_sub, ← hftc]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hz.le] at hu
  exact (hf_eq u hu.1).symm

private lemma fourierInv_fermiBall_ge_two {d : ℕ} (hd : 2 ≤ d) {kF : ℝ} (hkF : 0 < kF)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) :
    𝓕⁻ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (kF / (2 * π))).indicator
        (fun _ ↦ (1 : ℂ))) s =
      ((kF ^ d / (2 * π * (kF * ‖s‖)) ^ ((d : ℝ) / 2) *
          Real.besselJ ((d : ℝ) / 2) (kF * ‖s‖) : ℝ) : ℂ) := by
  set R : ℝ := kF / (2 * π)
  have hR_pos : 0 < R := by positivity
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  let g : ℝ → ℂ := (Set.Iic R).indicator (fun _ ↦ (1 : ℂ))
  have hball_eq : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun _ ↦ (1 : ℂ)) =
      fun x ↦ g ‖x‖ := by
    funext x
    simp [g, Set.indicator, Metric.mem_closedBall, dist_zero_right]
  have hg : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖) volume := by
    rw [← hball_eq]
    exact (continuousOn_const.integrableOn_compact
      (isCompact_closedBall 0 R)).integrable_indicator measurableSet_closedBall
  rw [hball_eq, MeasureTheory.fourierInv_radial hd hg hs]
  have hIoi : (∫ t in Ioi (0 : ℝ), g t * (Real.besselJ (((d : ℝ) - 2) / 2) (2 * π * t * ‖s‖) : ℂ) *
      ((t ^ ((d : ℝ) / 2) : ℝ) : ℂ)) =
      ((∫ t in (0 : ℝ)..R,
        Real.besselJ (((d : ℝ) - 2) / 2) (2 * π * t * ‖s‖) * t ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    have hind : (fun t : ℝ ↦ g t * (Real.besselJ (((d : ℝ) - 2) / 2) (2 * π * t * ‖s‖) : ℂ) *
        ((t ^ ((d : ℝ) / 2) : ℝ) : ℂ)) =
        (Set.Iic R).indicator (fun t ↦
          ((Real.besselJ (((d : ℝ) - 2) / 2) (2 * π * t * ‖s‖) * t ^ ((d : ℝ) / 2) : ℝ) : ℂ)) := by
      funext t
      by_cases ht : t ≤ R <;> simp [g, ht]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hR_pos.le, intervalIntegral.integral_ofReal]
  let c : ℝ := 2 * π * ‖s‖
  have hc_pos : 0 < c := by positivity
  have hsubst : (∫ t in (0 : ℝ)..R,
      Real.besselJ (((d : ℝ) - 2) / 2) (2 * π * t * ‖s‖) * t ^ ((d : ℝ) / 2)) =
      c ^ (-((d : ℝ) / 2)) * (c⁻¹ *
        ∫ u in (0 : ℝ)..(kF * ‖s‖),
          u ^ ((d : ℝ) / 2) * Real.besselJ (((d : ℝ) - 2) / 2) u) := by
    have hcongr : (∫ t in (0 : ℝ)..R,
        Real.besselJ (((d : ℝ) - 2) / 2) (2 * π * t * ‖s‖) * t ^ ((d : ℝ) / 2)) =
        ∫ t in (0 : ℝ)..R, c ^ (-((d : ℝ) / 2)) *
          ((c * t) ^ ((d : ℝ) / 2) * Real.besselJ (((d : ℝ) - 2) / 2) (c * t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hR_pos.le] at ht
      have hct : 2 * π * t * ‖s‖ = c * t := by simp only [c]; ring
      rw [hct, Real.mul_rpow hc_pos.le ht.1, Real.rpow_neg hc_pos.le]
      field_simp [Real.rpow_pos_of_pos hc_pos ((d : ℝ) / 2) |>.ne']
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ u ^ ((d : ℝ) / 2) * Real.besselJ (((d : ℝ) - 2) / 2) u) hc_pos.ne',
      mul_zero, smul_eq_mul,
      show c * R = kF * ‖s‖ by simp only [c, R]; field_simp [Real.pi_ne_zero]]
  rw [hIoi, hsubst, integral_rpow_mul_besselJ_sub_one hd (mul_pos hkF hs_pos), ← Complex.ofReal_mul]
  congr 1
  have h1 : (2 * π * ‖s‖ ^ (-(((d : ℝ) - 2) / 2))) *
      (c ^ (-((d : ℝ) / 2)) * (c⁻¹ * (kF * ‖s‖) ^ ((d : ℝ) / 2))) =
      kF ^ d / (2 * π * (kF * ‖s‖)) ^ ((d : ℝ) / 2) := by
    have hc_pow : c ^ (-((d : ℝ) / 2)) * c⁻¹ =
        (2 * π) ^ (-((d : ℝ) / 2) - 1) * ‖s‖ ^ (-((d : ℝ) / 2) - 1) := by
      rw [← Real.rpow_neg_one c, ← Real.rpow_add hc_pos]
      simp only [c]
      exact Real.mul_rpow (by positivity) hs_pos.le
    rw [← mul_assoc (c ^ (-((d : ℝ) / 2))) c⁻¹, hc_pow, Real.mul_rpow hkF.le hs_pos.le,
      Real.mul_rpow (by positivity) (mul_pos hkF hs_pos).le,
      Real.mul_rpow hkF.le hs_pos.le, ← Real.rpow_natCast kF d]
    have hexp_2pi : 2 * π * (2 * π) ^ (-((d : ℝ) / 2) - 1) = (2 * π) ^ (-((d : ℝ) / 2)) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2 * π)]
      rw [← Real.rpow_add (by positivity : 0 < 2 * π)]
      congr 1; ring
    have hexp_s : ‖s‖ ^ (-(((d : ℝ) - 2) / 2)) * ‖s‖ ^ (-((d : ℝ) / 2) - 1) * ‖s‖ ^ ((d : ℝ) / 2) =
        ‖s‖ ^ (-((d : ℝ) / 2)) := by
      rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
      congr 1; ring
    have hexp_kF : kF ^ (d : ℝ) = kF ^ ((d : ℝ) / 2) * kF ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add hkF]
      congr 1; ring
    calc
      2 * π * ‖s‖ ^ (-(((d : ℝ) - 2) / 2)) *
          ((2 * π) ^ (-((d : ℝ) / 2) - 1) * ‖s‖ ^ (-((d : ℝ) / 2) - 1) *
            (kF ^ ((d : ℝ) / 2) * ‖s‖ ^ ((d : ℝ) / 2)))
        = (2 * π * (2 * π) ^ (-((d : ℝ) / 2) - 1)) *
            (‖s‖ ^ (-(((d : ℝ) - 2) / 2)) * ‖s‖ ^ (-((d : ℝ) / 2) - 1) *
              ‖s‖ ^ ((d : ℝ) / 2)) * kF ^ ((d : ℝ) / 2) := by ring
      _ = (2 * π) ^ (-((d : ℝ) / 2)) * ‖s‖ ^ (-((d : ℝ) / 2)) * kF ^ ((d : ℝ) / 2) := by
          rw [hexp_2pi, hexp_s]
      _ = kF ^ (d : ℝ) /
            ((2 * π) ^ ((d : ℝ) / 2) * (kF ^ ((d : ℝ) / 2) * ‖s‖ ^ ((d : ℝ) / 2))) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg hs_pos.le, hexp_kF]
          field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < 2 * π) _).ne',
            (Real.rpow_pos_of_pos hs_pos _).ne', (Real.rpow_pos_of_pos hkF _).ne']
  calc
    2 * π * ‖s‖ ^ (-(((d : ℝ) - 2) / 2)) *
        (c ^ (-((d : ℝ) / 2)) * (c⁻¹ * ((kF * ‖s‖) ^ ((d : ℝ) / 2) *
          Real.besselJ ((d : ℝ) / 2) (kF * ‖s‖))))
      = (2 * π * ‖s‖ ^ (-(((d : ℝ) - 2) / 2)) *
          (c ^ (-((d : ℝ) / 2)) * (c⁻¹ * (kF * ‖s‖) ^ ((d : ℝ) / 2)))) *
          Real.besselJ ((d : ℝ) / 2) (kF * ‖s‖) := by ring
    _ = kF ^ d / (2 * π * (kF * ‖s‖)) ^ ((d : ℝ) / 2) *
          Real.besselJ ((d : ℝ) / 2) (kF * ‖s‖) := by rw [h1]

/-- **Exact inverse Fourier transform of the $d$-dimensional Fermi ball** for any positive Fermi
wavenumber $k_F > 0$ and nonzero separation $\mathbf{s} \neq 0$ in all dimensions $d \ge 1$. -/
theorem fourierInv_fermiBall_eq_kodmA0_of_pos {d : ℕ} (hd : 1 ≤ d) {kF : ℝ} (hkF : 0 < kF)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ≠ 0) :
    𝓕⁻ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (kF / (2 * π))).indicator
        (fun _ ↦ (1 : ℂ))) s =
      ((kF ^ d / (2 * π * (kF * ‖s‖)) ^ ((d : ℝ) / 2) *
          Real.besselJ ((d : ℝ) / 2) (kF * ‖s‖) : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simpa using fourierInv_fermiBall_finOne hkF hs
  · exact fourierInv_fermiBall_ge_two hd2 hkF hs

/-- **Thomas--Fermi kernel identity (`g = 1`)**: for any spatial dimension $d \ge 1$, mass
$m > 0$, $\hbar > 0$, constant potential $V_0 < \mu$, and distinct points $\mathbf{r} \neq
\mathbf{r}'$, the inverse Fourier transform of the local Fermi-ball indicator at
$\mathbf{r} - \mathbf{r}'$ equals the Kirzhnits zeroth-order kernel `kodmA0`. -/
theorem fourierInv_fermiBall_eq_kodmA0 {d : ℕ} (hd : 1 ≤ d) {m ħ μ V₀ : ℝ} (hm : 0 < m)
    (hħ : 0 < ħ) (hV₀ : V₀ < μ) {r r' : EuclideanSpace ℝ (Fin d)} (hrr' : r ≠ r') :
    𝓕⁻ ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
        (fermiWavenumber m ħ μ (fun _ ↦ V₀) r / (2 * π))).indicator (fun _ ↦ (1 : ℂ)))
        (r - r') =
      (kodmA0 d 1 m ħ μ (fun _ ↦ V₀) r r' : ℂ) := by
  have hkF : 0 < fermiWavenumber m ħ μ (fun _ ↦ V₀) r :=
    fermiWavenumber_pos hm hħ hV₀
  rw [fourierInv_fermiBall_eq_kodmA0_of_pos hd hkF (sub_ne_zero.mpr hrr'), kodmA0_apply,
    symmRel_def, one_mul]

/-! ### 3. Integral-Kernel Representation on Schwartz Wavefunctions -/

/-- **Integral-kernel representation of `fermiSeaProjector` (`g = 1`)**: for any dimension
$d \ge 1$, $m > 0$, $\hbar > 0$, constant potential $V_0 < \mu$, and Schwartz wavefunction
$\varphi \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$, the action of `fermiSeaProjector` on
$\varphi$ agrees almost everywhere with convolution against the Thomas--Fermi kernel `kodmA0`. -/
theorem fermiSeaProjector_coeFn_eq_integral_kodmA0 {d : ℕ} (hd : 1 ≤ d) {m ħ μ V₀ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hV₀ : V₀ < μ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⇑(fermiSeaProjector d (fermiWavenumber m ħ μ (fun _ ↦ V₀) (0 : EuclideanSpace ℝ (Fin d)))
        (φ.toLp 2)) =ᵐ[volume]
      fun r ↦ ∫ r' : EuclideanSpace ℝ (Fin d),
        (kodmA0 d 1 m ħ μ (fun _ ↦ V₀) r r' : ℂ) * φ r' := by
  let E := EuclideanSpace ℝ (Fin d)
  let kF : ℝ := fermiWavenumber m ħ μ (fun _ ↦ V₀) (0 : E)
  let B : Set E := Metric.closedBall 0 (kF / (2 * π))
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hkF_eq : ∀ r : E, fermiWavenumber m ħ μ (fun _ ↦ V₀) r = kF := fun _ ↦ by
    simp only [kF, fermiWavenumber_apply, fermiWavenumberSq_apply]
  have hB_int : Integrable (B.indicator (fun _ ↦ (1 : ℂ))) volume :=
    (continuousOn_const.integrableOn_compact
      (isCompact_closedBall (0 : E) (kF / (2 * π)))).integrable_indicator hB_meas
  have hint : Integrable (fun ξ : E ↦ B.indicator (fun _ ↦ (1 : ℂ)) ξ • 𝓕 φ ξ) volume := by
    refine (𝓕 φ).integrable.norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact (((measurable_const (a := (1 : ℂ))).indicator hB_meas).aestronglyMeasurable.smul
        (𝓕 φ).continuous.aestronglyMeasurable)
    · rw [smul_eq_mul, norm_mul]
      by_cases hξ : ξ ∈ B <;> simp [hξ]
  have hcoe : ⇑(fermiSeaProjector d kF (φ.toLp 2)) =ᵐ[volume]
      𝓕⁻ (fun ξ : E ↦ B.indicator (fun _ ↦ (1 : ℂ)) ξ • 𝓕 φ ξ) := by
    rw [fermiSeaProjector_def]
    exact TauCeti.PDE.coeFn_fourierMultiplierCLM_schwartz (coeFn_fermiSeaSymbol d kF) φ hint
  refine hcoe.trans (Eventually.of_forall fun r ↦ ?_)
  have hswap : 𝓕⁻ (fun ξ : E ↦ B.indicator (fun _ ↦ (1 : ℂ)) ξ • 𝓕 φ ξ) r =
      ∫ r' : E, 𝓕⁻ (B.indicator (fun _ ↦ (1 : ℂ))) (r - r') * φ r' := by
    let F : E → E → ℂ := fun ξ r' ↦
      B.indicator (fun _ ↦ (1 : ℂ)) ξ *
        Complex.exp ((2 * π * ⟪ξ, r - r'⟫_ℝ : ℝ) * Complex.I) * φ r'
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun z : E × E ↦ B.indicator (fun _ ↦ (1 : ℂ)) z.1)
          (volume.prod volume) :=
        (((measurable_const (a := (1 : ℂ))).indicator hB_meas).comp
          measurable_fst).aestronglyMeasurable
      have h2 : AEStronglyMeasurable
          (fun z : E × E ↦ Complex.exp ((2 * π * ⟪z.1, r - z.2⟫_ℝ : ℝ) * Complex.I))
          (volume.prod volume) :=
        (Continuous.aestronglyMeasurable (by fun_prop))
      have h3 : AEStronglyMeasurable (fun z : E × E ↦ φ z.2) (volume.prod volume) :=
        (φ.continuous.comp continuous_snd).aestronglyMeasurable
      exact (h1.mul h2).mul h3
    have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
      refine (hB_int.norm.mul_prod φ.integrable.norm).mono' hF_meas (.of_forall fun z ↦ ?_)
      dsimp only [Function.uncurry, F]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h_lhs : 𝓕⁻ (fun ξ : E ↦ B.indicator (fun _ ↦ (1 : ℂ)) ξ • 𝓕 φ ξ) r =
        ∫ ξ : E, ∫ r' : E, F ξ r' := by
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, SchwartzMap.fourier_coe, Real.fourier_eq']
      have hcon : Complex.exp ((2 * π * ⟪ξ, r⟫_ℝ : ℝ) * Complex.I) *
          (B.indicator (fun _ ↦ (1 : ℂ)) ξ *
            ∫ r' : E, Complex.exp ((-2 * π * ⟪r', ξ⟫_ℝ : ℝ) * Complex.I) • φ r') =
          (Complex.exp ((2 * π * ⟪ξ, r⟫_ℝ : ℝ) * Complex.I) * B.indicator (fun _ ↦ (1 : ℂ)) ξ) *
            ∫ r' : E, Complex.exp ((-2 * π * ⟪r', ξ⟫_ℝ : ℝ) * Complex.I) * φ r' := by
        simp [smul_eq_mul, mul_assoc]
      rw [hcon, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun r' ↦ ?_)
      dsimp only [F]
      have hexp : Complex.exp ((2 * π * ⟪ξ, r⟫_ℝ : ℝ) * Complex.I) *
          Complex.exp ((-2 * π * ⟪r', ξ⟫_ℝ : ℝ) * Complex.I) =
          Complex.exp ((2 * π * ⟪ξ, r - r'⟫_ℝ : ℝ) * Complex.I) := by
        rw [← Complex.exp_add, real_inner_comm ξ r', inner_sub_right]
        congr 1; push_cast; ring
      calc
        Complex.exp ((2 * π * ⟪ξ, r⟫_ℝ : ℝ) * Complex.I) * B.indicator (fun _ ↦ (1 : ℂ)) ξ *
            (Complex.exp ((-2 * π * ⟪r', ξ⟫_ℝ : ℝ) * Complex.I) * φ r')
          = B.indicator (fun _ ↦ (1 : ℂ)) ξ *
              (Complex.exp ((2 * π * ⟪ξ, r⟫_ℝ : ℝ) * Complex.I) *
                Complex.exp ((-2 * π * ⟪r', ξ⟫_ℝ : ℝ) * Complex.I)) * φ r' := by ring
        _ = F ξ r' := by rw [hexp]
    have h_rhs : ∫ r' : E, 𝓕⁻ (B.indicator (fun _ ↦ (1 : ℂ))) (r - r') * φ r' =
        ∫ r' : E, ∫ ξ : E, F ξ r' := by
      refine integral_congr_ae (Eventually.of_forall fun r' ↦ ?_)
      dsimp only
      rw [Real.fourierInv_eq', ← MeasureTheory.integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp [F, smul_eq_mul, mul_comm, mul_assoc]
    rw [h_lhs, MeasureTheory.integral_integral_swap hF_int, ← h_rhs]
  rw [hswap]
  have : NeZero d := ⟨by omega⟩
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne (volume : Measure E) r] with r' hr'
  have hrr' : r ≠ r' := Ne.symm hr'
  have hker := fourierInv_fermiBall_eq_kodmA0 hd hm hħ hV₀ hrr'
  rw [hkF_eq r] at hker
  rw [hker]

/-- **Uniform-potential specialization**: when $V(\mathbf{x}) \equiv V_0$ is constant, all
$\hbar^2$ Kirzhnits gradient terms in `gvodmCartesian` vanish identically, so `gvodmCartesian`
agrees everywhere with the zeroth-order Thomas--Fermi kernel `kodmA0`. -/
theorem gvodmCartesian_const_eq_kodmA0 (d : ℕ) (g m ħ μ V₀ : ℝ)
    (r r' : EuclideanSpace ℝ (Fin d)) :
    gvodmCartesian d g m ħ μ (fun _ ↦ V₀) r r' =
      (kodmA0 d g m ħ μ (fun _ ↦ V₀) r r' : ℂ) := by
  have hkF2 : fermiWavenumberSq m ħ μ (fun _ : EuclideanSpace ℝ (Fin d) ↦ V₀) =
      fun _ ↦ (2 * m / ħ ^ 2) * (μ - V₀) := by rw [fermiWavenumberSq_def]
  have hkF : fermiWavenumber m ħ μ (fun _ ↦ V₀) (symmCenter r r') =
      fermiWavenumber m ħ μ (fun _ ↦ V₀) r := by
    simp only [fermiWavenumber_apply, fermiWavenumberSq_apply]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin d),
      ∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (2 * m / ħ ^ 2) * (μ - V₀)) x = 0 :=
    fun x ↦ gradient_const x _
  have hgradZ : ∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) (symmCenter r r') = 0 :=
    gradient_const _ 0
  have hgrad0 : (fun R' : EuclideanSpace ℝ (Fin d) ↦
      ⟪∇ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (2 * m / ħ ^ 2) * (μ - V₀)) R',
        ‖symmRel r r'‖⁻¹ • symmRel r r'⟫_ℝ) = fun _ ↦ 0 := by
    funext R'; rw [hgrad R', inner_zero_left]
  rw [gvodmCartesian_apply, gvodm_apply, kodmA0_apply, hkF2,
    congrFun InnerProductSpace.laplacian_const (symmCenter r r'), Pi.zero_apply,
    hgrad (symmCenter r r'), norm_zero, zero_pow two_ne_zero, hgrad0, hgradZ,
    inner_zero_left, hkF]
  simp

/-- **Schwartz-state GVODM integral-kernel bridge ($g = 1$, uniform $V_0$)**: for any $d \ge 1$,
$m > 0$, $\hbar > 0$, constant potential $V_0 < \mu$, and Schwartz wavefunction
$\varphi \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$, `fermiSeaProjector` acts almost everywhere
as integration against `gvodmCartesian`. -/
theorem fermiSeaProjector_coeFn_eq_integral_gvodmCartesian {d : ℕ} (hd : 1 ≤ d) {m ħ μ V₀ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hV₀ : V₀ < μ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⇑(fermiSeaProjector d (fermiWavenumber m ħ μ (fun _ ↦ V₀) (0 : EuclideanSpace ℝ (Fin d)))
        (φ.toLp 2)) =ᵐ[volume]
      fun r ↦ ∫ r' : EuclideanSpace ℝ (Fin d),
        gvodmCartesian d 1 m ħ μ (fun _ ↦ V₀) r r' * φ r' := by
  refine (fermiSeaProjector_coeFn_eq_integral_kodmA0 hd hm hħ hV₀ φ).trans
    (Eventually.of_forall fun r ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun r' ↦ ?_)
  dsimp only
  rw [gvodmCartesian_const_eq_kodmA0]

end Papers.arxiv_2402_02206

end
