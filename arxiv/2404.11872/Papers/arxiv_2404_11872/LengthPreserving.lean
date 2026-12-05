module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunlong Yang, Yanwen Zhao, Jianbo Fang,
   Yanlong Zhang, "On length-preserving and area-preserving inverse curvature flow of planar
   curves with singularities", arXiv:2404.11872, https://arxiv.org/abs/2404.11872, DOI:
   https://doi.org/10.1016/j.jde.2025.113517. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PlanarCurve.LegendreCircle
public import PaperLib.Geometry.PlanarCurve.LegendreSupport
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2404_11872.Defs
public import Papers.arxiv_2404_11872.Flows

import PaperLib.Analysis.Fourier.HigherWirtinger
import PaperLib.Analysis.Fourier.LowerHarmonics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2404_11872.TangentialFlow
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Section 4: The Length-Preserving Inverse Curvature Flow

A priori monotonicity, higher-order decay, and smooth convergence to a circle (or point when
`L₀ = 0`) for the unit-`ℓ` gauge-fixed length-preserving inverse curvature flow of closed
`ℓ`-convex Legendre curves (`arXiv:2404.11872`, Section 4), together with a counterexample showing
that the literal unnormalized length model flow fails to preserve algebraic length. All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and use no
geometric inequalities.

## Source correspondence (`l-convex-2.tex`)

* Lemma (`\label{jx-1}`, `\eqref{At-yy}`): `algebraicLength_eq_of_isLengthPreservingUnitFlow`,
  `hasDerivWithinAt_algebraicArea_lengthFlow`, `jx_1`.
* Proposition: `integral_sq_centeredSupportFun_sub_le_exp`,
  `tendstoInCInfty_centeredSupportFun_of_isLengthPreservingUnitFlow`, `pro3_2`,
  `tendsto_algebraicArea_of_isLengthPreservingUnitFlow`,
  `tendsto_integral_sq_beta_of_isLengthPreservingUnitFlow`,
  `tendsto_integral_sq_deriv_beta_of_isLengthPreservingUnitFlow`.
* Lemma: `lem3_3`.
* Proposition: `jh2_s2`.
* Counterexample for literal unnormalized length model flow (`README.md#formalization-notes`):
  `isClosedUnitLegendreCurve_unnormalizedLengthCounterexampleCurve`,
  `not_lengthPreserving_unnormalizedLengthModelFlow`.
-/

public section

namespace Papers.arxiv_2404_11872

open Geometry MeasureTheory Set Filter intervalIntegral FourierSeries
open scoped ContDiff Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Basic helpers and Lemma `\label{jx-1}` -/

private lemma gaugeFlow_of_length {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) :
    IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
      (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)) γ ν :=
  isLengthPreservingUnitFlow_iff.mp hflow

private lemma closedCurve_of_length {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) {t : ℝ} (ht : 0 ≤ t) :
    ν t = unitOuterNormal ∧ IsClosedUnitLegendreCurve (γ t) :=
  isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow (gaugeFlow_of_length hflow) ht

private lemma integral_two_pi_eq_zero_of_hasDerivAt_periodic {F f : ℝ → ℝ}
    (hF : ∀ θ, HasDerivAt F (f θ) θ) (hf : Continuous f)
    (hper : Function.Periodic F (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
    (hf.intervalIntegrable _ _), show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring,
    hper 0, sub_self]

private lemma integral_two_pi_cos_eq_zero :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 :=
  integral_two_pi_eq_zero_of_hasDerivAt_periodic Real.hasDerivAt_sin Real.continuous_cos
    Real.sin_add_two_pi

private lemma integral_two_pi_sin_eq_zero :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 :=
  integral_two_pi_eq_zero_of_hasDerivAt_periodic
    (fun θ ↦ (Real.hasDerivAt_cos θ).neg.congr_deriv (by ring)) Real.continuous_sin
    fun θ ↦ congrArg Neg.neg (Real.cos_add_two_pi θ)

private lemma contDiff_iteratedDeriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (i : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv i g) := by
  induction i with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ i ih => simpa only [iteratedDeriv_succ] using (contDiff_infty_iff_deriv.mp ih).2

private lemma integral_sq_sub_mean_eq {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (g θ - (∫ u in (0 : ℝ)..(2 * Real.pi), g u) / (2 * Real.pi)) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) ^ 2 / (2 * Real.pi) := by
  set L := ∫ u in (0 : ℝ)..(2 * Real.pi), g u
  set c := L / (2 * Real.pi)
  have h1 : Continuous fun θ ↦ g θ ^ 2 - 2 * g θ * c := by fun_prop
  have h2 : Continuous fun θ ↦ g θ ^ 2 := hg.pow 2
  have h3 : Continuous fun θ ↦ 2 * g θ * c := by fun_prop
  simp_rw [sub_sq]
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub (h2.intervalIntegrable _ _) (h3.intervalIntegrable _ _),
    show (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * g θ * c) =
        (2 * c) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2) - 2 * (L / (2 * Real.pi)) * L +
      2 * Real.pi * (L / (2 * Real.pi)) ^ 2 =
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2) - L ^ 2 / (2 * Real.pi)
  field_simp [Real.two_pi_pos.ne']; ring

/-- Along the length-preserving unit-`ℓ` flow, algebraic length stays equal to its initial
value for all `t ≥ 0`. -/
theorem algebraicLength_eq_of_isLengthPreservingUnitFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) {t : ℝ} (ht : 0 ≤ t) :
    algebraicLength (γ t) (ν t) = algebraicLength γ₀ unitOuterNormal := by
  have hd : ∀ s ≥ 0, HasDerivWithinAt (fun τ ↦ algebraicLength (γ τ) (ν τ)) 0 (Set.Ici 0) s :=
    fun s hs ↦ by
      have h := eqn2_7 (gaugeFlow_of_length hflow) hs
      have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (legendreCurvatureBeta (γ s) (ν s) θ - lengthNonlocalTerm (γ s) (ν s)) = 0 :=
        (isOrthogonalToLowerHarmonics_legendreCurvatureBeta_sub_lengthNonlocalTerm
          hflow.isNonlocalUnitFlow hs).integral_eq_zero (by decide)
      rwa [hzero] at h
  rw [eq_on_Ici_of_hasDerivWithinAt_zero hd ht,
    (isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_length hflow)).2.2.2.1,
    nu_eq_initial_of_isGaugeFixedLegendreFlow (gaugeFlow_of_length hflow) le_rfl]

/-- Along the length-preserving unit-`ℓ` flow, `lengthNonlocalTerm (γ t) (ν t)` is constant. -/
theorem lengthNonlocalTerm_eq_of_isLengthPreservingUnitFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) {t : ℝ} (ht : 0 ≤ t) :
    lengthNonlocalTerm (γ t) (ν t) = lengthNonlocalTerm γ₀ unitOuterNormal := by
  rw [lengthNonlocalTerm_def, lengthNonlocalTerm_def,
    algebraicLength_eq_of_isLengthPreservingUnitFlow hflow ht]

/-- Evolution of algebraic area along the length-preserving unit-`ℓ` flow:
`dA/dt = ∫₀^{2π} β² dθ - L² / (2π)`. -/
theorem hasDerivWithinAt_algebraicArea_lengthFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ algebraicArea (γ s))
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
        algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi))
      (Set.Ici 0) t := by
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_length hflow ht
  have hβc : Continuous (legendreCurvatureBeta (γ t) (ν t)) :=
    hνt ▸ hclosed.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
  refine (eqn2_8 (gaugeFlow_of_length hflow) ht).congr_deriv ?_
  have h1 : Continuous fun θ ↦ legendreCurvatureBeta (γ t) (ν t) θ ^ 2 := hβc.pow 2
  have h2 : Continuous fun θ ↦
      lengthNonlocalTerm (γ t) (ν t) * legendreCurvatureBeta (γ t) (ν t) θ :=
    continuous_const.mul hβc
  simp_rw [show ∀ θ, legendreCurvatureBeta (γ t) (ν t) θ *
      (legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)) =
    legendreCurvatureBeta (γ t) (ν t) θ ^ 2 -
      lengthNonlocalTerm (γ t) (ν t) * legendreCurvatureBeta (γ t) (ν t) θ from fun _ ↦ by ring]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, ← algebraicLength_def, lengthNonlocalTerm_def]
  ring

/-- Along the length-preserving unit-`ℓ` flow, algebraic length is preserved, the area derivative
equals `∫₀^{2π} β² dθ - L² / (2π) ≥ 0`, and algebraic area is nondecreasing on `[0, +∞)`. -/
theorem jx_1 {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) :
    (∀ t ≥ 0, algebraicLength (γ t) (ν t) = algebraicLength γ₀ unitOuterNormal) ∧
    (∀ t ≥ 0, HasDerivWithinAt (fun s ↦ algebraicArea (γ s))
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
        algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi)) (Set.Ici 0) t) ∧
    (∀ t ≥ 0, 0 ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
        algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi)) ∧
    MonotoneOn (fun t ↦ algebraicArea (γ t)) (Set.Ici 0) := by
  have hnonneg : ∀ t ≥ 0,
      0 ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
        algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi) := fun t ht ↦ by
    obtain ⟨hνt, hclosed⟩ := closedCurve_of_length hflow ht
    have hβc : Continuous (legendreCurvatureBeta (γ t) (ν t)) :=
      hνt ▸ hclosed.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
    rw [algebraicLength_def, ← integral_sq_sub_mean_eq hβc]
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  exact ⟨fun _ ht ↦ algebraicLength_eq_of_isLengthPreservingUnitFlow hflow ht,
    fun _ ht ↦ hasDerivWithinAt_algebraicArea_lengthFlow hflow ht,
    hnonneg,
    monotoneOn_Ici_of_hasDerivWithinAt_nonneg
      (fun _ ht ↦ hasDerivWithinAt_algebraicArea_lengthFlow hflow ht) hnonneg⟩

/-! ### 2. Centered support function decay and Proposition `\label{pro3.2}` -/

private lemma centeredSupportFun_add_deriv_deriv {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) (θ : ℝ) :
    centeredSupportFun γ θ + deriv (deriv (centeredSupportFun γ)) θ =
      legendreCurvatureBeta γ unitOuterNormal θ := by
  have hp_cd : ContDiff ℝ ∞ (centeredSupportFun γ) := by
    rw [centeredSupportFun_eq_legendreSupportFun_sub_steinerPoint]
    exact contDiff_legendreSupportFun (hγ.sub_const (steinerPoint γ))
  have hinv := (centeredSupportFun_invariants hγ).1
  have hθ := congrFun hinv θ
  rw [legendreCurvatureBeta_curveOfSupportFun hp_cd θ] at hθ
  exact hθ

private lemma contDiff_centeredSupportFun_of_closed {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    ContDiff ℝ ∞ (centeredSupportFun γ) := by
  rw [centeredSupportFun_eq_legendreSupportFun_sub_steinerPoint]
  exact contDiff_legendreSupportFun (hγ.sub_const (steinerPoint γ))

private lemma periodic_centeredSupportFun_of_closed {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    Function.Periodic (centeredSupportFun γ) (2 * Real.pi) := by
  rw [centeredSupportFun_eq_legendreSupportFun_sub_steinerPoint]
  exact periodic_legendreSupportFun (hγ.sub_const (steinerPoint γ))

private lemma isOrthogonalToLowerHarmonics_centeredSupportFun_sub {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2
      (fun θ ↦ centeredSupportFun γ θ - lengthNonlocalTerm γ unitOuterNormal) := by
  rw [isOrthogonalToLowerHarmonics_two_two_pi_iff]
  have hp_cd := contDiff_centeredSupportFun_of_closed hγ
  have hp_c : Continuous (centeredSupportFun γ) := hp_cd.continuous
  obtain ⟨hcos, hsin⟩ := integral_centeredSupportFun_mul_cos_sin_eq_zero hγ
  have hmean : ∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun γ θ =
      algebraicLength γ unitOuterNormal := by
    rw [centeredSupportFun_eq_legendreSupportFun_sub_steinerPoint,
      ← algebraicLength_eq_integral_supportFun (hγ.sub_const (steinerPoint γ)),
      algebraicLength_sub_const]
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_sub (hp_c.intervalIntegrable _ _) intervalIntegrable_const,
      hmean, intervalIntegral.integral_const, sub_zero, smul_eq_mul, lengthNonlocalTerm_def]
    field_simp [Real.two_pi_pos.ne']; ring
  · have h1 : Continuous fun θ ↦ centeredSupportFun γ θ * Real.cos θ := hp_c.mul Real.continuous_cos
    have h2 : Continuous fun θ ↦ lengthNonlocalTerm γ unitOuterNormal * Real.cos θ :=
      continuous_const.mul Real.continuous_cos
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      hcos, intervalIntegral.integral_const_mul, integral_two_pi_cos_eq_zero, mul_zero, sub_self]
  · have h1 : Continuous fun θ ↦ centeredSupportFun γ θ * Real.sin θ := hp_c.mul Real.continuous_sin
    have h2 : Continuous fun θ ↦ lengthNonlocalTerm γ unitOuterNormal * Real.sin θ :=
      continuous_const.mul Real.continuous_sin
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      hsin, intervalIntegral.integral_const_mul, integral_two_pi_sin_eq_zero, mul_zero, sub_self]

private lemma hasDerivWithinAt_centeredSupportFun_lengthFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ centeredSupportFun (γ s) θ)
      (centeredSupportFun (γ t) θ + deriv (deriv (centeredSupportFun (γ t))) θ -
        lengthNonlocalTerm γ₀ unitOuterNormal)
      (Set.Ici 0) t := by
  have hd_p := eqn2_6 (gaugeFlow_of_length hflow) ht θ
  have hd_sub := (hd_p.sub_const (steinerPoint γ₀ 0 * Real.cos θ)).sub_const
    (steinerPoint γ₀ 1 * Real.sin θ)
  have hcongr : ∀ s ∈ Set.Ici (0 : ℝ),
      centeredSupportFun (γ s) θ =
        legendreSupportFun (γ s) θ - steinerPoint γ₀ 0 * Real.cos θ -
          steinerPoint γ₀ 1 * Real.sin θ := fun s hs ↦ by
    rw [centeredSupportFun_def,
      steinerPoint_eq_initial_of_isNonlocalUnitFlow hflow.isNonlocalUnitFlow hs]
  refine (hd_sub.congr hcongr (hcongr t ht)).congr_deriv ?_
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_length hflow ht
  rw [lengthNonlocalTerm_eq_of_isLengthPreservingUnitFlow hflow ht, hνt,
    centeredSupportFun_add_deriv_deriv hclosed θ]

/-- Exponential `L²` decay of the centered support function toward `L₀ / (2π)` along the
length-preserving unit-`ℓ` flow (`e^{-6t}`). -/
theorem integral_sq_centeredSupportFun_sub_le_exp {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) {t : ℝ} (ht : 0 ≤ t) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (centeredSupportFun (γ t) θ - lengthNonlocalTerm γ₀ unitOuterNormal) ^ 2 ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (centeredSupportFun γ₀ θ - lengthNonlocalTerm γ₀ unitOuterNormal) ^ 2) *
        Real.exp (-6 * t) := by
  let r₀ := lengthNonlocalTerm γ₀ unitOuterNormal
  let h : ℝ → ℝ → ℝ := fun s θ ↦ centeredSupportFun (γ s) θ - r₀
  have hh_smooth : ContDiffOn ℝ ∞ (Function.uncurry h) (Set.Ici 0 ×ˢ Set.univ) := by
    have hp_raw : ContDiffOn ℝ ∞
        (Function.uncurry fun s θ ↦ legendreSupportFun (γ s) θ -
          steinerPoint γ₀ 0 * Real.cos θ - steinerPoint γ₀ 1 * Real.sin θ - r₀)
        (Set.Ici 0 ×ˢ Set.univ) := by
      have hp : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ legendreSupportFun (γ s) θ)
          (Set.Ici 0 ×ˢ Set.univ) := by
        simp only [legendreSupportFun_def]
        exact (isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_length hflow)).1.inner ℝ
          (contDiff_unitOuterNormal.comp_contDiffOn contDiffOn_snd)
      exact ((hp.sub (contDiffOn_const.mul (Real.contDiff_cos.comp_contDiffOn contDiffOn_snd))).sub
        (contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn contDiffOn_snd))).sub
        contDiffOn_const
    refine hp_raw.congr fun x hx ↦ ?_
    change centeredSupportFun (γ x.1) x.2 - r₀ = _
    rw [centeredSupportFun_def,
      steinerPoint_eq_initial_of_isNonlocalUnitFlow hflow.isNonlocalUnitFlow hx.1]
    rfl
  have hh_deriv : ∀ s ≥ 0, ∀ θ : ℝ,
      HasDerivWithinAt (fun τ ↦ h τ θ ^ 2)
        (2 * (h s θ * (deriv (deriv (h s)) θ + h s θ))) (Set.Ici 0) s := fun s hs θ ↦ by
    have hd := (hasDerivWithinAt_centeredSupportFun_lengthFlow hflow hs θ).sub_const r₀
    refine ((hd.pow 2).congr_deriv ?_)
    have hdd : deriv (deriv (h s)) θ = deriv (deriv (centeredSupportFun (γ s))) θ := by
      rw [show deriv (h s) = deriv (centeredSupportFun (γ s)) from
        funext fun _ ↦ deriv_sub_const r₀]
    dsimp only [h]; rw [hdd]; ring
  have hd_int : ∀ s ≥ 0, HasDerivWithinAt
      (fun τ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), h τ θ ^ 2)
      (2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), h s θ ^ 2) -
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (h s) θ ^ 2)
      (Set.Ici 0) s := fun s hs ↦ by
    have hh2_smooth : ContDiffOn ℝ ∞ (Function.uncurry fun τ θ ↦ h τ θ ^ 2)
        (Set.Ici 0 ×ˢ Set.univ) := hh_smooth.pow 2
    have hderiv := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hh2_smooth hh_deriv hs
    obtain ⟨_, hclosed⟩ := closedCurve_of_length hflow hs
    have hhs_cd : ContDiff ℝ ∞ (h s) := (contDiff_centeredSupportFun_of_closed hclosed).sub
      contDiff_const
    have hhs_per : Function.Periodic (h s) (2 * Real.pi) := fun θ ↦ by
      dsimp only [h]; rw [periodic_centeredSupportFun_of_closed hclosed θ]
    obtain ⟨_, hhs'⟩ := contDiff_infty_iff_deriv.mp hhs_cd
    obtain ⟨_, hhs''⟩ := contDiff_infty_iff_deriv.mp hhs'
    have hibp := integral_two_pi_iteratedDeriv_mul_add_eq_zero hhs_cd hhs_per
    have hc1 : Continuous fun θ ↦ h s θ * deriv (deriv (h s)) θ + deriv (h s) θ ^ 2 :=
      (hhs_cd.continuous.mul hhs''.continuous).add (hhs'.continuous.pow 2)
    have hc2 : Continuous fun θ ↦ h s θ ^ 2 - deriv (h s) θ ^ 2 :=
      (hhs_cd.continuous.pow 2).sub (hhs'.continuous.pow 2)
    have hc3 : Continuous fun θ ↦ h s θ ^ 2 := hhs_cd.continuous.pow 2
    have hc4 : Continuous fun θ ↦ deriv (h s) θ ^ 2 := hhs'.continuous.pow 2
    refine hderiv.congr_deriv ?_
    rw [intervalIntegral.integral_const_mul]
    simp_rw [show ∀ θ, h s θ * (deriv (deriv (h s)) θ + h s θ) =
        (h s θ * deriv (deriv (h s)) θ + deriv (h s) θ ^ 2) +
          (h s θ ^ 2 - deriv (h s) θ ^ 2) from fun _ ↦ by ring]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      hibp, zero_add,
      intervalIntegral.integral_sub (hc3.intervalIntegrable _ _) (hc4.intervalIntegrable _ _)]
    ring
  have hle := le_mul_exp_of_hasDerivWithinAt_le (c := 6) hd_int (fun s hs ↦ by
    obtain ⟨hνs, hclosed⟩ := closedCurve_of_length hflow hs
    have hhs_cd : ContDiff ℝ ∞ (h s) := (contDiff_centeredSupportFun_of_closed hclosed).sub
      contDiff_const
    have hhs_per : Function.Periodic (h s) (2 * Real.pi) := fun θ ↦ by
      dsimp only [h]; rw [periodic_centeredSupportFun_of_closed hclosed θ]
    have horth : IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2 (h s) := by
      have h0 := isOrthogonalToLowerHarmonics_centeredSupportFun_sub hclosed
      have hr : lengthNonlocalTerm (γ s) unitOuterNormal = r₀ :=
        hνs ▸ lengthNonlocalTerm_eq_of_isLengthPreservingUnitFlow hflow hs
      simpa only [h, hr] using h0
    have hw := four_mul_integral_sq_le_integral_deriv_sq_two_pi (hhs_cd.of_le (by simp))
      hhs_per horth
    linarith) ht
  simpa only [h, (isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_length hflow)).2.2.2.1] using hle

private lemma nine_mul_integral_sq_le_integral_add_deriv_deriv_sq {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hper : Function.Periodic g (2 * Real.pi))
    (horth : IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2 g) :
    9 * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + deriv (deriv g) θ) ^ 2 := by
  obtain ⟨_, hg'⟩ := contDiff_infty_iff_deriv.mp hg
  obtain ⟨_, hg''⟩ := contDiff_infty_iff_deriv.mp hg'
  have hibp := integral_two_pi_iteratedDeriv_mul_add_eq_zero hg hper
  have hw0 := four_mul_integral_sq_le_integral_deriv_sq_two_pi (hg.of_le (by simp)) hper horth
  have horth' : IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2 (deriv g) := by
    have h1 := horth.iteratedDeriv_of_periodic Real.two_pi_pos hg
      (by simpa only [sub_zero] using hper) 1
    simpa only [iteratedDeriv_one] using h1
  have hw1 := four_mul_integral_sq_le_integral_deriv_sq_two_pi (hg'.of_le (by simp))
    hper.deriv horth'
  have hc1 : Continuous fun θ ↦ g θ ^ 2 + deriv (deriv g) θ ^ 2 - 2 * deriv g θ ^ 2 := by
    have := hg.continuous; have := hg'.continuous; have := hg''.continuous; fun_prop
  have hc2 : Continuous fun θ ↦ 2 * (g θ * deriv (deriv g) θ + deriv g θ ^ 2) := by
    have := hg.continuous; have := hg'.continuous; have := hg''.continuous; fun_prop
  have hc3 : Continuous fun θ ↦ g θ ^ 2 := hg.continuous.pow 2
  have hc4 : Continuous fun θ ↦ deriv (deriv g) θ ^ 2 := hg''.continuous.pow 2
  have hc5 : Continuous fun θ ↦ 2 * deriv g θ ^ 2 := continuous_const.mul (hg'.continuous.pow 2)
  have hc34 : Continuous fun θ ↦ g θ ^ 2 + deriv (deriv g) θ ^ 2 := hc3.add hc4
  have hsq : ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + deriv (deriv g) θ) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv g) θ ^ 2) -
      2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g θ ^ 2 := by
    simp_rw [show ∀ θ, (g θ + deriv (deriv g) θ) ^ 2 =
        (g θ ^ 2 + deriv (deriv g) θ ^ 2 - 2 * deriv g θ ^ 2) +
          2 * (g θ * deriv (deriv g) θ + deriv g θ ^ 2) from fun _ ↦ by ring]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hibp, mul_zero, add_zero,
      intervalIntegral.integral_sub (hc34.intervalIntegrable _ _) (hc5.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc3.intervalIntegrable _ _) (hc4.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  linarith

private lemma iteratedDeriv_deriv_comm (m : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv m (deriv f) = deriv (iteratedDeriv m f) := by
  induction m with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih => rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ]

private lemma iteratedDeriv_centeredSupportFun_sub_add_deriv_deriv {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    iteratedDeriv m (fun u ↦ centeredSupportFun γ u - lengthNonlocalTerm γ unitOuterNormal) θ +
        deriv (deriv (iteratedDeriv m
          (fun u ↦ centeredSupportFun γ u - lengthNonlocalTerm γ unitOuterNormal))) θ =
      iteratedDeriv m (legendreCurvatureBeta γ unitOuterNormal) θ := by
  let h := fun u ↦ centeredSupportFun γ u - lengthNonlocalTerm γ unitOuterNormal
  have hh_cd : ContDiff ℝ ∞ h := (contDiff_centeredSupportFun_of_closed hγ).sub contDiff_const
  have hh_ode : (fun u ↦ h u + deriv (deriv h) u) =
      fun u ↦ legendreCurvatureBeta γ unitOuterNormal u - lengthNonlocalTerm γ unitOuterNormal := by
    funext u
    have hdd : deriv (deriv h) u = deriv (deriv (centeredSupportFun γ)) u := by
      rw [show deriv h = deriv (centeredSupportFun γ) from funext fun _ ↦ deriv_sub_const _]
    dsimp only [h]
    rw [hdd, ← centeredSupportFun_add_deriv_deriv hγ u]; ring
  have hadd : iteratedDeriv m (fun u ↦ h u + deriv (deriv h) u) θ =
      iteratedDeriv m h θ + deriv (deriv (iteratedDeriv m h)) θ := by
    have h1 := iteratedDeriv_add (n := m) (hh_cd.contDiffAt.of_le (by simp))
      ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hh_cd).2).2.contDiffAt.of_le
        (by simp)) (x := θ)
    change iteratedDeriv m (h + deriv (deriv h)) θ = _
    rw [h1, iteratedDeriv_deriv_comm m (deriv h), iteratedDeriv_deriv_comm m h]
  have hsub : iteratedDeriv m (fun u ↦ legendreCurvatureBeta γ unitOuterNormal u -
        lengthNonlocalTerm γ unitOuterNormal) θ =
      iteratedDeriv m (legendreCurvatureBeta γ unitOuterNormal) θ := by
    cases m with
    | zero => omega
    | succ n =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      exact congrFun (congrArg (iteratedDeriv n) (funext fun _ ↦ deriv_sub_const _)) θ
  rw [← hadd, hh_ode, hsub]

private lemma integral_sq_iteratedDeriv_centeredSupportFun_sub_le_exp {γ₀ : ℝ → ℝ²}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv m (fun u ↦ centeredSupportFun (γ t) u -
          lengthNonlocalTerm γ₀ unitOuterNormal) θ ^ 2 ≤
      ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv m (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2) / 9) *
        Real.exp (-6 * t) := by
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_length hflow ht
  have hr : lengthNonlocalTerm (γ t) unitOuterNormal = lengthNonlocalTerm γ₀ unitOuterNormal :=
    hνt ▸ lengthNonlocalTerm_eq_of_isLengthPreservingUnitFlow hflow ht
  let h := fun u ↦ centeredSupportFun (γ t) u - lengthNonlocalTerm (γ t) unitOuterNormal
  have hh_cd : ContDiff ℝ ∞ h := (contDiff_centeredSupportFun_of_closed hclosed).sub contDiff_const
  have hh_per : Function.Periodic h (2 * Real.pi) := fun θ ↦ by
    dsimp only [h]; rw [periodic_centeredSupportFun_of_closed hclosed θ]
  have horth_m : IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2 (iteratedDeriv m h) :=
    (isOrthogonalToLowerHarmonics_centeredSupportFun_sub hclosed).iteratedDeriv_of_periodic
      Real.two_pi_pos hh_cd (by simpa only [sub_zero] using hh_per) m
  have h9 := nine_mul_integral_sq_le_integral_add_deriv_deriv_sq
    (contDiff_iteratedDeriv hh_cd m) (hh_per.iteratedDeriv m) horth_m
  have hrew : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (iteratedDeriv m h θ + deriv (deriv (iteratedDeriv m h)) θ) ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), iteratedDeriv m (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hνt, iteratedDeriv_centeredSupportFun_sub_add_deriv_deriv hclosed m hm θ]
  have hbeta :=
    integral_sq_iteratedDeriv_legendreCurvatureBeta_le_exp hflow.isNonlocalUnitFlow hm ht
  rw [(isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_length hflow)).2.2.2.1,
    nu_eq_initial_of_isGaugeFixedLegendreFlow (gaugeFlow_of_length hflow) le_rfl] at hbeta
  have h9' : 9 * ∫ θ in (0 : ℝ)..(2 * Real.pi), iteratedDeriv m h θ ^ 2 ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv m (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2) * Real.exp (-6 * t) := by
    linarith
  have hdiv : ∫ θ in (0 : ℝ)..(2 * Real.pi), iteratedDeriv m h θ ^ 2 ≤
      ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv m (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2) / 9) *
        Real.exp (-6 * t) := by
    linarith
  simpa only [h, hr] using hdiv

/-- Smooth `C^∞` convergence of `centeredSupportFun (γ t)` to `L₀ / (2π)` along the
length-preserving unit-`ℓ` flow. -/
theorem tendstoInCInfty_centeredSupportFun_of_isLengthPreservingUnitFlow {γ₀ : ℝ → ℝ²}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) :
    TendstoInCInfty (fun t ↦ centeredSupportFun (γ t))
      (fun _ ↦ lengthNonlocalTerm γ₀ unitOuterNormal) := by
  let r₀ := lengthNonlocalTerm γ₀ unitOuterNormal
  refine tendstoInCInfty_of_norm_iteratedDeriv_le fun k ↦ ?_
  let I₀ := (∫ θ in (0 : ℝ)..(2 * Real.pi),
    iteratedDeriv (k + 1) (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2) / 9
  have hI₀ : 0 ≤ I₀ := div_nonneg
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _) (by norm_num)
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-3 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hB_tend : Tendsto (fun t ↦ Real.sqrt (2 * Real.pi * I₀) * Real.exp (-3 * t))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := Real.sqrt (2 * Real.pi * I₀))).mul hexp_zero
  refine ⟨fun t ↦ Real.sqrt (2 * Real.pi * I₀) * Real.exp (-3 * t), hB_tend, ?_⟩
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht θ
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_length hflow ht
  have hr : lengthNonlocalTerm (γ t) unitOuterNormal = r₀ :=
    hνt ▸ lengthNonlocalTerm_eq_of_isLengthPreservingUnitFlow hflow ht
  let ht_fun := fun u ↦ centeredSupportFun (γ t) u - r₀
  have hcd : ContDiff ℝ ∞ ht_fun := (contDiff_centeredSupportFun_of_closed hclosed).sub
    contDiff_const
  have hper : Function.Periodic ht_fun (2 * Real.pi) := fun u ↦ by
    dsimp only [ht_fun]; rw [periodic_centeredSupportFun_of_closed hclosed u]
  have horth : IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2 ht_fun := by
    simpa only [ht_fun, hr] using isOrthogonalToLowerHarmonics_centeredSupportFun_sub hclosed
  have hdiff_eq : iteratedDeriv k (centeredSupportFun (γ t)) θ -
      iteratedDeriv k (fun _ : ℝ ↦ r₀) θ = iteratedDeriv k ht_fun θ :=
    (iteratedDeriv_sub (n := k) (x := θ)
      ((contDiff_centeredSupportFun_of_closed hclosed).contDiffAt.of_le (by simp))
      (contDiff_const (c := r₀)).contDiffAt).symm
  rw [hdiff_eq, Real.norm_eq_abs]
  have hsob := abs_le_sqrt_two_pi_mul_integral_deriv_sq
    ((contDiff_iteratedDeriv hcd k).of_le (by simp)) (hper.iteratedDeriv k)
    ((horth.iteratedDeriv_of_periodic Real.two_pi_pos hcd (by simpa only [sub_zero] using hper)
      k).integral_eq_zero (by decide)) θ
  simp_rw [← iteratedDeriv_succ] at hsob
  have hL2 := integral_sq_iteratedDeriv_centeredSupportFun_sub_le_exp hflow (m := k + 1)
    (by omega) ht
  have hmul : 2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv (k + 1) ht_fun s ^ 2 ≤ (2 * Real.pi * I₀) * Real.exp (-6 * t) :=
    (mul_le_mul_of_nonneg_left hL2 Real.two_pi_pos.le).trans_eq (by ring)
  have hsqrt := (Real.sqrt_le_sqrt hmul).trans_eq
    (Real.sqrt_mul (mul_nonneg Real.two_pi_pos.le hI₀) _)
  rw [show -6 * t = -3 * t + -3 * t by ring, Real.exp_add, ← sq,
    Real.sqrt_sq (Real.exp_pos _).le] at hsqrt
  exact hsob.trans hsqrt

private lemma tendstoInCInfty_smul_frame_zero {f g : ℝ → ℝ → ℝ}
    (hf_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (f t))
    (hg_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (g t))
    (hf : TendstoInCInfty f (fun _ ↦ 0))
    (hg : TendstoInCInfty g (fun _ ↦ 0)) :
    TendstoInCInfty (fun t θ ↦ f t θ • unitOuterNormal θ + g t θ • unitTangent θ) (fun _ ↦ 0) := by
  rw [tendstoInCInfty_iff_forall_norm_lt]
  intro k
  induction k generalizing f g with
  | zero =>
    intro ε hε
    rw [tendstoInCInfty_iff_forall_norm_lt] at hf hg
    filter_upwards [hf 0 (ε / 2) (half_pos hε), hg 0 (ε / 2) (half_pos hε)] with t hft hgt θ
    simp only [iteratedDeriv_zero, sub_zero, Real.norm_eq_abs] at hft hgt ⊢
    calc ‖f t θ • unitOuterNormal θ + g t θ • unitTangent θ‖
        ≤ ‖f t θ • unitOuterNormal θ‖ + ‖g t θ • unitTangent θ‖ := norm_add_le _ _
      _ = |f t θ| + |g t θ| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            norm_unitOuterNormal, norm_unitTangent, mul_one, mul_one]
      _ < ε := by linarith [hft θ, hgt θ]
  | succ k ih =>
    intro ε hε
    let f₁ : ℝ → ℝ → ℝ := fun t θ ↦ deriv (f t) θ - g t θ
    let g₁ : ℝ → ℝ → ℝ := fun t θ ↦ f t θ + deriv (g t) θ
    have hf₁_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (f₁ t) := by
      filter_upwards [hf_cd, hg_cd] with t hft hgt
      exact (contDiff_infty_iff_deriv.mp hft).2.sub hgt
    have hg₁_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (g₁ t) := by
      filter_upwards [hf_cd, hg_cd] with t hft hgt
      exact hft.add (contDiff_infty_iff_deriv.mp hgt).2
    have hzero_deriv : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 0
    have hf₁ : TendstoInCInfty f₁ (fun _ ↦ 0) := by
      have hd : TendstoInCInfty (fun t ↦ deriv (f t)) (fun _ ↦ 0) := by
        simpa only [hzero_deriv] using hf.deriv
      simpa only [sub_zero] using hd.sub hg (hf_cd.mono fun _ h ↦ (contDiff_infty_iff_deriv.mp h).2)
        contDiff_const hg_cd contDiff_const
    have hg₁ : TendstoInCInfty g₁ (fun _ ↦ 0) := by
      have hd : TendstoInCInfty (fun t ↦ deriv (g t)) (fun _ ↦ 0) := by
        simpa only [hzero_deriv] using hg.deriv
      simpa only [add_zero] using hf.add hd hf_cd contDiff_const
        (hg_cd.mono fun _ h ↦ (contDiff_infty_iff_deriv.mp h).2) contDiff_const
    filter_upwards [hf_cd, hg_cd, ih hf₁_cd hg₁_cd hf₁ hg₁ ε hε] with t hft hgt hstep θ
    have hderiv_eq : deriv (fun u ↦ f t u • unitOuterNormal u + g t u • unitTangent u) =
        fun u ↦ f₁ t u • unitOuterNormal u + g₁ t u • unitTangent u := by
      funext u
      have hdf := ((contDiff_infty_iff_deriv.mp hft).1 u).hasDerivAt
      have hdg := ((contDiff_infty_iff_deriv.mp hgt).1 u).hasDerivAt
      have hd := (hdf.smul (hasDerivAt_unitOuterNormal u)).add
        (hdg.smul (hasDerivAt_unitTangent u))
      change deriv (f t • unitOuterNormal + g t • unitTangent) u = _
      rw [hd.deriv]
      dsimp only [f₁, g₁]
      rw [sub_smul, add_smul, smul_neg]
      abel
    have hconst0 : iteratedDeriv (k + 1) (fun _ : ℝ ↦ (0 : ℝ²)) θ = 0 := by
      rw [iteratedDeriv_succ']; simp [deriv_const']
    have hconst0' : iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ²)) θ = 0 := by
      cases k with
      | zero => simp
      | succ m => rw [iteratedDeriv_succ']; simp [deriv_const']
    rw [iteratedDeriv_succ', hderiv_eq, hconst0, sub_zero]
    have hθ := hstep θ
    rwa [hconst0', sub_zero] at hθ

/-- Along the length-preserving unit-`ℓ` flow, `β` converges in `C^∞` to `L₀ / (2π)`, the Steiner
point is invariant, `centeredSupportFun (γ t)` converges in `C^∞` to `L₀ / (2π)`, and the curve
`γ t` converges in `C^∞` to the circle of radius `L₀ / (2π)` centered at `steinerPoint γ₀`
(degenerating to the point `steinerPoint γ₀` when `L₀ = 0`). -/
theorem pro3_2 {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) :
    TendstoInCInfty (fun t ↦ legendreCurvatureBeta (γ t) (ν t))
      (fun _ ↦ lengthNonlocalTerm γ₀ unitOuterNormal) ∧
    (∀ t ≥ 0, steinerPoint (γ t) = steinerPoint γ₀) ∧
    TendstoInCInfty (fun t ↦ centeredSupportFun (γ t))
      (fun _ ↦ lengthNonlocalTerm γ₀ unitOuterNormal) ∧
    TendstoInCInfty γ
      (fun θ ↦ steinerPoint γ₀ + lengthNonlocalTerm γ₀ unitOuterNormal • unitOuterNormal θ) ∧
    (algebraicLength γ₀ unitOuterNormal = 0 → TendstoInCInfty γ (fun _ ↦ steinerPoint γ₀)) := by
  let r₀ := lengthNonlocalTerm γ₀ unitOuterNormal
  have hbeta : TendstoInCInfty (fun t ↦ legendreCurvatureBeta (γ t) (ν t)) (fun _ ↦ r₀) := by
    refine tendstoInCInfty_legendreCurvatureBeta_of_tendsto_lengthNonlocalTerm
      hflow.isNonlocalUnitFlow ?_
    exact tendsto_const_nhds.congr' (by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      exact (lengthNonlocalTerm_eq_of_isLengthPreservingUnitFlow hflow ht).symm)
  have hst : ∀ t ≥ 0, steinerPoint (γ t) = steinerPoint γ₀ := fun _ ht ↦
    steinerPoint_eq_initial_of_isNonlocalUnitFlow hflow.isNonlocalUnitFlow ht
  have hpbar : TendstoInCInfty (fun t ↦ centeredSupportFun (γ t)) (fun _ ↦ r₀) :=
    tendstoInCInfty_centeredSupportFun_of_isLengthPreservingUnitFlow hflow
  have hgamma : TendstoInCInfty γ (fun θ ↦ steinerPoint γ₀ + r₀ • unitOuterNormal θ) := by
    let f : ℝ → ℝ → ℝ := fun t θ ↦ centeredSupportFun (γ t) θ - r₀
    let g : ℝ → ℝ → ℝ := fun t θ ↦ deriv (centeredSupportFun (γ t)) θ
    have hpbar_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (centeredSupportFun (γ t)) := by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      exact contDiff_centeredSupportFun_of_closed (closedCurve_of_length hflow ht).2
    have hf_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (f t) :=
      hpbar_cd.mono fun _ h ↦ h.sub contDiff_const
    have hg_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (g t) :=
      hpbar_cd.mono fun _ h ↦ (contDiff_infty_iff_deriv.mp h).2
    have hconst_tend : TendstoInCInfty (fun _ _ : ℝ ↦ r₀) (fun _ ↦ r₀) :=
      tendstoInCInfty_iff_forall_norm_lt.mpr fun _ _ hε ↦
        Eventually.of_forall fun _ _ ↦ by simpa using hε
    have hf : TendstoInCInfty f (fun _ ↦ 0) := by
      simpa only [sub_self] using hpbar.sub hconst_tend hpbar_cd contDiff_const
        (Eventually.of_forall fun _ ↦ contDiff_const) contDiff_const
    have hg : TendstoInCInfty g (fun _ ↦ 0) := by
      have h0 : deriv (fun _ : ℝ ↦ r₀) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ r₀
      simpa only [h0] using hpbar.deriv
    have hdiff := tendstoInCInfty_smul_frame_zero hf_cd hg_cd hf hg
    let γInf : ℝ → ℝ² := fun θ ↦ steinerPoint γ₀ + r₀ • unitOuterNormal θ
    have hsmul_cd : ContDiff ℝ ∞ fun θ ↦ r₀ • unitOuterNormal θ :=
      contDiff_unitOuterNormal.const_smul r₀
    have hγInf_cd : ContDiff ℝ ∞ γInf := contDiff_const.add hsmul_cd
    rw [tendstoInCInfty_iff_forall_norm_lt] at hdiff ⊢
    intro k ε hε
    filter_upwards [Ici_mem_atTop (0 : ℝ), hdiff k ε hε] with t ht hdt θ
    have hclosed := (closedCurve_of_length hflow ht).2
    have hsub_eq : (fun u ↦ γ t u - γInf u) =
        fun u ↦ f t u • unitOuterNormal u + g t u • unitTangent u := by
      funext u
      have hrec := curveOfSupportFun_centeredSupportFun hclosed u
      rw [curveOfSupportFun_def, hst t ht] at hrec
      dsimp only [γInf, f, g]
      rw [sub_smul]
      have h1 : γ t u = steinerPoint γ₀ + (centeredSupportFun (γ t) u • unitOuterNormal u +
          deriv (centeredSupportFun (γ t)) u • unitTangent u) := eq_add_of_sub_eq' hrec.symm
      rw [h1]; abel
    have hiter_sub := iteratedDeriv_sub (n := k) (hclosed.contDiff.contDiffAt.of_le (by simp))
      (hγInf_cd.contDiffAt.of_le (by simp)) (x := θ)
    have hconst0 : iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ²)) θ = 0 := by
      cases k with
      | zero => simp
      | succ m => rw [iteratedDeriv_succ']; simp [deriv_const']
    have hθ := hdt θ
    rw [hconst0, sub_zero] at hθ
    rw [← hiter_sub]
    change ‖iteratedDeriv k (fun u ↦ γ t u - γInf u) θ‖ < ε
    rwa [hsub_eq]
  refine ⟨hbeta, hst, hpbar, hgamma, fun hL0 ↦ ?_⟩
  have hr0 : r₀ = 0 := by dsimp only [r₀]; rw [lengthNonlocalTerm_def, hL0, zero_div]
  simpa only [hr0, zero_smul, add_zero] using hgamma

/-- Along the length-preserving unit-`ℓ` flow, algebraic area converges to `L₀² / (4π)`. -/
theorem tendsto_algebraicArea_of_isLengthPreservingUnitFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) :
    Tendsto (fun t ↦ algebraicArea (γ t)) atTop
      (𝓝 (algebraicLength γ₀ unitOuterNormal ^ 2 / (4 * Real.pi))) := by
  let r₀ := lengthNonlocalTerm γ₀ unitOuterNormal
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-6 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hh0_tend : Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (centeredSupportFun (γ t) θ - r₀) ^ 2) atTop (𝓝 0) := by
    let C₀ := ∫ θ in (0 : ℝ)..(2 * Real.pi), (centeredSupportFun γ₀ θ - r₀) ^ 2
    have hC0 : Tendsto (fun t ↦ C₀ * Real.exp (-6 * t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C₀)).mul hexp
    refine squeeze_zero' ?_ ?_ hC0
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t _
      exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      exact integral_sq_centeredSupportFun_sub_le_exp hflow ht
  have hh1_tend : Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (centeredSupportFun (γ t)) θ ^ 2) atTop (𝓝 0) := by
    let C₁ := (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2) / 9
    have hC1 : Tendsto (fun t ↦ C₁ * Real.exp (-6 * t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C₁)).mul hexp
    refine squeeze_zero' ?_ ?_ hC1
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t _
      exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      have h1 := integral_sq_iteratedDeriv_centeredSupportFun_sub_le_exp hflow (m := 1) le_rfl ht
      simp only [iteratedDeriv_one] at h1
      have hsub : deriv (fun u ↦ centeredSupportFun (γ t) u -
          lengthNonlocalTerm γ₀ unitOuterNormal) = deriv (centeredSupportFun (γ t)) :=
        funext fun _ ↦ deriv_sub_const _
      rw [hsub] at h1
      exact h1
  have htarget : Real.pi * r₀ ^ 2 = algebraicLength γ₀ unitOuterNormal ^ 2 / (4 * Real.pi) := by
    dsimp only [r₀]; rw [lengthNonlocalTerm_def]
    field_simp [Real.pi_pos.ne']; ring
  have hlim : Tendsto (fun t ↦ Real.pi * r₀ ^ 2 + (1 / 2 : ℝ) *
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), (centeredSupportFun (γ t) θ - r₀) ^ 2) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (centeredSupportFun (γ t)) θ ^ 2))
      atTop (𝓝 (Real.pi * r₀ ^ 2)) := by
    simpa only [sub_self, mul_zero, add_zero] using
      (tendsto_const_nhds (x := Real.pi * r₀ ^ 2)).add
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hh0_tend.sub hh1_tend))
  rw [← htarget]
  refine hlim.congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_length hflow ht
  have harea_eq : algebraicArea (γ t) =
      (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (centeredSupportFun (γ t) θ ^ 2 - deriv (centeredSupportFun (γ t)) θ ^ 2) := by
    rw [← (centeredSupportFun_invariants hclosed).2.2,
      algebraicArea_eq_half_integral_sq_sub_deriv_sq
        (isClosedUnitLegendreCurve_curveOfSupportFun (contDiff_centeredSupportFun_of_closed hclosed)
          (periodic_centeredSupportFun_of_closed hclosed)),
      legendreSupportFun_curveOfSupportFun]
  have hp_cd := contDiff_centeredSupportFun_of_closed hclosed
  have hp_c := hp_cd.continuous
  have hp'_c := (contDiff_infty_iff_deriv.mp hp_cd).2.continuous
  have hmean : ∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun (γ t) θ =
      2 * Real.pi * r₀ := by
    rw [centeredSupportFun_eq_legendreSupportFun_sub_steinerPoint,
      ← algebraicLength_eq_integral_supportFun (hclosed.sub_const (steinerPoint (γ t))),
      algebraicLength_sub_const, ← hνt,
      algebraicLength_eq_of_isLengthPreservingUnitFlow hflow ht]
    dsimp only [r₀]; rw [lengthNonlocalTerm_def]
    field_simp [Real.two_pi_pos.ne']
  have hsq_exp : ∫ θ in (0 : ℝ)..(2 * Real.pi), (centeredSupportFun (γ t) θ - r₀) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun (γ t) θ ^ 2) - 2 * Real.pi * r₀ ^ 2 := by
    have h1 : Continuous fun θ ↦ centeredSupportFun (γ t) θ ^ 2 -
        2 * centeredSupportFun (γ t) θ * r₀ := by fun_prop
    have h2 : Continuous fun θ ↦ centeredSupportFun (γ t) θ ^ 2 := hp_c.pow 2
    have h3 : Continuous fun θ ↦ 2 * centeredSupportFun (γ t) θ * r₀ := by fun_prop
    simp_rw [sub_sq]
    rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (h2.intervalIntegrable _ _) (h3.intervalIntegrable _ _),
      show (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * centeredSupportFun (γ t) θ * r₀) =
          (2 * r₀) * ∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun (γ t) θ by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      hmean, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hp2 : Continuous fun θ ↦ centeredSupportFun (γ t) θ ^ 2 := hp_c.pow 2
  have hp'2 : Continuous fun θ ↦ deriv (centeredSupportFun (γ t)) θ ^ 2 := hp'_c.pow 2
  rw [harea_eq, intervalIntegral.integral_sub (hp2.intervalIntegrable _ _)
    (hp'2.intervalIntegrable _ _), hsq_exp]
  ring

/-- Along the length-preserving unit-`ℓ` flow, `∫₀^{2π} β(θ, t)² dθ → L₀² / (2π)`. -/
theorem tendsto_integral_sq_beta_of_isLengthPreservingUnitFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) :
    Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) atTop
      (𝓝 (algebraicLength γ₀ unitOuterNormal ^ 2 / (2 * Real.pi))) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-6 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  let C := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (legendreCurvatureBeta (γ 0) (ν 0) θ - lengthNonlocalTerm (γ 0) (ν 0)) ^ 2
  have hC : Tendsto (fun t ↦ C * Real.exp (-6 * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp
  have hE_tend : Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hC
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t _
      exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      exact lem2_4_L2 hflow.isNonlocalUnitFlow ht
  have hsum : Tendsto (fun t ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)) ^ 2) +
        algebraicLength γ₀ unitOuterNormal ^ 2 / (2 * Real.pi))
      atTop (𝓝 (algebraicLength γ₀ unitOuterNormal ^ 2 / (2 * Real.pi))) := by
    simpa only [zero_add] using hE_tend.add
      (tendsto_const_nhds (x := algebraicLength γ₀ unitOuterNormal ^ 2 / (2 * Real.pi)))
  refine hsum.congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_length hflow ht
  have hβc : Continuous (legendreCurvatureBeta (γ t) (ν t)) :=
    hνt ▸ hclosed.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
  have hEq := integral_sq_sub_mean_eq hβc
  rw [← algebraicLength_def, ← lengthNonlocalTerm_def] at hEq
  rw [hEq, algebraicLength_eq_of_isLengthPreservingUnitFlow hflow ht]; ring

/-- Along the length-preserving unit-`ℓ` flow, `∫₀^{2π} (β_θ(θ, t))² dθ → 0`. -/
theorem tendsto_integral_sq_deriv_beta_of_isLengthPreservingUnitFlow {γ₀ : ℝ → ℝ²}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) :
    Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2)
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-6 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  let C := ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ 0) (ν 0)) θ ^ 2
  have hC : Tendsto (fun t ↦ C * Real.exp (-6 * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp
  refine squeeze_zero' ?_ ?_ hC
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t _
    exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    simpa only [C, iteratedDeriv_one] using
      integral_sq_iteratedDeriv_legendreCurvatureBeta_le_exp
        hflow.isNonlocalUnitFlow (i := 1) le_rfl ht

/-! ### 3. Lemma `\label{lem3.3}` and Proposition `\label{jh2-s2}` -/

/-- Along the length-preserving unit-`ℓ` flow, `β^{(i)}` (`i ≥ 1`) decays exponentially in `L²`
(`e^{-6t}`) and uniformly in `L^∞` (`e^{-3t}`). -/
theorem lem3_3 {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) {i : ℕ} (hi : 1 ≤ i) :
    (∀ t ≥ 0, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv i (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2) * Real.exp (-6 * t)) ∧
    ∃ C ≥ 0, ∀ t ≥ 0, ∀ θ : ℝ,
      |iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t)) θ| ≤ C * Real.exp (-3 * t) := by
  have hγ0 := (isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_length hflow)).2.2.2.1
  have hν0 := nu_eq_initial_of_isGaugeFixedLegendreFlow (gaugeFlow_of_length hflow) le_rfl
  refine ⟨fun t ht ↦ ?_,
    Real.sqrt (2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv (i + 1) (legendreCurvatureBeta (γ 0) (ν 0)) s ^ 2),
    Real.sqrt_nonneg _,
    fun t ht θ ↦ abs_iteratedDeriv_legendreCurvatureBeta_le_exp hflow.isNonlocalUnitFlow hi ht θ⟩
  have hL2 := integral_sq_iteratedDeriv_legendreCurvatureBeta_le_exp hflow.isNonlocalUnitFlow hi ht
  rwa [hγ0, hν0] at hL2

/-- Along the length-preserving unit-`ℓ` flow, the `[0, +∞)` within/right time derivative
`derivWithin (fun s ↦ γ s θ) (Set.Ici 0) t` decays exponentially (`e^{-3t}`), the curve
converges uniformly at rate `(Λ / 3) e^{-3t}` to the circle of radius `L₀ / (2π)` centered at
`steinerPoint γ₀`, and convergence holds in `C^∞`. -/
theorem jh2_s2 {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) :
    (∃ Λ ≥ 0,
      (∀ t ≥ 0, ∀ θ : ℝ, ‖derivWithin (fun s ↦ γ s θ) (Set.Ici 0) t‖ ≤ Λ * Real.exp (-3 * t)) ∧
      (∀ t ≥ 0, ∀ θ : ℝ,
        ‖γ t θ - (steinerPoint γ₀ + lengthNonlocalTerm γ₀ unitOuterNormal • unitOuterNormal θ)‖ ≤
          (Λ / 3) * Real.exp (-3 * t))) ∧
    TendstoInCInfty γ
      (fun θ ↦ steinerPoint γ₀ + lengthNonlocalTerm γ₀ unitOuterNormal • unitOuterNormal θ) := by
  let C₀ := Real.sqrt (2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi),
    deriv (legendreCurvatureBeta γ₀ unitOuterNormal) s ^ 2)
  let C₁ := Real.sqrt (2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi),
    iteratedDeriv 2 (legendreCurvatureBeta (γ 0) (ν 0)) s ^ 2)
  let Λ := C₀ + C₁
  have hΛ0 : 0 ≤ Λ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let v : ℝ → ℝ → ℝ² := fun t θ ↦
    deriv (legendreCurvatureBeta (γ t) (ν t)) θ • unitTangent θ +
      (legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)) • unitOuterNormal θ
  have hvel : ∀ t ≥ 0, ∀ θ : ℝ, HasDerivWithinAt (fun s ↦ γ s θ) (v t θ) (Set.Ici 0) t :=
    fun t ht θ ↦ by
      have hd :=
        ((isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_length hflow)).2.2.2.2.2.2 t ht θ).1
      obtain ⟨hνt, _⟩ := closedCurve_of_length hflow ht
      refine hd.congr_deriv ?_
      dsimp only [v]
      rw [hνt, legendreCurvatureL_unitOuterNormal, div_one, legendreMovingNormal_unitOuterNormal,
        show deriv (fun u ↦ legendreCurvatureBeta (γ t) unitOuterNormal u -
            lengthNonlocalTerm (γ t) unitOuterNormal) θ =
          deriv (legendreCurvatureBeta (γ t) unitOuterNormal) θ from deriv_sub_const _]
  have hv_norm : ∀ t ≥ 0, ∀ θ : ℝ, ‖v t θ‖ ≤ Λ * Real.exp (-3 * t) := fun t ht θ ↦ by
    have h0 := abs_legendreCurvatureBeta_sub_lengthNonlocalTerm_le_exp hflow.isNonlocalUnitFlow ht θ
    have h1 :=
      abs_iteratedDeriv_legendreCurvatureBeta_le_exp hflow.isNonlocalUnitFlow (i := 1) le_rfl ht θ
    rw [iteratedDeriv_one] at h1
    calc ‖v t θ‖
        ≤ ‖deriv (legendreCurvatureBeta (γ t) (ν t)) θ • unitTangent θ‖ +
            ‖(legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)) •
              unitOuterNormal θ‖ :=
          norm_add_le _ _
      _ = |deriv (legendreCurvatureBeta (γ t) (ν t)) θ| +
            |legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            norm_unitTangent, norm_unitOuterNormal, mul_one, mul_one]
      _ ≤ Λ * Real.exp (-3 * t) := by dsimp only [Λ, C₀, C₁]; linarith
  have hderiv_bound :
      ∀ t ≥ 0, ∀ θ : ℝ, ‖derivWithin (fun s ↦ γ s θ) (Set.Ici 0) t‖ ≤ Λ * Real.exp (-3 * t) :=
    fun t ht θ ↦ by
      rw [(hvel t ht θ).derivWithin (uniqueDiffOn_Ici 0 t ht)]
      exact hv_norm t ht θ
  have hγ_tend := (pro3_2 hflow).2.2.2.1
  let γInf : ℝ → ℝ² := fun θ ↦
    steinerPoint γ₀ + lengthNonlocalTerm γ₀ unitOuterNormal • unitOuterNormal θ
  have hdist_bound : ∀ t ≥ 0, ∀ θ : ℝ, ‖γ t θ - γInf θ‖ ≤ (Λ / 3) * Real.exp (-3 * t) := by
    intro t ht θ
    have hgamma_cd := (isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_length hflow)).1
    have hf_cd := (isGaugeFixedLegendreFlow_iff.mp (gaugeFlow_of_length hflow)).2.2.1
    have hv_cont : ContinuousOn (fun s ↦ v s θ) (Set.Ici 0) := by
      have hf_slice : ContinuousOn (fun s ↦
          legendreCurvatureBeta (γ s) (ν s) θ - lengthNonlocalTerm (γ s) (ν s)) (Set.Ici 0) :=
        (contDiffOn_time_slice_of_contDiffOn_Ici hf_cd θ).continuousOn
      have hdf_slice :
          ContinuousOn (fun s ↦ deriv (legendreCurvatureBeta (γ s) (ν s)) θ) (Set.Ici 0) := by
        have h1 := (contDiffOn_time_slice_of_contDiffOn_Ici
          (contDiffOn_deriv_of_contDiffOn_Ici hf_cd) θ).continuousOn
        refine h1.congr fun s _ ↦ ?_
        exact (deriv_sub_const _).symm
      exact (hdf_slice.smul continuousOn_const).add (hf_slice.smul continuousOn_const)
    have hdiff_T : ∀ T ≥ t, ‖γ t θ - γ T θ‖ ≤ (Λ / 3) * Real.exp (-3 * t) := fun T hT ↦ by
      have hsub : Set.Icc t T ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ ht.trans hs.1
      have hFTC : ∫ s in t..T, v s θ = γ T θ - γ t θ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
          ((contDiffOn_time_slice_of_contDiffOn_Ici hgamma_cd θ).continuousOn.mono hsub)
          (fun s hs ↦ (hvel s (ht.trans hs.1.le) θ).hasDerivAt (Ici_mem_nhds (ht.trans_lt hs.1)))
          ((hv_cont.mono hsub).intervalIntegrable_of_Icc hT)
      have hint_exp : IntervalIntegrable (fun s ↦ Λ * Real.exp (-3 * s)) volume t T :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [norm_sub_rev, ← hFTC]
      calc ‖∫ s in t..T, v s θ‖
          ≤ ∫ s in t..T, Λ * Real.exp (-3 * s) :=
            intervalIntegral.norm_integral_le_of_norm_le hT
              (Eventually.of_forall fun s hs ↦ hv_norm s (ht.trans hs.1.le) θ) hint_exp
        _ = (Λ / 3) * (Real.exp (-3 * t) - Real.exp (-3 * T)) := by
            have hanti : ∀ s, HasDerivAt (fun τ ↦ -(Λ / 3) * Real.exp (-3 * τ))
                (Λ * Real.exp (-3 * s)) s := fun s ↦ by
              have hd := ((Real.hasDerivAt_exp (-3 * s)).comp s
                ((hasDerivAt_id s).const_mul (-3))).const_mul (-(Λ / 3))
              exact hd.congr_deriv (by ring)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s) hint_exp]; ring
        _ ≤ (Λ / 3) * Real.exp (-3 * t) := by
            gcongr; exact sub_le_self _ (Real.exp_pos _).le
    have htend : Tendsto (fun T ↦ ‖γ t θ - γ T θ‖) atTop (𝓝 ‖γ t θ - γInf θ‖) :=
      ((tendsto_const_nhds (x := γ t θ)).sub (hγ_tend.tendsto_at θ)).norm
    exact le_of_tendsto htend (by
      filter_upwards [Ici_mem_atTop t] with T hT; exact hdiff_T T hT)
  exact ⟨⟨Λ, hΛ0, hderiv_bound, hdist_bound⟩, hγ_tend⟩

/-! ### 4. Counterexample: literal unnormalized length model flow fails to preserve length -/

/-- Support function `p₀(θ) = 5 + (1/2) cos(2θ)` for the unnormalized length-flow counterexample. -/
noncomputable def unnormalizedLengthCounterexampleSupportFun (θ : ℝ) : ℝ :=
  5 + (1 / 2) * Real.cos (2 * θ)

theorem unnormalizedLengthCounterexampleSupportFun_def :
    unnormalizedLengthCounterexampleSupportFun = fun θ ↦ 5 + (1 / 2) * Real.cos (2 * θ) := by rfl

@[simp] theorem unnormalizedLengthCounterexampleSupportFun_apply (θ : ℝ) :
    unnormalizedLengthCounterexampleSupportFun θ = 5 + (1 / 2) * Real.cos (2 * θ) := by rfl

/-- Initial closed unit-`ℓ` Legendre curve for the unnormalized length-flow counterexample. -/
noncomputable def unnormalizedLengthCounterexampleCurve : ℝ → ℝ² :=
  curveOfSupportFun unnormalizedLengthCounterexampleSupportFun

theorem unnormalizedLengthCounterexampleCurve_def :
    unnormalizedLengthCounterexampleCurve =
      curveOfSupportFun unnormalizedLengthCounterexampleSupportFun := by rfl

private lemma contDiff_counterexampleSupportFun :
    ContDiff ℝ ∞ unnormalizedLengthCounterexampleSupportFun := by
  rw [unnormalizedLengthCounterexampleSupportFun_def]
  exact contDiff_const.add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

private lemma periodic_counterexampleSupportFun :
    Function.Periodic unnormalizedLengthCounterexampleSupportFun (2 * Real.pi) := fun θ ↦ by
  simp only [unnormalizedLengthCounterexampleSupportFun_apply]
  rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi]

/-- The counterexample initial curve `curveOfSupportFun (5 + (1/2) cos(2θ))` is a closed
unit-`ℓ` Legendre curve. -/
theorem isClosedUnitLegendreCurve_unnormalizedLengthCounterexampleCurve :
    IsClosedUnitLegendreCurve unnormalizedLengthCounterexampleCurve := by
  rw [unnormalizedLengthCounterexampleCurve_def]
  exact isClosedUnitLegendreCurve_curveOfSupportFun contDiff_counterexampleSupportFun
    periodic_counterexampleSupportFun

private lemma legendreCurvatureBeta_counterexample (θ : ℝ) :
    legendreCurvatureBeta unnormalizedLengthCounterexampleCurve unitOuterNormal θ =
      5 - (3 / 2) * Real.cos (2 * θ) := by
  rw [unnormalizedLengthCounterexampleCurve_def,
    legendreCurvatureBeta_curveOfSupportFun contDiff_counterexampleSupportFun θ]
  have hd1 : deriv unnormalizedLengthCounterexampleSupportFun = fun u ↦ -Real.sin (2 * u) := by
    funext u
    rw [unnormalizedLengthCounterexampleSupportFun_def]
    have h := ((((hasDerivAt_id u).const_mul 2).cos.const_mul (1 / 2 : ℝ)).const_add 5)
    exact (h.congr_deriv (by simp only [id_eq]; ring)).deriv
  have hd2 :
      deriv (deriv unnormalizedLengthCounterexampleSupportFun) θ = -2 * Real.cos (2 * θ) := by
    rw [hd1]
    have h := (((hasDerivAt_id θ).const_mul 2).sin.neg)
    exact (h.congr_deriv (by simp only [id_eq]; ring)).deriv
  rw [hd2, unnormalizedLengthCounterexampleSupportFun_apply]; ring

private lemma deriv_legendreCurvatureBeta_counterexample (θ : ℝ) :
    deriv (legendreCurvatureBeta unnormalizedLengthCounterexampleCurve unitOuterNormal) θ =
      3 * Real.sin (2 * θ) := by
  rw [show legendreCurvatureBeta unnormalizedLengthCounterexampleCurve unitOuterNormal =
      fun u ↦ 5 - (3 / 2) * Real.cos (2 * u) from funext legendreCurvatureBeta_counterexample]
  have h := (((hasDerivAt_id θ).const_mul 2).cos.const_mul (3 / 2 : ℝ)).const_sub 5
  exact (h.congr_deriv (by simp only [id_eq]; ring)).deriv

private lemma algebraicLength_counterexample :
    algebraicLength unnormalizedLengthCounterexampleCurve unitOuterNormal = 10 * Real.pi := by
  rw [algebraicLength_def]
  simp_rw [legendreCurvatureBeta_counterexample]
  have hcos2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (3 / 2 : ℝ) * Real.cos (2 * θ) = 0 := by
    refine integral_two_pi_eq_zero_of_hasDerivAt_periodic
      (F := fun θ ↦ (3 / 4 : ℝ) * Real.sin (2 * θ)) (fun θ ↦ ?_) (by fun_prop) (fun θ ↦ by
        dsimp only
        rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_add_two_pi])
    exact (((hasDerivAt_id θ).const_mul 2).sin.const_mul (3 / 4 : ℝ)).congr_deriv
      (by simp only [id_eq]; ring)
  have hcont : Continuous fun θ ↦ (3 / 2 : ℝ) * Real.cos (2 * θ) := by fun_prop
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
    hcos2, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- No solution of the literal unnormalized length model flow (`IsUnnormalizedLengthModelFlow`)
starting from `unnormalizedLengthCounterexampleCurve` can preserve algebraic length on `[0, +∞)`. -/
theorem not_lengthPreserving_unnormalizedLengthModelFlow {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsUnnormalizedLengthModelFlow unnormalizedLengthCounterexampleCurve γ ν) :
    ¬ ∀ t ≥ 0, algebraicLength (γ t) (ν t) =
      algebraicLength unnormalizedLengthCounterexampleCurve unitOuterNormal := by
  intro hL
  obtain ⟨hℓ, hgen⟩ := isUnnormalizedLengthModelFlow_iff.mp hflow
  obtain ⟨hγ, hν, hf, hγ0, hν0, _, _⟩ := isGeneralLegendreFlow_iff.mp hgen
  let γ₀ := unnormalizedLengthCounterexampleCurve
  let β₀ := legendreCurvatureBeta γ₀ unitOuterNormal
  have hL0 : algebraicLength γ₀ unitOuterNormal = 10 * Real.pi := algebraicLength_counterexample
  have hr_eq : ∀ s ≥ 0, lengthNonlocalTerm (γ s) (ν s) = 5 := fun s hs ↦ by
    rw [lengthNonlocalTerm_def, hL s hs, hL0]
    field_simp [Real.pi_pos.ne']; ring
  let g : ℝ → ℝ := fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
    legendreCurvatureL (ν s) θ * (legendreCurvatureBeta (γ s) (ν s) θ - 5)
  have hg_zero : ∀ s ≥ 0, g s = 0 := fun s hs ↦ by
    have hd1 := hgen.hasDerivWithinAt_algebraicLength hℓ hs
    have hd2 : HasDerivWithinAt (fun τ ↦ algebraicLength (γ τ) (ν τ)) 0 (Set.Ici 0) s :=
      (hasDerivWithinAt_const s (Set.Ici 0) (algebraicLength γ₀ unitOuterNormal)).congr
        (fun τ hτ ↦ hL τ hτ) (hL s hs)
    have heq := (hd1.derivWithin (uniqueDiffOn_Ici 0 s hs)).symm.trans
      (hd2.derivWithin (uniqueDiffOn_Ici 0 s hs))
    simpa only [g, hr_eq s hs] using heq
  have hg_deriv0 : HasDerivWithinAt g 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr (fun s hs ↦ hg_zero s hs)
      (hg_zero 0 le_rfl)
  have hH_cd : ContDiffOn ℝ ∞
      (Function.uncurry fun s θ ↦
        legendreCurvatureL (ν s) θ * (legendreCurvatureBeta (γ s) (ν s) θ - 5))
      (Set.Ici 0 ×ˢ Set.univ) :=
    (contDiffOn_legendreCurvatureL_of_contDiffOn_Ici hν).mul
      ((contDiffOn_legendreCurvatureBeta_of_contDiffOn_Ici hγ hν).sub contDiffOn_const)
  have hg_deriv_val := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hH_cd
    (fun s hs θ ↦ (hgen.hasDerivWithinAt_ell hℓ hs θ).mul
      ((hgen.hasDerivWithinAt_beta hℓ hs θ).sub_const 5)) le_rfl
  have hint_eq0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (deriv (fun u ↦ -(legendreCurvatureBeta (γ 0) (ν 0) u *
          deriv (fun w ↦ legendreCurvatureBeta (γ 0) (ν 0) w - lengthNonlocalTerm (γ 0) (ν 0)) u) /
          (legendreCurvatureL (ν 0) u ^ 2 + legendreCurvatureBeta (γ 0) (ν 0) u ^ 2)) θ *
        (legendreCurvatureBeta (γ 0) (ν 0) θ - 5) +
      legendreCurvatureL (ν 0) θ *
        (deriv (fun u ↦ (legendreCurvatureL (ν 0) u *
          deriv (fun w ↦ legendreCurvatureBeta (γ 0) (ν 0) w - lengthNonlocalTerm (γ 0) (ν 0)) u) /
          (legendreCurvatureL (ν 0) u ^ 2 + legendreCurvatureBeta (γ 0) (ν 0) u ^ 2)) θ +
        legendreCurvatureL (ν 0) θ *
          (legendreCurvatureBeta (γ 0) (ν 0) θ - lengthNonlocalTerm (γ 0) (ν 0)))) =
      0 := (hg_deriv_val.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm.trans
        (hg_deriv0.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl))
  have hβ₀_cd : ContDiff ℝ ∞ β₀ :=
    let h₀ := isClosedUnitLegendreCurve_unnormalizedLengthCounterexampleCurve
    h₀.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ
  have hβ₀_per : Function.Periodic β₀ (2 * Real.pi) :=
    periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve
      isClosedUnitLegendreCurve_unnormalizedLengthCounterexampleCurve
  have hden_pos : ∀ u : ℝ, 0 < 1 + β₀ u ^ 2 := fun u ↦ by positivity
  let q₁ : ℝ → ℝ := fun u ↦ -(β₀ u * deriv β₀ u) / (1 + β₀ u ^ 2)
  let q₂ : ℝ → ℝ := fun u ↦ deriv β₀ u / (1 + β₀ u ^ 2)
  have hq₁_cd : ContDiff ℝ ∞ q₁ :=
    (hβ₀_cd.mul (contDiff_infty_iff_deriv.mp hβ₀_cd).2).neg.div
      (contDiff_const.add (hβ₀_cd.pow 2)) (fun u ↦ (hden_pos u).ne')
  have hq₂_cd : ContDiff ℝ ∞ q₂ :=
    (contDiff_infty_iff_deriv.mp hβ₀_cd).2.div
      (contDiff_const.add (hβ₀_cd.pow 2)) (fun u ↦ (hden_pos u).ne')
  have hq₁_per : Function.Periodic q₁ (2 * Real.pi) := fun u ↦ by
    dsimp only [q₁]; rw [hβ₀_per u, hβ₀_per.deriv u]
  have hq₂_per : Function.Periodic q₂ (2 * Real.pi) := fun u ↦ by
    dsimp only [q₂]; rw [hβ₀_per u, hβ₀_per.deriv u]
  have hint_q₂ : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv q₂ θ = 0 :=
    integral_two_pi_eq_zero_of_hasDerivAt_periodic
      (fun θ ↦ ((contDiff_infty_iff_deriv.mp hq₂_cd).1 θ).hasDerivAt)
      (contDiff_infty_iff_deriv.mp hq₂_cd).2.continuous hq₂_per
  have hint_sub : ∫ θ in (0 : ℝ)..(2 * Real.pi), (β₀ θ - 5) = 0 := by
    rw [intervalIntegral.integral_sub (hβ₀_cd.continuous.intervalIntegrable _ _)
      intervalIntegrable_const, ← algebraicLength_def, hL0,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hibp : ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv q₁ θ * (β₀ θ - 5) + q₁ θ * deriv β₀ θ) = 0 := by
    refine integral_two_pi_eq_zero_of_hasDerivAt_periodic
      (F := fun θ ↦ q₁ θ * (β₀ θ - 5)) (fun θ ↦ ?_) ?_
      (fun θ ↦ by dsimp only; rw [hq₁_per θ, hβ₀_per θ])
    · exact (((contDiff_infty_iff_deriv.mp hq₁_cd).1 θ).hasDerivAt.mul
        (((contDiff_infty_iff_deriv.mp hβ₀_cd).1 θ).hasDerivAt.sub_const 5))
    · exact ((contDiff_infty_iff_deriv.mp hq₁_cd).2.continuous.mul
        (hβ₀_cd.continuous.sub continuous_const)).add
        (hq₁_cd.continuous.mul (contDiff_infty_iff_deriv.mp hβ₀_cd).2.continuous)
  have hsimp : ∫ θ in (0 : ℝ)..(2 * Real.pi), (β₀ θ * deriv β₀ θ ^ 2) / (1 + β₀ θ ^ 2) = 0 := by
    have hrew_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (deriv q₁ θ * (β₀ θ - 5) + (deriv q₂ θ + (β₀ θ - 5))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (deriv (fun u ↦ -(legendreCurvatureBeta (γ 0) (ν 0) u *
              deriv (fun w ↦
                legendreCurvatureBeta (γ 0) (ν 0) w - lengthNonlocalTerm (γ 0) (ν 0)) u) /
              (legendreCurvatureL (ν 0) u ^ 2 + legendreCurvatureBeta (γ 0) (ν 0) u ^ 2)) θ *
            (legendreCurvatureBeta (γ 0) (ν 0) θ - 5) +
          legendreCurvatureL (ν 0) θ *
            (deriv (fun u ↦ (legendreCurvatureL (ν 0) u *
              deriv (fun w ↦
                legendreCurvatureBeta (γ 0) (ν 0) w - lengthNonlocalTerm (γ 0) (ν 0)) u) /
              (legendreCurvatureL (ν 0) u ^ 2 + legendreCurvatureBeta (γ 0) (ν 0) u ^ 2)) θ +
            legendreCurvatureL (ν 0) θ *
              (legendreCurvatureBeta (γ 0) (ν 0) θ - lengthNonlocalTerm (γ 0) (ν 0)))) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [hr_eq 0 le_rfl, hγ0, hν0]
      simp only [legendreCurvatureL_unitOuterNormal, one_pow, one_mul, deriv_sub_const]
      rfl
    have hrew : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (deriv q₁ θ * (β₀ θ - 5) + (deriv q₂ θ + (β₀ θ - 5))) = 0 :=
      hrew_eq.trans hint_eq0
    have hc_a : Continuous fun θ ↦ deriv q₁ θ * (β₀ θ - 5) :=
      (contDiff_infty_iff_deriv.mp hq₁_cd).2.continuous.mul (hβ₀_cd.continuous.sub continuous_const)
    have hc_b : Continuous fun θ ↦ deriv q₂ θ := (contDiff_infty_iff_deriv.mp hq₂_cd).2.continuous
    have hc_c : Continuous fun θ ↦ β₀ θ - 5 := hβ₀_cd.continuous.sub continuous_const
    have hc_bc : Continuous fun θ ↦ deriv q₂ θ + (β₀ θ - 5) := hc_b.add hc_c
    have hc_d : Continuous fun θ ↦ q₁ θ * deriv β₀ θ :=
      hq₁_cd.continuous.mul (contDiff_infty_iff_deriv.mp hβ₀_cd).2.continuous
    rw [intervalIntegral.integral_add (hc_a.intervalIntegrable _ _) (hc_bc.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc_b.intervalIntegrable _ _) (hc_c.intervalIntegrable _ _),
      hint_q₂, hint_sub, add_zero, add_zero] at hrew
    rw [intervalIntegral.integral_add (hc_a.intervalIntegrable _ _) (hc_d.intervalIntegrable _ _),
      hrew, zero_add] at hibp
    have hneg : ∫ θ in (0 : ℝ)..(2 * Real.pi), -(q₁ θ * deriv β₀ θ) = 0 := by
      rw [intervalIntegral.integral_neg, hibp, neg_zero]
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), (β₀ θ * deriv β₀ θ ^ 2) / (1 + β₀ θ ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), -(q₁ θ * deriv β₀ θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [q₁]; ring
    exact hcongr.trans hneg
  have hpos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), (β₀ θ * deriv β₀ θ ^ 2) / (1 + β₀ θ ^ 2) := by
    have hcont : Continuous fun θ ↦ (β₀ θ * deriv β₀ θ ^ 2) / (1 + β₀ θ ^ 2) :=
      (hβ₀_cd.continuous.mul ((contDiff_infty_iff_deriv.mp hβ₀_cd).2.continuous.pow 2)).div
        (continuous_const.add (hβ₀_cd.continuous.pow 2)) (fun u ↦ (hden_pos u).ne')
    refine intervalIntegral.integral_pos Real.two_pi_pos hcont.continuousOn (fun θ _ ↦ ?_)
      ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    · have hβ_pos : 0 < β₀ θ := by
        dsimp only [β₀, γ₀]; rw [legendreCurvatureBeta_counterexample]
        linarith [Real.cos_le_one (2 * θ)]
      exact div_nonneg (mul_nonneg hβ_pos.le (sq_nonneg _)) (hden_pos θ).le
    · dsimp only [β₀, γ₀]
      rw [legendreCurvatureBeta_counterexample, deriv_legendreCurvatureBeta_counterexample,
        show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
  linarith

end Papers.arxiv_2404_11872
