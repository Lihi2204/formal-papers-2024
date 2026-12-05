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

public import PaperLib.Geometry.PlanarCurve.LegendreSupport
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2404_11872.Defs

import PaperLib.Analysis.Fourier.HigherWirtinger
import PaperLib.Analysis.Fourier.LowerHarmonics
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2404_11872.Flows
import Papers.arxiv_2404_11872.TangentialFlow
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Section 3: Area-Preserving Inverse Curvature Flow (`arXiv:2404.11872`)

A priori monotonicity, uniform nonlocal bounds, higher-derivative exponential decay, limiting
circle convergence, and exponential curve convergence for the area-preserving unit-`ℓ` flow
(`arXiv:2404.11872`, Section 3), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* Monotonicity and nonlocal bounds:
  `algebraicLength_pos_and_area_const_of_isAreaPreservingUnitFlow`,
  `hasDerivWithinAt_algebraicLength_of_isAreaPreservingUnitFlow`, `jx_2`,
  `two_mul_algebraicArea_le_integral_sq_legendreCurvatureBeta`,
  `hasDerivWithinAt_integral_sq_legendreCurvatureBeta_of_isAreaPreservingUnitFlow`, `pro4_1`.
* Exponential decay and `C^∞` convergence to a circle:
  `lem4_3`, `lem_sdx`, `pro4_2_step1`,
  `hasDerivWithinAt_integral_sq_centeredSupportFun_of_isAreaPreservingUnitFlow`, `pro4_2`,
  `remark_sec3_dLdt_tendsto_zero`, `jh2_sl`.

## Source correspondence (`l-convex-2.tex`)

* Section 3 (`\label{sec4}`, `\eqref{jh2}`):
  - Lemma `\label{jx-2}`: `jx_2`,
    `hasDerivWithinAt_algebraicLength_of_isAreaPreservingUnitFlow`.
  - Proposition `\label{pro4.1}`: `pro4_1`,
    `two_mul_algebraicArea_le_integral_sq_legendreCurvatureBeta`,
    `hasDerivWithinAt_integral_sq_legendreCurvatureBeta_of_isAreaPreservingUnitFlow`.
  - Proposition `\label{pro4.2}`: `pro4_2_step1`, `pro4_2`,
    `hasDerivWithinAt_integral_sq_centeredSupportFun_of_isAreaPreservingUnitFlow`.
  - Section 3 Remark (`dL/dt → 0`): `remark_sec3_dLdt_tendsto_zero`.
  - Lemma `\label{lem4.3}`: `lem4_3`.
  - Lemma `\label{lem-sdx}`: `lem_sdx`.
  - Proposition `\label{jh2-sl}` (`\eqref{qxgj}`): `jh2_sl`.
-/

public section

namespace Papers.arxiv_2404_11872

open Geometry MeasureTheory Set Filter intervalIntegral FourierSeries
open scoped ContDiff InnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Elementary periodic-integral, Sobolev, and `C^∞` helpers -/

private lemma integral_two_pi_deriv_eq_zero' {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g θ = 0 := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ (hd θ).hasDerivAt)
    (hc.intervalIntegrable _ _), show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper 0,
    sub_self]

private lemma integral_two_pi_cos_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ Real.hasDerivAt_sin θ)
    (Real.continuous_cos.intervalIntegrable _ _), Real.sin_two_pi, Real.sin_zero, sub_self]

private lemma integral_two_pi_sin_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦ -Real.cos θ)
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).neg.congr_deriv (by ring))
    (Real.continuous_sin.intervalIntegrable _ _), Real.cos_two_pi, Real.cos_zero, sub_self]

private lemma integral_two_pi_mul_deriv_deriv_eq_neg {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * deriv (deriv g) θ =
      -∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g θ ^ 2 := by
  obtain ⟨_, hg'⟩ := contDiff_infty_iff_deriv.mp hg
  obtain ⟨_, hg''⟩ := contDiff_infty_iff_deriv.mp hg'
  have h1 : Continuous fun θ ↦ g θ * deriv (deriv g) θ := hg.continuous.mul hg''.continuous
  have h2 : Continuous fun θ ↦ deriv g θ ^ 2 := hg'.continuous.pow 2
  have h0 := integral_two_pi_iteratedDeriv_mul_add_eq_zero hg hper
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)] at h0
  linarith

private lemma integral_two_pi_add_deriv_deriv_sq {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ + deriv (deriv g) θ) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2) -
        2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g θ ^ 2) +
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv g) θ ^ 2 := by
  obtain ⟨_, hg''⟩ := contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hg).2
  have h0 : Continuous fun θ ↦ g θ ^ 2 := hg.continuous.pow 2
  have h1 : Continuous fun θ ↦ 2 * (g θ * deriv (deriv g) θ) :=
    continuous_const.mul (hg.continuous.mul hg''.continuous)
  have h01 : Continuous fun θ ↦ g θ ^ 2 + 2 * (g θ * deriv (deriv g) θ) := h0.add h1
  have h2 : Continuous fun θ ↦ deriv (deriv g) θ ^ 2 := hg''.continuous.pow 2
  simp_rw [show ∀ θ, (g θ + deriv (deriv g) θ) ^ 2 =
    (g θ ^ 2 + 2 * (g θ * deriv (deriv g) θ)) + deriv (deriv g) θ ^ 2 from fun _ ↦ by ring]
  rw [intervalIntegral.integral_add (h01.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_add (h0.intervalIntegrable _ _) (h1.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_two_pi_mul_deriv_deriv_eq_neg hg hper]
  ring

private lemma integral_sq_sub_mean {β : ℝ → ℝ} (hβ : Continuous β) :
    let L := ∫ θ in (0 : ℝ)..(2 * Real.pi), β θ
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (β θ - L / (2 * Real.pi)) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ ^ 2) - L ^ 2 / (2 * Real.pi) := by
  intro L
  have h1 : Continuous fun θ ↦ β θ ^ 2 := hβ.pow 2
  have h2 : Continuous fun θ ↦ (2 * (L / (2 * Real.pi))) * β θ := continuous_const.mul hβ
  have h12 : Continuous fun θ ↦ β θ ^ 2 - (2 * (L / (2 * Real.pi))) * β θ := h1.sub h2
  simp_rw [show ∀ θ, (β θ - L / (2 * Real.pi)) ^ 2 =
    (β θ ^ 2 - (2 * (L / (2 * Real.pi))) * β θ) + (L / (2 * Real.pi)) ^ 2 from fun _ ↦ by ring]
  rw [intervalIntegral.integral_add (h12.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ ^ 2) -
      2 * (L / (2 * Real.pi)) * L + 2 * Real.pi * (L / (2 * Real.pi)) ^ 2 = _
  field_simp [Real.two_pi_pos.ne']; ring

private lemma integral_beta_mul_area_speed_zero {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ)
    (hL : algebraicLength γ unitOuterNormal ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ *
      (legendreCurvatureBeta γ unitOuterNormal θ - areaNonlocalTerm γ unitOuterNormal) = 0 := by
  have hβc := hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
  have h1 : Continuous fun θ ↦ legendreCurvatureBeta γ unitOuterNormal θ ^ 2 := hβc.pow 2
  have h2 : Continuous fun θ ↦
      areaNonlocalTerm γ unitOuterNormal * legendreCurvatureBeta γ unitOuterNormal θ :=
    continuous_const.mul hβc
  simp_rw [show ∀ θ, legendreCurvatureBeta γ unitOuterNormal θ *
      (legendreCurvatureBeta γ unitOuterNormal θ - areaNonlocalTerm γ unitOuterNormal) =
    legendreCurvatureBeta γ unitOuterNormal θ ^ 2 -
      areaNonlocalTerm γ unitOuterNormal * legendreCurvatureBeta γ unitOuterNormal θ from
    fun _ ↦ by ring]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, ← algebraicLength_def, areaNonlocalTerm_def]
  field_simp [hL]; ring

private lemma contDiff_iteratedDeriv' {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k g) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ k ih => simpa only [iteratedDeriv_succ] using (contDiff_infty_iff_deriv.mp ih).2

private lemma higher_mode_L2_estimates {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hper : Function.Periodic h (2 * Real.pi))
    (horth : IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2 h) :
    9 * (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ + deriv (deriv h) θ) ^ 2 ∧
    2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv h θ ^ 2) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ + deriv (deriv h) θ) ^ 2 := by
  have hh' : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  have horth' : IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2 (deriv h) := by
    simpa only [iteratedDeriv_one] using
      horth.iteratedDeriv_of_periodic Real.two_pi_pos hh (by simpa using hper) 1
  have hw0 := four_mul_integral_sq_le_integral_deriv_sq_two_pi (hh.of_le (by simp)) hper horth
  have hw1 := four_mul_integral_sq_le_integral_deriv_sq_two_pi (hh'.of_le (by simp))
    hper.deriv horth'
  have hid := integral_two_pi_add_deriv_deriv_sq hh hper
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  constructor <;> linarith

private lemma centeredSupportFun_props {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    ContDiff ℝ ∞ (centeredSupportFun γ) ∧
    Function.Periodic (centeredSupportFun γ) (2 * Real.pi) ∧
    (∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun γ θ = algebraicLength γ unitOuterNormal) ∧
    IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2
      (fun θ ↦ centeredSupportFun γ θ - lengthNonlocalTerm γ unitOuterNormal) ∧
    (∀ θ, centeredSupportFun γ θ + deriv (deriv (centeredSupportFun γ)) θ =
      legendreCurvatureBeta γ unitOuterNormal θ) := by
  have hshift := hγ.sub_const (steinerPoint γ)
  have hct_eq := centeredSupportFun_eq_legendreSupportFun_sub_steinerPoint γ
  have hcd : ContDiff ℝ ∞ (centeredSupportFun γ) := hct_eq ▸ contDiff_legendreSupportFun hshift
  have hper : Function.Periodic (centeredSupportFun γ) (2 * Real.pi) :=
    hct_eq ▸ periodic_legendreSupportFun hshift
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun γ θ =
      algebraicLength γ unitOuterNormal := by
    have h1 := algebraicLength_eq_integral_supportFun hshift
    rw [algebraicLength_sub_const, ← hct_eq] at h1; exact h1.symm
  have horth : IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2
      (fun θ ↦ centeredSupportFun γ θ - lengthNonlocalTerm γ unitOuterNormal) := by
    rw [isOrthogonalToLowerHarmonics_two_two_pi_iff]
    obtain ⟨hc0, hs0⟩ := integral_centeredSupportFun_mul_cos_sin_eq_zero hγ
    refine ⟨?_, ?_, ?_⟩
    · rw [intervalIntegral.integral_sub (hcd.continuous.intervalIntegrable _ _)
        intervalIntegrable_const, hint, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        lengthNonlocalTerm_def]
      field_simp [Real.two_pi_pos.ne']; ring
    · have h1 : Continuous fun θ ↦ centeredSupportFun γ θ * Real.cos θ :=
        hcd.continuous.mul Real.continuous_cos
      have h2 : Continuous fun θ ↦ lengthNonlocalTerm γ unitOuterNormal * Real.cos θ :=
        continuous_const.mul Real.continuous_cos
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
        hc0, intervalIntegral.integral_const_mul, integral_two_pi_cos_zero, mul_zero, sub_self]
    · have h1 : Continuous fun θ ↦ centeredSupportFun γ θ * Real.sin θ :=
        hcd.continuous.mul Real.continuous_sin
      have h2 : Continuous fun θ ↦ lengthNonlocalTerm γ unitOuterNormal * Real.sin θ :=
        continuous_const.mul Real.continuous_sin
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
        hs0, intervalIntegral.integral_const_mul, integral_two_pi_sin_zero, mul_zero, sub_self]
  exact ⟨hcd, hper, hint, horth, fun θ ↦ by
    rw [← (centeredSupportFun_invariants hγ).1, legendreCurvatureBeta_curveOfSupportFun hcd θ]⟩

private lemma abs_le_sqrt_exp_of_L2_le {x I₀ t : ℝ} {g : ℝ → ℝ}
    (hsob : |x| ≤ Real.sqrt (2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi), g s ^ 2))
    (hL2 : ∫ s in (0 : ℝ)..(2 * Real.pi), g s ^ 2 ≤ I₀ * Real.exp (-6 * t)) (hI₀ : 0 ≤ I₀) :
    |x| ≤ Real.sqrt (2 * Real.pi * I₀) * Real.exp (-3 * t) := by
  have hmul : 2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi), g s ^ 2 ≤
      (2 * Real.pi * I₀) * Real.exp (-6 * t) :=
    (mul_le_mul_of_nonneg_left hL2 Real.two_pi_pos.le).trans_eq (by ring)
  have hs := (Real.sqrt_le_sqrt hmul).trans_eq
    (Real.sqrt_mul (mul_nonneg Real.two_pi_pos.le hI₀) _)
  rw [show -6 * t = -3 * t + -3 * t by ring, Real.exp_add, ← sq,
    Real.sqrt_sq (Real.exp_pos _).le] at hs
  exact hsob.trans hs

private lemma two_sqrt_pi_mul_div_two_pi {A : ℝ} (hA : 0 ≤ A) :
    2 * Real.sqrt (Real.pi * A) / (2 * Real.pi) = Real.sqrt (A / Real.pi) := by
  rw [Real.sqrt_div hA Real.pi, Real.sqrt_mul Real.pi_pos.le]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
    (Real.mul_self_sqrt Real.pi_pos.le).symm
  calc 2 * (Real.sqrt Real.pi * Real.sqrt A) / (2 * Real.pi)
      = (Real.sqrt Real.pi * Real.sqrt A) / Real.pi := by field_simp [Real.pi_pos.ne']
    _ = (Real.sqrt Real.pi * Real.sqrt A) / (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
        rw [← hpi]
    _ = Real.sqrt A / Real.sqrt Real.pi := by rw [mul_div_mul_left _ _ hsq]

private lemma tendsto_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))

private lemma tendstoInCInfty_smul_unitOuterNormal_and_tangent
    {g : ℝ → ℝ → ℝ} {gInf : ℝ → ℝ} (hg : TendstoInCInfty g gInf)
    (hs : ∀ᶠ t in atTop, ContDiff ℝ ∞ (g t)) (hsInf : ContDiff ℝ ∞ gInf) :
    TendstoInCInfty (fun t θ ↦ g t θ • unitOuterNormal θ) (fun θ ↦ gInf θ • unitOuterNormal θ) ∧
      TendstoInCInfty (fun t θ ↦ g t θ • unitTangent θ) (fun θ ↦ gInf θ • unitTangent θ) := by
  have hmain : ∀ k : ℕ, ∀ {f : ℝ → ℝ → ℝ} {fInf : ℝ → ℝ},
      TendstoInCInfty f fInf →
      (∀ᶠ t in atTop, ContDiff ℝ ∞ (f t)) → ContDiff ℝ ∞ fInf →
      TendstoUniformly (fun t θ ↦ iteratedDeriv k (fun u ↦ f t u • unitOuterNormal u) θ)
        (iteratedDeriv k (fun u ↦ fInf u • unitOuterNormal u)) atTop ∧
      TendstoUniformly (fun t θ ↦ iteratedDeriv k (fun u ↦ f t u • unitTangent u) θ)
        (iteratedDeriv k (fun u ↦ fInf u • unitTangent u)) atTop := by
    intro k; induction k with
    | zero =>
      intro f fInf hf _ _
      have hu := Metric.tendstoUniformly_iff.mp hf.tendstoUniformly
      refine ⟨Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_,
        Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
      · filter_upwards [hu ε hε] with t ht θ
        simpa only [iteratedDeriv_zero, dist_eq_norm, ← sub_smul, norm_smul, norm_unitOuterNormal,
          mul_one] using ht θ
      · filter_upwards [hu ε hε] with t ht θ
        simpa only [iteratedDeriv_zero, dist_eq_norm, ← sub_smul, norm_smul, norm_unitTangent,
          mul_one] using ht θ
    | succ k ih =>
      intro f fInf hf hfs hfsInf
      have hdn : ∀ {q : ℝ → ℝ}, ContDiff ℝ ∞ q → ∀ u,
          iteratedDeriv (k + 1) (fun w ↦ q w • unitOuterNormal w) u =
            iteratedDeriv k (fun w ↦ deriv q w • unitOuterNormal w) u +
            iteratedDeriv k (fun w ↦ q w • unitTangent w) u := fun {q} hq u ↦ by
        have hd : deriv (fun w ↦ q w • unitOuterNormal w) =
            (fun w ↦ deriv q w • unitOuterNormal w) + (fun w ↦ q w • unitTangent w) :=
          funext fun w ↦ (((contDiff_infty_iff_deriv.mp hq).1 w).hasDerivAt.smul
            (hasDerivAt_unitOuterNormal w)).deriv.trans (add_comm _ _)
        rw [iteratedDeriv_succ', hd]
        exact iteratedDeriv_add
          (((contDiff_infty_iff_deriv.mp hq).2.smul contDiff_unitOuterNormal).contDiffAt.of_le
            (by simp))
          ((hq.smul contDiff_unitTangent).contDiffAt.of_le (by simp))
      have hdt : ∀ {q : ℝ → ℝ}, ContDiff ℝ ∞ q → ∀ u,
          iteratedDeriv (k + 1) (fun w ↦ q w • unitTangent w) u =
            iteratedDeriv k (fun w ↦ deriv q w • unitTangent w) u -
            iteratedDeriv k (fun w ↦ q w • unitOuterNormal w) u := fun {q} hq u ↦ by
        have hd : deriv (fun w ↦ q w • unitTangent w) =
            (fun w ↦ deriv q w • unitTangent w) - (fun w ↦ q w • unitOuterNormal w) :=
          funext fun w ↦ by
            have h1 := (((contDiff_infty_iff_deriv.mp hq).1 w).hasDerivAt.smul
              (hasDerivAt_unitTangent w)).deriv
            change deriv (fun z ↦ q z • unitTangent z) w = _ at h1
            rw [h1, Pi.sub_apply, smul_neg, sub_eq_add_neg, add_comm]
        rw [iteratedDeriv_succ', hd]
        exact iteratedDeriv_sub
          (((contDiff_infty_iff_deriv.mp hq).2.smul contDiff_unitTangent).contDiffAt.of_le
            (by simp))
          ((hq.smul contDiff_unitOuterNormal).contDiffAt.of_le (by simp))
      have ih1 := ih hf.deriv (hfs.mono fun _ h ↦ (contDiff_infty_iff_deriv.mp h).2)
        (contDiff_infty_iff_deriv.mp hfsInf).2
      have ih0 := ih hf hfs hfsInf
      refine ⟨Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_,
        Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_⟩
      · filter_upwards [Metric.tendstoUniformly_iff.mp ih1.1 (ε / 2) (half_pos hε),
          Metric.tendstoUniformly_iff.mp ih0.2 (ε / 2) (half_pos hε), hfs] with t htA htB hft θ
        have h1 := htA θ; have h2 := htB θ; rw [dist_eq_norm] at h1 h2 ⊢
        rw [hdn hft θ, hdn hfsInf θ, add_sub_add_comm]
        exact (norm_add_le _ _).trans_lt (by linarith)
      · filter_upwards [Metric.tendstoUniformly_iff.mp ih1.2 (ε / 2) (half_pos hε),
          Metric.tendstoUniformly_iff.mp ih0.1 (ε / 2) (half_pos hε), hfs] with t htA htB hft θ
        have h1 := htA θ; have h2 := htB θ; rw [dist_eq_norm] at h1 h2 ⊢
        rw [hdt hft θ, hdt hfsInf θ, sub_sub_sub_comm]
        exact (norm_sub_le _ _).trans_lt (by linarith)
  exact ⟨tendstoInCInfty_iff.mpr fun k ↦ (hmain k hg hs hsInf).1,
    tendstoInCInfty_iff.mpr fun k ↦ (hmain k hg hs hsInf).2⟩

/-! ### 2. Positivity of length, area conservation, and Lemma `jx_2` -/

/-- Bootstrap lemma for the area-preserving unit-`ℓ` flow: when `A₀ > 0` and `L₀ ≥ 0`, the
algebraic length stays strictly positive and the algebraic area stays equal to `A₀` for all
`t ≥ 0`. -/
theorem algebraicLength_pos_and_area_const_of_isAreaPreservingUnitFlow {γ₀ : ℝ → ℝ²}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsAreaPreservingUnitFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal) :
    (∀ t ≥ 0, 0 < algebraicLength (γ t) unitOuterNormal) ∧
      (∀ t ≥ 0, algebraicArea (γ t) = algebraicArea γ₀) := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  have hγ0 : γ 0 = γ₀ := (isGaugeFixedLegendreFlow_iff.mp hg).2.2.2.1
  let L : ℝ → ℝ := fun t ↦ algebraicLength (γ t) unitOuterNormal
  let A : ℝ → ℝ := fun t ↦ algebraicArea (γ t)
  have hL_cont : ContinuousOn L (Set.Ici 0) := fun t ht ↦
    ((eqn2_7 hg ht).congr
      (fun s hs ↦ by rw [nu_eq_initial_of_isGaugeFixedLegendreFlow hg hs])
      (by rw [nu_eq_initial_of_isGaugeFixedLegendreFlow hg ht])).continuousWithinAt
  have hA_cont : ContinuousOn A (Set.Ici 0) := fun t ht ↦ (eqn2_8 hg ht).continuousWithinAt
  have hclosed0 : IsClosedUnitLegendreCurve γ₀ :=
    hγ0 ▸ (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg le_rfl).2
  have hL0_pos : 0 < L 0 := by
    have hsq : 0 < L 0 ^ 2 := by
      have hiso := four_pi_mul_algebraicArea_le_sq_algebraicLength_of_unit hclosed0
      rw [show L 0 = algebraicLength γ₀ unitOuterNormal by simp [L, hγ0]]
      linarith [mul_pos (by positivity : 0 < 4 * Real.pi) hA₀]
    rcases lt_or_gt_of_ne (sq_pos_iff.mp hsq) with hlt | hgt
    · exfalso; simp only [L, hγ0] at hlt; linarith
    · exact hgt
  have hLpos : ∀ t ≥ 0, 0 < L t := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := Set.Ici 0 ∩ L ⁻¹' Set.Iic 0
    have hS_ne : S.Nonempty := hnot
    have hS_bdd : BddBelow S := ⟨0, fun _ hq ↦ hq.1⟩
    let t₁ := sInf S
    have ht₁_nonneg : 0 ≤ t₁ := le_csInf hS_ne fun _ hs ↦ hs.1
    have ht₁_mem : t₁ ∈ S :=
      (hL_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).csInf_mem hS_ne hS_bdd
    have ht₁_pos : 0 < t₁ := ht₁_nonneg.lt_of_ne' fun h0 ↦ by
      have hLt₁ : L t₁ ≤ 0 := ht₁_mem.2; rw [h0] at hLt₁; linarith
    have hL_on : ∀ s ∈ Set.Ico 0 t₁, 0 < L s := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact (csInf_le hS_bdd ⟨hs.1, hle⟩).not_gt hs.2
    have hA_deriv_Ioo : ∀ s ∈ interior (Set.Icc 0 t₁), HasDerivAt A 0 s := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hd := eqn2_8 hg hs.1.le
      obtain ⟨hνs, hcloseds⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg hs.1.le
      rw [hνs, integral_beta_mul_area_speed_zero hcloseds (hL_on s ⟨hs.1.le, hs.2⟩).ne'] at hd
      exact hd.hasDerivAt (Ici_mem_nhds hs.1)
    have hA_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁) (hA_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hA_deriv_Ioo s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hA_deriv_Ioo s hs).deriv])
    have hA_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) (hA_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hA_deriv_Ioo s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hA_deriv_Ioo s hs).deriv])
    have hAt₁ : A t₁ = A 0 := le_antisymm
      (hA_anti ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le)
      (hA_mono ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le)
    have hLt₁_nonneg : 0 ≤ L t₁ := by
      have : NeBot (𝓝[Set.Ico 0 t₁] t₁) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₁_pos.ne]
        exact ⟨ht₁_pos.le, le_rfl⟩
      exact ge_of_tendsto
        ((hL_cont t₁ ht₁_nonneg).mono_left (nhdsWithin_mono _ Ico_subset_Ici_self))
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hL_on s hs).le)
    have hiso := four_pi_mul_algebraicArea_le_sq_algebraicLength_of_unit
      (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht₁_nonneg).2
    rw [show algebraicArea (γ t₁) = A t₁ from rfl, hAt₁,
      show A 0 = algebraicArea γ₀ by simp [A, hγ0],
      show algebraicLength (γ t₁) unitOuterNormal = L t₁ from rfl,
      le_antisymm ht₁_mem.2 hLt₁_nonneg] at hiso
    linarith [mul_pos (by positivity : 0 < 4 * Real.pi) hA₀]
  have hA_deriv : ∀ t ≥ 0, HasDerivWithinAt A 0 (Set.Ici 0) t := fun t ht ↦ by
    have hd := eqn2_8 hg ht
    obtain ⟨hνt, hclosedt⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht
    rwa [hνt, integral_beta_mul_area_speed_zero hclosedt (hLpos t ht).ne'] at hd
  exact ⟨hLpos, fun t ht ↦ by
    simpa only [A, hγ0] using eq_on_Ici_of_hasDerivWithinAt_zero hA_deriv ht⟩

/-- Explicit derivative formula for `L(t)` along the area-preserving unit-`ℓ` flow:
`dL/dt = (L² - 2π ∫₀^{2π} β² dθ) / L`. -/
theorem hasDerivWithinAt_algebraicLength_of_isAreaPreservingUnitFlow {γ₀ : ℝ → ℝ²}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsAreaPreservingUnitFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ algebraicLength (γ s) unitOuterNormal)
      ((algebraicLength (γ t) unitOuterNormal ^ 2 -
        2 * Real.pi * ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) /
        algebraicLength (γ t) unitOuterNormal)
      (Set.Ici 0) t := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  have hLpos :=
    (algebraicLength_pos_and_area_const_of_isAreaPreservingUnitFlow hflow hA₀ hL₀).1 t ht
  obtain ⟨hνt, hclosedt⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht
  have hd := (eqn2_7 hg ht).congr
    (fun s hs ↦ by rw [nu_eq_initial_of_isGaugeFixedLegendreFlow hg hs])
    (by rw [hνt])
  refine hd.congr_deriv ?_
  have hβc := hνt ▸ hclosedt.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
  rw [intervalIntegral.integral_sub (hβc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← algebraicLength_def,
    areaNonlocalTerm_def, hνt]
  field_simp [hLpos.ne']

/-- Under the area-preserving unit-`ℓ` flow with `A₀ > 0` and `L₀ ≥ 0`, the algebraic area is fixed
and the algebraic length is nonincreasing, remaining bounded in `[2 √(π A₀), L₀]`. -/
theorem jx_2 {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsAreaPreservingUnitFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal) :
    (∀ t ≥ 0, algebraicArea (γ t) = algebraicArea γ₀) ∧
      AntitoneOn (fun t ↦ algebraicLength (γ t) unitOuterNormal) (Set.Ici 0) ∧
      (∀ t ≥ 0,
        2 * Real.sqrt (Real.pi * algebraicArea γ₀) ≤ algebraicLength (γ t) unitOuterNormal ∧
          algebraicLength (γ t) unitOuterNormal ≤ algebraicLength γ₀ unitOuterNormal) := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  have hγ0 : γ 0 = γ₀ := (isGaugeFixedLegendreFlow_iff.mp hg).2.2.2.1
  obtain ⟨hLpos, hAconst⟩ :=
    algebraicLength_pos_and_area_const_of_isAreaPreservingUnitFlow hflow hA₀ hL₀
  have hanti : AntitoneOn (fun t ↦ algebraicLength (γ t) unitOuterNormal) (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos
      (fun t ht ↦ hasDerivWithinAt_algebraicLength_of_isAreaPreservingUnitFlow hflow hA₀ hL₀ ht)
      fun t ht ↦ by
        obtain ⟨hνt, hclosedt⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht
        have hβc := hclosedt.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
        have hcs := integral_sq_sub_mean (hνt ▸ hβc)
        have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (legendreCurvatureBeta (γ t) (ν t) θ -
              (∫ u in (0 : ℝ)..(2 * Real.pi),
                legendreCurvatureBeta (γ t) (ν t) u) / (2 * Real.pi)) ^ 2 :=
          intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
        rw [hcs, ← algebraicLength_def] at hnn
        have hmul := mul_nonneg Real.two_pi_pos.le hnn
        rw [mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne', hνt] at hmul
        exact div_nonpos_of_nonpos_of_nonneg (by rw [hνt]; linarith) (hLpos t ht).le
  refine ⟨hAconst, hanti, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hiso := four_pi_mul_algebraicArea_le_sq_algebraicLength_of_unit
      (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht).2
    rw [hAconst t ht] at hiso
    have hsq : (2 * Real.sqrt (Real.pi * algebraicArea γ₀)) ^ 2 ≤
        algebraicLength (γ t) unitOuterNormal ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    have hnn : 0 ≤ 2 * Real.sqrt (Real.pi * algebraicArea γ₀) := by positivity
    nlinarith [hLpos t ht]
  · simpa only [hγ0] using hanti (Set.mem_Ici.mpr le_rfl) ht ht

/-! ### 3. Energy monotonicity and uniform nonlocal bounds (`pro4_1`) -/

/-- Lower bound `2 A ≤ ∫₀^{2π} β² dθ` for any closed unit-`ℓ` Legendre curve. -/
theorem two_mul_algebraicArea_le_integral_sq_legendreCurvatureBeta {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    2 * algebraicArea γ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2 := by
  let p := legendreSupportFun γ
  have hp := contDiff_legendreSupportFun hγ
  have hper := periodic_legendreSupportFun hγ
  have hp' := (contDiff_infty_iff_deriv.mp hp).2
  have hw := integral_sq_le_integral_deriv_sq_two_pi (hp'.of_le (by simp)) hper.deriv
    (integral_two_pi_deriv_eq_zero' (hp.of_le (by decide)) hper)
  have hid := integral_two_pi_add_deriv_deriv_sq hp hper
  have hA := algebraicArea_eq_half_integral_sq_sub_deriv_sq hγ
  have hβ : ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (p θ + deriv (deriv p) θ) ^ 2 :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hγ θ]
  have h1 : Continuous fun θ ↦ p θ ^ 2 := hp.continuous.pow 2
  have h2 : Continuous fun θ ↦ deriv p θ ^ 2 := hp'.continuous.pow 2
  change algebraicArea γ = (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (p θ ^ 2 - deriv p θ ^ 2) at hA
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)] at hA
  rw [hβ, hid]; linarith

/-- Time derivative of `F(t) = ∫₀^{2π} β(t, θ)² dθ` along the area-preserving unit-`ℓ` flow:
`dF/dt = -2 ∫₀^{2π} β_θ² dθ`. -/
theorem hasDerivWithinAt_integral_sq_legendreCurvatureBeta_of_isAreaPreservingUnitFlow {γ₀ : ℝ → ℝ²}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsAreaPreservingUnitFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ s) (ν s) θ ^ 2)
      (-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2)
      (Set.Ici 0) t := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  have hg' := isGaugeFixedLegendreFlow_iff.mp hg
  have hnl := hflow.isNonlocalUnitFlow
  have hLpos :=
    (algebraicLength_pos_and_area_const_of_isAreaPreservingUnitFlow hflow hA₀ hL₀).1 t ht
  have hB2 : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ legendreCurvatureBeta (γ s) (ν s) θ ^ 2)
      (Set.Ici 0 ×ˢ Set.univ) :=
    (contDiffOn_legendreCurvatureBeta_of_contDiffOn_Ici hg'.1 hg'.2.1).pow 2
  have hd := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hB2
    (H_t := fun s θ ↦ 2 * legendreCurvatureBeta (γ s) (ν s) θ *
      (iteratedDeriv 2 (legendreCurvatureBeta (γ s) (ν s)) θ +
        legendreCurvatureBeta (γ s) (ν s) θ - areaNonlocalTerm (γ s) (ν s)))
    (fun s hs θ ↦
      ((hasDerivWithinAt_legendreCurvatureBeta_of_isNonlocalUnitFlow hnl hs θ).pow
        2).congr_deriv (by ring)) ht
  obtain ⟨hνt, hclosedt⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht
  have hβ_cd := hνt ▸ hclosedt.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ
  have hβ_per := hνt ▸ periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hclosedt
  obtain ⟨_, hβ''⟩ := contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hβ_cd).2
  refine hd.congr_deriv ?_
  have hc1 : Continuous fun θ ↦ 2 * (legendreCurvatureBeta (γ t) (ν t) θ *
      deriv (deriv (legendreCurvatureBeta (γ t) (ν t))) θ) :=
    continuous_const.mul (hβ_cd.continuous.mul hβ''.continuous)
  have hc2 : Continuous fun θ ↦ 2 * (legendreCurvatureBeta (γ t) (ν t) θ *
      (legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t))) :=
    continuous_const.mul (hβ_cd.continuous.mul (hβ_cd.continuous.sub continuous_const))
  simp_rw [show ∀ θ, 2 * legendreCurvatureBeta (γ t) (ν t) θ *
      (iteratedDeriv 2 (legendreCurvatureBeta (γ t) (ν t)) θ +
        legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t)) =
    2 * (legendreCurvatureBeta (γ t) (ν t) θ *
      deriv (deriv (legendreCurvatureBeta (γ t) (ν t))) θ) +
    2 * (legendreCurvatureBeta (γ t) (ν t) θ *
      (legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t))) from fun θ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]; ring]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_two_pi_mul_deriv_deriv_eq_neg hβ_cd hβ_per,
    hνt, integral_beta_mul_area_speed_zero hclosedt hLpos.ne']
  ring

/-- Uniform bounds on `∫₀^{2π} β² dθ` and on the nonlocal term `areaNonlocalTerm` along the
area-preserving unit-`ℓ` flow. -/
theorem pro4_1 {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsAreaPreservingUnitFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal) :
    AntitoneOn (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2)
        (Set.Ici 0) ∧
      (∀ t ≥ 0,
        2 * algebraicArea γ₀ ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2 ∧
        ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2 ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2) ∧
      (∀ t ≥ 0,
        2 * algebraicArea γ₀ / algebraicLength γ₀ unitOuterNormal ≤ areaNonlocalTerm (γ t) (ν t) ∧
        areaNonlocalTerm (γ t) (ν t) ≤
          (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2) /
            (2 * Real.sqrt (Real.pi * algebraicArea γ₀))) := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  have hγ0 : γ 0 = γ₀ := (isGaugeFixedLegendreFlow_iff.mp hg).2.2.2.1
  obtain ⟨hAconst, _, hLbds⟩ := jx_2 hflow hA₀ hL₀
  have hF_anti : AntitoneOn
      (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2)
      (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos
      (fun t ht ↦
        hasDerivWithinAt_integral_sq_legendreCurvatureBeta_of_isAreaPreservingUnitFlow hflow
          hA₀ hL₀ ht)
      fun t _ ↦ by
        have hnn : 0 ≤
            ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 :=
          intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
        linarith
  have hF_bds : ∀ t ≥ 0,
      2 * algebraicArea γ₀ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2 ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2 ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2 :=
    fun t ht ↦ by
      obtain ⟨hνt, hclosedt⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht
      have hlow := two_mul_algebraicArea_le_integral_sq_legendreCurvatureBeta hclosedt
      rw [hAconst t ht, ← hνt] at hlow
      have hup := hF_anti (Set.mem_Ici.mpr le_rfl) ht ht
      dsimp only at hup
      rw [hγ0, nu_eq_initial_of_isGaugeFixedLegendreFlow hg le_rfl] at hup
      exact ⟨hlow, hup⟩
  refine ⟨hF_anti, hF_bds, fun t ht ↦ ?_⟩
  obtain ⟨hνt, _⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht
  obtain ⟨hLlow, hLup⟩ := hLbds t ht
  obtain ⟨hFlow, hFup⟩ := hF_bds t ht
  have hsqrt_pos : 0 < 2 * Real.sqrt (Real.pi * algebraicArea γ₀) := by positivity
  have hLt_pos : 0 < algebraicLength (γ t) unitOuterNormal := hsqrt_pos.trans_le hLlow
  rw [show areaNonlocalTerm (γ t) (ν t) =
    (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) /
      algebraicLength (γ t) unitOuterNormal by rw [areaNonlocalTerm_def, hνt, div_eq_inv_mul]]
  exact ⟨div_le_div₀ (by linarith) hFlow hLt_pos hLup,
    div_le_div₀ (by linarith) hFup hsqrt_pos hLlow⟩

/-! ### 4. Higher-derivative decay (`lem4_3`) and Cauchy–Schwarz defect (`lem_sdx`) -/

/-- Exponential `L²` and `L^∞` decay of `β^{(i)}` (`i ≥ 1`) along the area-preserving unit-`ℓ`
flow. -/
theorem lem4_3 {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsAreaPreservingUnitFlow γ₀ γ ν) {i : ℕ} (hi : 1 ≤ i) :
    (∀ t ≥ 0, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv i (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2) * Real.exp (-6 * t)) ∧
    ∃ C ≥ 0, ∀ t ≥ 0, ∀ θ : ℝ,
      |iteratedDeriv i (legendreCurvatureBeta (γ t) (ν t)) θ| ≤ C * Real.exp (-3 * t) := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  have hnl := hflow.isNonlocalUnitFlow
  have hγ0 : γ 0 = γ₀ := (isGaugeFixedLegendreFlow_iff.mp hg).2.2.2.1
  have hν0 : ν 0 = unitOuterNormal := nu_eq_initial_of_isGaugeFixedLegendreFlow hg le_rfl
  refine ⟨fun t ht ↦ ?_,
    Real.sqrt (2 * Real.pi * ∫ s in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv (i + 1) (legendreCurvatureBeta γ₀ unitOuterNormal) s ^ 2),
    Real.sqrt_nonneg _, fun t ht θ ↦ ?_⟩
  · simpa only [hγ0, hν0] using integral_sq_iteratedDeriv_legendreCurvatureBeta_le_exp hnl hi ht
  · simpa only [hγ0, hν0] using abs_iteratedDeriv_legendreCurvatureBeta_le_exp hnl hi ht θ

/-- Exponential decay of the Cauchy–Schwarz defect `|L² / (2π) - ∫₀^{2π} β² dθ| ≤ |Q(0)| e^{-6t}`
along the area-preserving unit-`ℓ` flow. -/
theorem lem_sdx {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsAreaPreservingUnitFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal)
    {t : ℝ} (ht : 0 ≤ t) :
    |algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2| ≤
      |algebraicLength γ₀ unitOuterNormal ^ 2 / (2 * Real.pi) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2| *
        Real.exp (-6 * t) := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  have hγ0 : γ 0 = γ₀ := (isGaugeFixedLegendreFlow_iff.mp hg).2.2.2.1
  have hnl := hflow.isNonlocalUnitFlow
  obtain ⟨hLpos, _⟩ :=
    algebraicLength_pos_and_area_const_of_isAreaPreservingUnitFlow hflow hA₀ hL₀
  let Q : ℝ → ℝ := fun s ↦ algebraicLength (γ s) unitOuterNormal ^ 2 / (2 * Real.pi) -
    ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ s) (ν s) θ ^ 2
  have hQ_eq : ∀ s ≥ 0, Q s = -∫ θ in (0 : ℝ)..(2 * Real.pi),
      (legendreCurvatureBeta (γ s) (ν s) θ - lengthNonlocalTerm (γ s) (ν s)) ^ 2 := fun s hs ↦ by
    obtain ⟨hνs, hcloseds⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg hs
    have hβc := hcloseds.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
    have hcs := integral_sq_sub_mean (hνs ▸ hβc)
    rw [lengthNonlocalTerm_def, algebraicLength_def]
    dsimp only [Q]; rw [hcs, ← algebraicLength_def, hνs]; ring
  have hQ_nonpos : ∀ s ≥ 0, Q s ≤ 0 := fun s hs ↦ by
    rw [hQ_eq s hs]
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
  have hQ_deriv : ∀ s ≥ 0, HasDerivWithinAt Q
      (2 * Q s + 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ s) (ν s)) θ ^ 2)
      (Set.Ici 0) s := fun s hs ↦ by
    have hdL := hasDerivWithinAt_algebraicLength_of_isAreaPreservingUnitFlow hflow hA₀ hL₀ hs
    have hdF := hasDerivWithinAt_integral_sq_legendreCurvatureBeta_of_isAreaPreservingUnitFlow hflow
      hA₀ hL₀ hs
    refine (((hdL.pow 2).div_const (2 * Real.pi)).sub hdF).congr_deriv ?_
    have hLne : algebraicLength (γ s) unitOuterNormal ≠ 0 := (hLpos s hs).ne'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    dsimp only [Q]; field_simp [hLne, hpi]; ring
  have hQsq : Q t ^ 2 ≤ Q 0 ^ 2 * Real.exp (-12 * t) := by
    refine le_mul_exp_of_hasDerivWithinAt_le (E := fun s ↦ Q s ^ 2)
      (E' := fun s ↦ 2 * Q s * (2 * Q s +
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ s) (ν s)) θ ^ 2))
      (c := 12)
      (fun s hs ↦ ((hQ_deriv s hs).pow 2).congr_deriv (by ring))
      (fun s hs ↦ by
        have hgj := eqn_gjgc hnl hs; have hQs := hQ_eq s hs; have hQle := hQ_nonpos s hs
        nlinarith) ht
  have hsq : Q t ^ 2 ≤ (|Q 0| * Real.exp (-6 * t)) ^ 2 :=
    hQsq.trans_eq (by rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; ring)
  have habs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)] at habs
  have hνt := nu_eq_initial_of_isGaugeFixedLegendreFlow hg ht
  have hν0 := nu_eq_initial_of_isGaugeFixedLegendreFlow hg le_rfl
  simpa only [Q, hνt, hν0, hγ0] using habs

/-! ### 5. Convergence to a circle (`pro4_2`) and Section 3 remark -/

/-- Step 1 of Proposition `\label{pro4.2}`: exponential decay of `F'(t)`, convergence
`L(t) → 2 √(π A₀)`, and smooth `C^∞` convergence `β(t, ·) → √(A₀ / π)`. -/
theorem pro4_2_step1 {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsAreaPreservingUnitFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal) :
    (∀ t ≥ 0, HasDerivWithinAt
      (fun s ↦ -2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ s) (ν s)) θ ^ 2)
      (4 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv 2 (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) -
        4 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2))
      (Set.Ici 0) t) ∧
    (∀ t ≥ 0,
      (-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2) *
          Real.exp (-6 * t) ≤
        -2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 ∧
      -2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 ≤ 0) ∧
    Tendsto (fun t ↦ algebraicLength (γ t) unitOuterNormal) atTop
      (𝓝 (2 * Real.sqrt (Real.pi * algebraicArea γ₀))) ∧
    TendstoInCInfty (fun t ↦ legendreCurvatureBeta (γ t) (ν t))
      (fun _ ↦ Real.sqrt (algebraicArea γ₀ / Real.pi)) := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  have hγ0 : γ 0 = γ₀ := (isGaugeFixedLegendreFlow_iff.mp hg).2.2.2.1
  have hnl := hflow.isNonlocalUnitFlow
  obtain ⟨hAconst, _, hLbds⟩ := jx_2 hflow hA₀ hL₀
  have hF'' : ∀ t ≥ 0, HasDerivWithinAt
      (fun s ↦ -2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ s) (ν s)) θ ^ 2)
      (4 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv 2 (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) -
        4 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2))
      (Set.Ici 0) t := fun t ht ↦ by
    have hd := (hasDerivWithinAt_integral_sq_iteratedDeriv_legendreCurvatureBeta hnl (i := 1) le_rfl
      ht).const_mul (-2 : ℝ)
    simp_rw [iteratedDeriv_one] at hd; exact hd.congr_deriv (by ring)
  have hF'_bds : ∀ t ≥ 0,
      (-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2) *
          Real.exp (-6 * t) ≤
        -2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 ∧
      -2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 ≤ 0 := by
    intro t ht
    have hdec := integral_sq_iteratedDeriv_legendreCurvatureBeta_le_exp hnl (i := 1) le_rfl ht
    rw [hγ0, nu_eq_initial_of_isGaugeFixedLegendreFlow hg le_rfl] at hdec
    simp_rw [iteratedDeriv_one] at hdec
    have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hLsq_bound : ∀ t ≥ 0,
      algebraicLength (γ t) unitOuterNormal ^ 2 - 4 * Real.pi * algebraicArea γ₀ ≤
        Real.pi * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (legendreCurvatureBeta γ₀ unitOuterNormal θ -
            lengthNonlocalTerm γ₀ unitOuterNormal) ^ 2) *
          Real.exp (-6 * t) := fun t ht ↦ by
    obtain ⟨hνt, hclosedt⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht
    obtain ⟨hpt_cd, hpt_per, hpt_int, hh_orth, hβp⟩ := centeredSupportFun_props hclosedt
    let pt := centeredSupportFun (γ t)
    let ht_fun : ℝ → ℝ := fun θ ↦ pt θ - lengthNonlocalTerm (γ t) unitOuterNormal
    have hL2 : 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv ht_fun θ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (ht_fun θ + deriv (deriv ht_fun) θ) ^ 2 :=
      (higher_mode_L2_estimates (hpt_cd.sub contDiff_const)
        (fun θ ↦ by simp only [hpt_per θ]) hh_orth).2
    have hdh : deriv ht_fun = deriv pt := funext fun _ ↦ deriv_sub_const _
    have hsum : ∀ θ, ht_fun θ + deriv (deriv ht_fun) θ =
        legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t) := fun θ ↦ by
      dsimp only [ht_fun]; rw [hdh, hνt, ← hβp θ]; ring
    simp_rw [hsum] at hL2; rw [hdh] at hL2
    have hA_eq : 2 * algebraicArea γ₀ =
        algebraicLength (γ t) unitOuterNormal ^ 2 / (2 * Real.pi) +
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ht_fun θ ^ 2) -
          ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv pt θ ^ 2 := by
      have hA1 := algebraicArea_eq_half_integral_sq_sub_deriv_sq
        (hclosedt.sub_const (steinerPoint (γ t)))
      rw [algebraicArea_sub_const (hclosedt.contDiff.of_le (by decide)) hclosedt.periodic,
        hAconst t ht, ← centeredSupportFun_eq_legendreSupportFun_sub_steinerPoint (γ t)] at hA1
      have h1 : Continuous fun θ ↦ pt θ ^ 2 := hpt_cd.continuous.pow 2
      have h2 : Continuous fun θ ↦ deriv pt θ ^ 2 :=
        (contDiff_infty_iff_deriv.mp hpt_cd).2.continuous.pow 2
      change algebraicArea γ₀ =
        (1 / 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (pt θ ^ 2 - deriv pt θ ^ 2) at hA1
      rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
        at hA1
      have hsq_pt := integral_sq_sub_mean hpt_cd.continuous
      rw [hpt_int] at hsq_pt
      dsimp only at hsq_pt
      rw [← lengthNonlocalTerm_def] at hsq_pt
      change ∫ θ in (0 : ℝ)..(2 * Real.pi), ht_fun θ ^ 2 = _ at hsq_pt
      linarith
    have hh_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ht_fun θ ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
    have hdec := lem2_4_L2 hnl ht
    rw [hγ0, nu_eq_initial_of_isGaugeFixedLegendreFlow hg le_rfl] at hdec
    have hstep : algebraicLength (γ t) unitOuterNormal ^ 2 / (2 * Real.pi) - 2 * algebraicArea γ₀ ≤
        (1 / 2) * ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          (legendreCurvatureBeta γ₀ unitOuterNormal θ -
            lengthNonlocalTerm γ₀ unitOuterNormal) ^ 2) *
          Real.exp (-6 * t)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep Real.two_pi_pos.le
    rw [mul_sub, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at hmul; linarith
  have hL_tend : Tendsto (fun t ↦ algebraicLength (γ t) unitOuterNormal) atTop
      (𝓝 (2 * Real.sqrt (Real.pi * algebraicArea γ₀))) := by
    let C := Real.pi * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (legendreCurvatureBeta γ₀ unitOuterNormal θ - lengthNonlocalTerm γ₀ unitOuterNormal) ^ 2
    have hLsq_tend : Tendsto (fun t ↦ algebraicLength (γ t) unitOuterNormal ^ 2) atTop
        (𝓝 (4 * Real.pi * algebraicArea γ₀)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero, add_zero] using
          tendsto_const_nhds.add ((tendsto_const_nhds (x := C)).mul
            (tendsto_exp_neg_mul (c := 6) (by norm_num))))
        (by
          filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
          have hiso := four_pi_mul_algebraicArea_le_sq_algebraicLength_of_unit
            (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht).2
          rwa [hAconst t ht] at hiso)
        (by
          filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
          dsimp only [C]; linarith [hLsq_bound t ht])
    have hsqrt_tend := (Real.continuous_sqrt.continuousAt.tendsto).comp hLsq_tend
    rw [show Real.sqrt (4 * Real.pi * algebraicArea γ₀) =
        2 * Real.sqrt (Real.pi * algebraicArea γ₀) by
      rw [show 4 * Real.pi * algebraicArea γ₀ = 2 ^ 2 * (Real.pi * algebraicArea γ₀) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]] at hsqrt_tend
    refine hsqrt_tend.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact Real.sqrt_sq ((show (0 : ℝ) ≤ 2 * Real.sqrt (Real.pi * algebraicArea γ₀) by
      positivity).trans (hLbds t ht).1)
  have hlamL_tend : Tendsto (fun t ↦ lengthNonlocalTerm (γ t) (ν t)) atTop
      (𝓝 (Real.sqrt (algebraicArea γ₀ / Real.pi))) := by
    have h1 := hL_tend.div_const (2 * Real.pi)
    rw [two_sqrt_pi_mul_div_two_pi hA₀.le] at h1
    refine h1.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    rw [lengthNonlocalTerm_def, nu_eq_initial_of_isGaugeFixedLegendreFlow hg ht]
  exact ⟨hF'', hF'_bds, hL_tend, tendstoInCInfty_legendreCurvatureBeta_of_tendsto_lengthNonlocalTerm
    hnl hlamL_tend⟩

/-- Time derivative of `G(t) = ∫₀^{2π} p̃(t, θ)² dθ` for the centered support function `p̃` along
the area-preserving unit-`ℓ` flow: `dG/dt = -2 ∫₀^{2π} p̃_{θθ}² dθ + 2 ∫₀^{2π} p̃_θ² dθ`. -/
theorem hasDerivWithinAt_integral_sq_centeredSupportFun_of_isAreaPreservingUnitFlow {γ₀ : ℝ → ℝ²}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsAreaPreservingUnitFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun (γ s) θ ^ 2)
      (-2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (centeredSupportFun (γ t))) θ ^ 2) +
        2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (centeredSupportFun (γ t)) θ ^ 2))
      (Set.Ici 0) t := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  have hg' := isGaugeFixedLegendreFlow_iff.mp hg
  have hnl := hflow.isNonlocalUnitFlow
  have hLpos :=
    (algebraicLength_pos_and_area_const_of_isAreaPreservingUnitFlow hflow hA₀ hL₀).1 t ht
  let ptilde : ℝ → ℝ → ℝ := fun s θ ↦
    legendreSupportFun (γ s) θ - steinerPoint γ₀ 0 * Real.cos θ - steinerPoint γ₀ 1 * Real.sin θ
  have hpt_eq : ∀ s ≥ 0, ∀ θ, centeredSupportFun (γ s) θ = ptilde s θ := fun s hs θ ↦ by
    rw [centeredSupportFun_def, steinerPoint_eq_initial_of_isNonlocalUnitFlow hnl hs]
  have hp_cd : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ legendreSupportFun (γ s) θ)
      (Set.Ici 0 ×ˢ Set.univ) := by
    simp only [legendreSupportFun_def]
    exact hg'.1.inner ℝ (contDiff_unitOuterNormal.comp_contDiffOn contDiffOn_snd)
  have hpt2_cd : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ ptilde s θ ^ 2)
      (Set.Ici 0 ×ˢ Set.univ) :=
    ((hp_cd.sub (contDiffOn_const.mul (Real.contDiff_cos.comp_contDiffOn contDiffOn_snd))).sub
      (contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn contDiffOn_snd))).pow 2
  have hd_raw := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hpt2_cd
    (H_t := fun s θ ↦
      2 * ptilde s θ * (legendreCurvatureBeta (γ s) (ν s) θ - areaNonlocalTerm (γ s) (ν s)))
    (fun s hs θ ↦ ((((eqn2_6 hg hs θ).sub_const _).sub_const _).pow 2).congr_deriv (by ring)) ht
  have hd_int : HasDerivWithinAt
      (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun (γ s) θ ^ 2)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        2 * ptilde t θ * (legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t)))
      (Set.Ici 0) t :=
    hd_raw.congr
      (fun s hs ↦ intervalIntegral.integral_congr fun θ _ ↦ by rw [hpt_eq s hs θ])
      (intervalIntegral.integral_congr fun θ _ ↦ by rw [hpt_eq t ht θ])
  refine hd_int.congr_deriv ?_
  obtain ⟨hνt, hclosedt⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht
  obtain ⟨hct_cd, hct_per, hct_int, _, hβ_eq⟩ := centeredSupportFun_props hclosedt
  obtain ⟨_, hct''⟩ := contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hct_cd).2
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi),
      2 * ptilde t θ * (legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * centeredSupportFun (γ t) θ ^ 2 +
          2 * (centeredSupportFun (γ t) θ * deriv (deriv (centeredSupportFun (γ t))) θ)) -
          (2 * areaNonlocalTerm (γ t) (ν t)) * centeredSupportFun (γ t) θ) from
    intervalIntegral.integral_congr fun θ _ ↦ by rw [← hpt_eq t ht θ, hνt, ← hβ_eq θ]; ring]
  have hc1 : Continuous fun θ ↦ 2 * centeredSupportFun (γ t) θ ^ 2 :=
    continuous_const.mul (hct_cd.continuous.pow 2)
  have hc2 : Continuous fun θ ↦ 2 * (centeredSupportFun (γ t) θ *
      deriv (deriv (centeredSupportFun (γ t))) θ) :=
    continuous_const.mul (hct_cd.continuous.mul hct''.continuous)
  have hc12 : Continuous fun θ ↦ 2 * centeredSupportFun (γ t) θ ^ 2 +
      2 * (centeredSupportFun (γ t) θ * deriv (deriv (centeredSupportFun (γ t))) θ) := hc1.add hc2
  have hc3 : Continuous fun θ ↦ (2 * areaNonlocalTerm (γ t) (ν t)) * centeredSupportFun (γ t) θ :=
    continuous_const.mul hct_cd.continuous
  rw [intervalIntegral.integral_sub (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_two_pi_mul_deriv_deriv_eq_neg hct_cd hct_per, hct_int]
  have hlamL : areaNonlocalTerm (γ t) (ν t) * algebraicLength (γ t) unitOuterNormal =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (centeredSupportFun (γ t) θ + deriv (deriv (centeredSupportFun (γ t))) θ) ^ 2 := by
    rw [areaNonlocalTerm_def, hνt, mul_comm _ (algebraicLength _ _), ← mul_assoc,
      mul_inv_cancel₀ hLpos.ne', one_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [hβ_eq θ]
  rw [show 2 * areaNonlocalTerm (γ t) (ν t) * algebraicLength (γ t) unitOuterNormal =
      2 * (areaNonlocalTerm (γ t) (ν t) * algebraicLength (γ t) unitOuterNormal) by ring,
    hlamL, integral_two_pi_add_deriv_deriv_sq hct_cd hct_per]
  ring

/-- Proposition `\label{pro4.2}`: along the area-preserving unit-`ℓ` flow with `A₀ > 0` and
`L₀ ≥ 0`, the Steiner point is fixed, `G(t) = ∫₀^{2π} p̃² dθ` is nonincreasing with `G'(t) → 0`,
`p̃(t, ·) → √(A₀ / π)` in `C^∞`, and `γ(t, ·)` converges in `C^∞` to the circle centered at
`steinerPoint γ₀` of radius `√(A₀ / π)`. -/
theorem pro4_2 {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsAreaPreservingUnitFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal) :
    (∀ t ≥ 0, steinerPoint (γ t) = steinerPoint γ₀) ∧
    AntitoneOn (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun (γ t) θ ^ 2)
      (Set.Ici 0) ∧
    Tendsto (fun t ↦
      -2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (centeredSupportFun (γ t))) θ ^ 2) +
        2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (centeredSupportFun (γ t)) θ ^ 2))
      atTop (𝓝 0) ∧
    TendstoInCInfty (fun t ↦ centeredSupportFun (γ t))
      (fun _ ↦ Real.sqrt (algebraicArea γ₀ / Real.pi)) ∧
    TendstoInCInfty γ
      (fun θ ↦ steinerPoint γ₀ + Real.sqrt (algebraicArea γ₀ / Real.pi) • unitOuterNormal θ) := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  have hnl := hflow.isNonlocalUnitFlow
  obtain ⟨_, _, hL_tend, _⟩ := pro4_2_step1 hflow hA₀ hL₀
  have hst : ∀ t ≥ 0, steinerPoint (γ t) = steinerPoint γ₀ :=
    fun t ht ↦ steinerPoint_eq_initial_of_isNonlocalUnitFlow hnl ht
  have hG_anti : AntitoneOn
      (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), centeredSupportFun (γ t) θ ^ 2) (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos
      (fun t ht ↦ hasDerivWithinAt_integral_sq_centeredSupportFun_of_isAreaPreservingUnitFlow
        hflow hA₀ hL₀ ht)
      fun t ht ↦ by
        obtain ⟨hct_cd, hct_per, _, _, _⟩ := centeredSupportFun_props
          (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht).2
        have hw := integral_sq_le_integral_deriv_sq_two_pi
          ((contDiff_infty_iff_deriv.mp hct_cd).2.of_le (by simp)) hct_per.deriv
          (integral_two_pi_deriv_eq_zero' (hct_cd.of_le (by decide)) hct_per)
        linarith
  have hpt_L2_k : ∀ k : ℕ, 1 ≤ k → ∀ t ≥ 0,
      9 * (∫ θ in (0 : ℝ)..(2 * Real.pi), iteratedDeriv k (centeredSupportFun (γ t)) θ ^ 2) ≤
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv k (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2) *
        Real.exp (-6 * t) := by
    intro k hk t ht
    obtain ⟨hνt, hclosedt⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht
    obtain ⟨hct_cd, hct_per, _, horth, hβ_eq⟩ := centeredSupportFun_props hclosedt
    have hsub_iter : iteratedDeriv k
        (fun θ ↦ centeredSupportFun (γ t) θ - lengthNonlocalTerm (γ t) unitOuterNormal) =
        iteratedDeriv k (centeredSupportFun (γ t)) := by
      cases k with
      | zero => omega
      | succ n =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        exact congrArg (iteratedDeriv n) (funext fun _ ↦ deriv_sub_const _)
    have horth_k : IsOrthogonalToLowerHarmonics 0 (2 * Real.pi) 2
        (iteratedDeriv k (centeredSupportFun (γ t))) := by
      have hi := horth.iteratedDeriv_of_periodic Real.two_pi_pos (hct_cd.sub contDiff_const)
        (fun θ ↦ by simp only [sub_zero, hct_per θ]) k
      rwa [hsub_iter] at hi
    have h9 := (higher_mode_L2_estimates (contDiff_iteratedDeriv' hct_cd k)
      (hct_per.iteratedDeriv k) horth_k).1
    have hsum_k : ∀ θ, iteratedDeriv k (centeredSupportFun (γ t)) θ +
        deriv (deriv (iteratedDeriv k (centeredSupportFun (γ t)))) θ =
        iteratedDeriv k (legendreCurvatureBeta (γ t) (ν t)) θ := fun θ ↦ by
      have hfun : legendreCurvatureBeta (γ t) (ν t) =
          centeredSupportFun (γ t) + deriv (deriv (centeredSupportFun (γ t))) :=
        funext fun u ↦ by rw [hνt, ← hβ_eq u]; rfl
      have hdd : ContDiff ℝ ∞ (deriv (deriv (centeredSupportFun (γ t)))) :=
        (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hct_cd).2).2
      rw [hfun, iteratedDeriv_add (hct_cd.contDiffAt.of_le (by simp))
        (hdd.contDiffAt.of_le (by simp))]
      congr 1
      rw [← iteratedDeriv_succ (n := k), ← iteratedDeriv_succ (n := k + 1),
        iteratedDeriv_succ', iteratedDeriv_succ']
    simp_rw [hsum_k] at h9
    exact h9.trans ((lem4_3 hflow hk).1 t ht)
  have hL2_tend_zero : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv k (centeredSupportFun (γ t)) θ ^ 2) atTop (𝓝 0) := by
    intro k hk
    let C := (∫ θ in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv k (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2) / 9
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using
        (tendsto_const_nhds (x := C)).mul (tendsto_exp_neg_mul (c := 6) (by norm_num)))
      (Eventually.of_forall fun t ↦
        intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _) ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    have h9 := hpt_L2_k k hk t ht; dsimp only [C]; linarith
  have hG'_tend : Tendsto (fun t ↦
      -2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (centeredSupportFun (γ t))) θ ^ 2) +
        2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (centeredSupportFun (γ t)) θ ^ 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (centeredSupportFun (γ t)) θ ^ 2) atTop (𝓝 0) := by
      simpa only [iteratedDeriv_one] using hL2_tend_zero 1 le_rfl
    have h2 : Tendsto (fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (deriv (centeredSupportFun (γ t))) θ ^ 2) atTop (𝓝 0) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hL2_tend_zero 2 (by decide)
    simpa only [mul_zero, add_zero] using (h2.const_mul (-2 : ℝ)).add (h1.const_mul (2 : ℝ))
  let r := Real.sqrt (algebraicArea γ₀ / Real.pi)
  have hlamL_tend : Tendsto (fun t ↦ lengthNonlocalTerm (γ t) unitOuterNormal) atTop (𝓝 r) := by
    simpa only [lengthNonlocalTerm_def, two_sqrt_pi_mul_div_two_pi hA₀.le] using
      hL_tend.div_const (2 * Real.pi)
  have hpt_tend : TendstoInCInfty (fun t ↦ centeredSupportFun (γ t)) (fun _ ↦ r) := by
    refine tendstoInCInfty_of_norm_iteratedDeriv_le fun k ↦ ?_
    cases k with
    | zero =>
      let I₁ :=
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2
      let C₀ := Real.sqrt (2 * Real.pi * (I₁ / 9))
      refine ⟨fun t ↦ C₀ * Real.exp (-3 * t) + |lengthNonlocalTerm (γ t) unitOuterNormal - r|,
        ?_, ?_⟩
      · simpa only [mul_zero, sub_self, abs_zero, add_zero] using
          ((tendsto_const_nhds (x := C₀)).mul (tendsto_exp_neg_mul (c := 3) (by norm_num))).add
            (hlamL_tend.sub (tendsto_const_nhds (x := r))).abs
      · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht θ
        obtain ⟨hct_cd, hct_per, _, horth, _⟩ := centeredSupportFun_props
          (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht).2
        have hsob := abs_le_sqrt_two_pi_mul_integral_deriv_sq
          ((hct_cd.sub contDiff_const).of_le (by simp))
          (fun u ↦ by simp only [hct_per u]) (horth.integral_eq_zero (by decide)) θ
        simp_rw [show deriv (fun u ↦ centeredSupportFun (γ t) u -
            lengthNonlocalTerm (γ t) unitOuterNormal) = deriv (centeredSupportFun (γ t)) from
          funext fun _ ↦ deriv_sub_const _] at hsob
        have h9 := hpt_L2_k 1 le_rfl t ht; simp_rw [iteratedDeriv_one] at h9
        have hbound := abs_le_sqrt_exp_of_L2_le hsob (I₀ := I₁ / 9) (t := t)
          (by dsimp only [I₁]; linarith)
          (div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
            (by norm_num))
        simp only [iteratedDeriv_zero, Real.norm_eq_abs]
        exact (abs_sub_le (centeredSupportFun (γ t) θ) (lengthNonlocalTerm (γ t) unitOuterNormal)
          r).trans (add_le_add hbound le_rfl)
    | succ n =>
      let Ik := ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv (n + 2) (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2
      let Ck := Real.sqrt (2 * Real.pi * (Ik / 9))
      refine ⟨fun t ↦ Ck * Real.exp (-3 * t),
        by simpa only [mul_zero] using
          (tendsto_const_nhds (x := Ck)).mul (tendsto_exp_neg_mul (c := 3) (by norm_num)), ?_⟩
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht θ
      obtain ⟨hct_cd, hct_per, _, _, _⟩ := centeredSupportFun_props
        (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht).2
      have hconst : iteratedDeriv (n + 1) (fun _ : ℝ ↦ r) θ = 0 := by
        rw [iteratedDeriv_succ']; simp [deriv_const']
      rw [hconst, sub_zero, Real.norm_eq_abs]
      have hmean : ∫ u in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv (n + 1) (centeredSupportFun (γ t)) u = 0 := by
        rw [show iteratedDeriv (n + 1) (centeredSupportFun (γ t)) =
          deriv (iteratedDeriv n (centeredSupportFun (γ t))) from by rw [iteratedDeriv_succ]]
        exact integral_two_pi_deriv_eq_zero' ((contDiff_iteratedDeriv' hct_cd n).of_le (by decide))
          (hct_per.iteratedDeriv n)
      have hsob := abs_le_sqrt_two_pi_mul_integral_deriv_sq
        ((contDiff_iteratedDeriv' hct_cd (n + 1)).of_le (by simp))
        (hct_per.iteratedDeriv (n + 1)) hmean θ
      simp_rw [← iteratedDeriv_succ] at hsob
      have h9 := hpt_L2_k (n + 2) (by omega) t ht
      exact abs_le_sqrt_exp_of_L2_le hsob (I₀ := Ik / 9) (t := t) (by dsimp only [Ik]; linarith)
        (div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _)
          (by norm_num))
  have hγ_tend : TendstoInCInfty γ (fun θ ↦ steinerPoint γ₀ + r • unitOuterNormal θ) := by
    have hcd_pt : ∀ᶠ t in atTop, ContDiff ℝ ∞ (centeredSupportFun (γ t)) := by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
      exact (centeredSupportFun_props
        (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht).2).1
    have hsm1 := (tendstoInCInfty_smul_unitOuterNormal_and_tangent hpt_tend hcd_pt
      contDiff_const).1
    have hsm2 := (tendstoInCInfty_smul_unitOuterNormal_and_tangent hpt_tend.deriv
      (hcd_pt.mono fun _ h ↦ (contDiff_infty_iff_deriv.mp h).2)
      (by simp only [deriv_const']; exact contDiff_const)).2
    have hcd_r : ContDiff ℝ ∞ (fun θ ↦ r • unitOuterNormal θ) :=
      (contDiff_unitOuterNormal (n := ∞)).const_smul r
    have hcd_z : ContDiff ℝ ∞ (fun θ ↦ deriv (fun _ : ℝ ↦ r) θ • unitTangent θ) := by
      simp only [deriv_const', zero_smul]; exact contDiff_const
    have hsum12 := hsm1.add hsm2
      (hcd_pt.mono fun _ h ↦ h.smul contDiff_unitOuterNormal) hcd_r
      (hcd_pt.mono fun _ h ↦ (contDiff_infty_iff_deriv.mp h).2.smul contDiff_unitTangent) hcd_z
    have hconst_st : TendstoInCInfty (fun _ _ ↦ steinerPoint γ₀) (fun _ ↦ steinerPoint γ₀) :=
      tendstoInCInfty_of_norm_iteratedDeriv_le fun _ ↦
        ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun _ _ ↦ by simp⟩
    have hfull := hconst_st.add hsum12 (Eventually.of_forall fun _ ↦ contDiff_const) contDiff_const
      (hcd_pt.mono fun _ h ↦ (h.smul contDiff_unitOuterNormal).add
        ((contDiff_infty_iff_deriv.mp h).2.smul contDiff_unitTangent)) (hcd_r.add hcd_z)
    have hlim_eq : (fun θ ↦ steinerPoint γ₀ +
        (r • unitOuterNormal θ + deriv (fun _ : ℝ ↦ r) θ • unitTangent θ)) =
        fun θ ↦ steinerPoint γ₀ + r • unitOuterNormal θ := funext fun θ ↦ by simp [deriv_const']
    refine tendstoInCInfty_iff.mpr fun k ↦ Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp (tendstoInCInfty_iff.mp hfull k) ε hε,
      Ici_mem_atTop (0 : ℝ)] with t ht_u ht θ
    have hcurve : γ t = fun u ↦ steinerPoint γ₀ +
        (centeredSupportFun (γ t) u • unitOuterNormal u +
          deriv (centeredSupportFun (γ t)) u • unitTangent u) := funext fun u ↦ by
      have h1 := curveOfSupportFun_centeredSupportFun
        (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hg ht).2 u
      rw [curveOfSupportFun_def, hst t ht] at h1
      exact eq_add_of_sub_eq' h1.symm
    have h := ht_u θ
    rwa [hlim_eq, ← hcurve] at h
  exact ⟨hst, hG_anti, hG'_tend, hpt_tend, hγ_tend⟩

/-- Section 3 Remark (`l-convex-2.tex:768-777`): the derivative `dL/dt` tends to `0` as
`t → +∞` along the area-preserving unit-`ℓ` flow. -/
theorem remark_sec3_dLdt_tendsto_zero {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsAreaPreservingUnitFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal) :
    Tendsto (fun t ↦ deriv (fun s ↦ algebraicLength (γ s) (ν s)) t) atTop (𝓝 0) := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  obtain ⟨_, _, hLbds⟩ := jx_2 hflow hA₀ hL₀
  let Q₀ := |algebraicLength γ₀ unitOuterNormal ^ 2 / (2 * Real.pi) -
    ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2|
  let M := (2 * Real.pi / (2 * Real.sqrt (Real.pi * algebraicArea γ₀))) * Q₀
  refine squeeze_zero_norm' ?_ (by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := M)).mul (tendsto_exp_neg_mul (c := 6) (by norm_num)))
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  have hd_ν : HasDerivWithinAt (fun s ↦ algebraicLength (γ s) (ν s))
      ((algebraicLength (γ t) unitOuterNormal ^ 2 -
        2 * Real.pi * ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) /
        algebraicLength (γ t) unitOuterNormal) (Set.Ici 0) t :=
    (hasDerivWithinAt_algebraicLength_of_isAreaPreservingUnitFlow hflow hA₀ hL₀ ht.le).congr
      (fun s hs ↦ by rw [nu_eq_initial_of_isGaugeFixedLegendreFlow hg hs])
      (by rw [nu_eq_initial_of_isGaugeFixedLegendreFlow hg ht.le])
  rw [Real.norm_eq_abs, (hd_ν.hasDerivAt (Ici_mem_nhds ht)).deriv]
  have hνt := nu_eq_initial_of_isGaugeFixedLegendreFlow hg ht.le
  have hLlow := (hLbds t ht.le).1
  have hsqrt_pos : 0 < 2 * Real.sqrt (Real.pi * algebraicArea γ₀) := by positivity
  have hLt_pos : 0 < algebraicLength (γ t) unitOuterNormal := hsqrt_pos.trans_le hLlow
  rw [show (algebraicLength (γ t) unitOuterNormal ^ 2 -
      2 * Real.pi * ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) /
      algebraicLength (γ t) unitOuterNormal =
      (2 * Real.pi / algebraicLength (γ t) unitOuterNormal) *
        (algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi) -
          ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) by
    rw [hνt]; field_simp [hLt_pos.ne', Real.two_pi_pos.ne'],
    abs_mul, abs_of_pos (div_pos Real.two_pi_pos hLt_pos)]
  calc (2 * Real.pi / algebraicLength (γ t) unitOuterNormal) *
        |algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi) -
          ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2|
      ≤ (2 * Real.pi / (2 * Real.sqrt (Real.pi * algebraicArea γ₀))) *
          (Q₀ * Real.exp (-6 * t)) :=
        mul_le_mul (div_le_div_of_nonneg_left Real.two_pi_pos.le hsqrt_pos hLlow)
          (lem_sdx hflow hA₀ hL₀ ht.le) (abs_nonneg _) (by positivity)
    _ = M * Real.exp (-6 * t) := by dsimp only [M]; ring

/-! ### 6. Exponential curve convergence (`jh2_sl`) -/

/-- Proposition `\label{jh2-sl}`: along the area-preserving unit-`ℓ` flow with `A₀ > 0` and
`L₀ ≥ 0`, the `[0, +∞)` within/right time derivative (`derivWithin ... (Set.Ici 0) t`) satisfies
the exponential bound `\eqref{qxgj}`, the curve converges uniformly at rate `e^{-3t}` to the
limiting circle centered at `steinerPoint γ₀` of radius `√(A₀ / π)`, and convergence holds in
`C^∞`. -/
theorem jh2_sl {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsAreaPreservingUnitFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal) :
    ∃ Λ ≥ 0,
      (∀ t ≥ 0, ∀ θ : ℝ, ‖derivWithin (fun s ↦ γ s θ) (Set.Ici 0) t‖ ≤ Λ * Real.exp (-3 * t)) ∧
      (∀ t ≥ 0, ∀ θ : ℝ,
        ‖γ t θ - (steinerPoint γ₀ + Real.sqrt (algebraicArea γ₀ / Real.pi) • unitOuterNormal θ)‖ ≤
          (Λ / 3) * Real.exp (-3 * t)) ∧
      TendstoInCInfty γ
        (fun θ ↦ steinerPoint γ₀ + Real.sqrt (algebraicArea γ₀ / Real.pi) • unitOuterNormal θ) := by
  have hg := isAreaPreservingUnitFlow_iff.mp hflow
  have hg' := isGaugeFixedLegendreFlow_iff.mp hg
  have hnl := hflow.isNonlocalUnitFlow
  obtain ⟨_, _, hLbds⟩ := jx_2 hflow hA₀ hL₀
  obtain ⟨_, _, _, _, hγ_tend⟩ := pro4_2 hflow hA₀ hL₀
  obtain ⟨Λ₁, hΛ₁_nn, hβ_dec⟩ := lem2_4 γ₀
  obtain ⟨_, C₁, hC₁_nn, hβ'_dec⟩ := lem4_3 hflow (i := 1) le_rfl
  let Q₀ := |algebraicLength γ₀ unitOuterNormal ^ 2 / (2 * Real.pi) -
    ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2|
  let Λ : ℝ := C₁ + Λ₁ + Q₀ / (2 * Real.sqrt (Real.pi * algebraicArea γ₀))
  have hΛ_nn : 0 ≤ Λ := by positivity
  let v : ℝ → ℝ → ℝ² := fun t θ ↦
    deriv (legendreCurvatureBeta (γ t) (ν t)) θ • unitTangent θ +
      (legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t)) • unitOuterNormal θ
  have hv_deriv : ∀ t ≥ 0, ∀ θ : ℝ, HasDerivWithinAt (fun s ↦ γ s θ) (v t θ) (Set.Ici 0) t := by
    intro t ht θ
    have hd := (hg'.2.2.2.2.2.2 t ht θ).1
    have hνt := nu_eq_initial_of_isGaugeFixedLegendreFlow hg ht
    simpa only [v, hνt, legendreCurvatureL_unitOuterNormal, div_one,
      legendreMovingNormal_unitOuterNormal,
      show deriv (fun u ↦ legendreCurvatureBeta (γ t) unitOuterNormal u -
          areaNonlocalTerm (γ t) unitOuterNormal) θ =
        deriv (legendreCurvatureBeta (γ t) unitOuterNormal) θ from
        deriv_sub_const _] using hd
  have hv_bound : ∀ t ≥ 0, ∀ θ : ℝ, ‖v t θ‖ ≤ Λ * Real.exp (-3 * t) := by
    intro t ht θ
    have hνt := nu_eq_initial_of_isGaugeFixedLegendreFlow hg ht
    have hLlow := (hLbds t ht).1
    have hsqrt_pos : 0 < 2 * Real.sqrt (Real.pi * algebraicArea γ₀) := by positivity
    have hLt_pos : 0 < algebraicLength (γ t) unitOuterNormal := hsqrt_pos.trans_le hLlow
    have hterm1 : |deriv (legendreCurvatureBeta (γ t) (ν t)) θ| ≤ C₁ * Real.exp (-3 * t) := by
      simpa only [iteratedDeriv_one] using hβ'_dec t ht θ
    have hterm2 := hβ_dec hnl ht θ
    have hterm3 : |lengthNonlocalTerm (γ t) (ν t) - areaNonlocalTerm (γ t) (ν t)| ≤
        (Q₀ / (2 * Real.sqrt (Real.pi * algebraicArea γ₀))) * Real.exp (-3 * t) := by
      rw [show lengthNonlocalTerm (γ t) (ν t) - areaNonlocalTerm (γ t) (ν t) =
          (algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi) -
            ∫ u in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) u ^ 2) /
            algebraicLength (γ t) unitOuterNormal by
        rw [lengthNonlocalTerm_def, areaNonlocalTerm_def, hνt]
        field_simp [hLt_pos.ne', Real.two_pi_pos.ne'], abs_div, abs_of_pos hLt_pos]
      calc _ ≤ (Q₀ * Real.exp (-6 * t)) / (2 * Real.sqrt (Real.pi * algebraicArea γ₀)) :=
            div_le_div₀ (by positivity) (lem_sdx hflow hA₀ hL₀ ht) hsqrt_pos hLlow
        _ = (Q₀ / (2 * Real.sqrt (Real.pi * algebraicArea γ₀))) * Real.exp (-6 * t) := by ring
        _ ≤ (Q₀ / (2 * Real.sqrt (Real.pi * algebraicArea γ₀))) * Real.exp (-3 * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have hnorm : ‖v t θ‖ ≤ |deriv (legendreCurvatureBeta (γ t) (ν t)) θ| +
        |legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t)| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_unitTangent,
        norm_unitOuterNormal, mul_one, mul_one]
    have htri := abs_sub_le (legendreCurvatureBeta (γ t) (ν t) θ) (lengthNonlocalTerm (γ t) (ν t))
      (areaNonlocalTerm (γ t) (ν t))
    dsimp only [Λ]; linarith
  have hderiv_bound : ∀ t ≥ 0, ∀ θ : ℝ,
      ‖derivWithin (fun s ↦ γ s θ) (Set.Ici 0) t‖ ≤ Λ * Real.exp (-3 * t) := by
    intro t ht θ
    rw [(hv_deriv t ht θ).derivWithin (uniqueDiffOn_Ici 0 t ht)]
    exact hv_bound t ht θ
  have hv_cont : ∀ θ : ℝ, ContinuousOn (fun s ↦ v s θ) (Set.Ici 0) := fun θ ↦ by
    have hB := contDiffOn_legendreCurvatureBeta_of_contDiffOn_Ici hg'.1 hg'.2.1
    exact ((contDiffOn_time_slice_of_contDiffOn_Ici (contDiffOn_deriv_of_contDiffOn_Ici hB)
      θ).continuousOn.smul continuousOn_const).add
      (((contDiffOn_time_slice_of_contDiffOn_Ici hB θ).continuousOn.sub
        (isNonlocalUnitFlow_iff.mp hnl).1.continuousOn).smul continuousOn_const)
  have hdist_bound : ∀ t ≥ 0, ∀ θ : ℝ,
      ‖γ t θ - (steinerPoint γ₀ + Real.sqrt (algebraicArea γ₀ / Real.pi) • unitOuterNormal θ)‖ ≤
        (Λ / 3) * Real.exp (-3 * t) := by
    intro t ht θ
    refine le_of_tendsto ((tendsto_const_nhds.sub (hγ_tend.tendsto_at θ)).norm) ?_
    filter_upwards [Ici_mem_atTop t] with T hT
    have hsub : uIcc t T ⊆ Set.Ici 0 := by
      rw [uIcc_of_le hT]; exact fun s hs ↦ ht.trans hs.1
    have hftc : ∫ s in t..T, v s θ = γ T θ - γ t θ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
        ((contDiffOn_time_slice_of_contDiffOn_Ici hg'.1 θ).continuousOn.mono
          fun s hs ↦ ht.trans hs.1)
        (fun s hs ↦ (hv_deriv s (ht.trans hs.1.le) θ).hasDerivAt
          (Ici_mem_nhds (ht.trans_lt hs.1)))
        ((hv_cont θ).mono hsub).intervalIntegrable
    have hc_exp : Continuous fun s : ℝ ↦ Λ * Real.exp (-3 * s) := by fun_prop
    have hnorm_le : ‖γ t θ - γ T θ‖ ≤ ∫ s in t..T, Λ * Real.exp (-3 * s) := by
      rw [norm_sub_rev, ← hftc]
      refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
      exact intervalIntegral.integral_mono_on hT ((hv_cont θ).mono hsub).norm.intervalIntegrable
        (hc_exp.intervalIntegrable _ _) fun s hs ↦ hv_bound s (ht.trans hs.1) θ
    have hint_exp : ∫ s in t..T, Λ * Real.exp (-3 * s) =
        (Λ / 3) * Real.exp (-3 * t) - (Λ / 3) * Real.exp (-3 * T) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ -(Λ / 3) * Real.exp (-3 * s))
        (fun s _ ↦ (((Real.hasDerivAt_exp (-3 * s)).comp s
          ((hasDerivAt_id s).const_mul (-3 : ℝ))).const_mul (-(Λ / 3))).congr_deriv (by ring))
        (hc_exp.intervalIntegrable _ _)]
      ring
    rw [hint_exp] at hnorm_le
    have hsub_nn : 0 ≤ (Λ / 3) * Real.exp (-3 * T) := by positivity
    linarith
  exact ⟨Λ, hΛ_nn, hderiv_bound, hdist_bound, hγ_tend⟩

end Papers.arxiv_2404_11872
