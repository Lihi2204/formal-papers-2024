module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Michael Herty,
   Yuyang Huang, Dante Kalise, Chiara Segala, "Data/moment-driven approaches for fast predictive
   control of collective dynamics", arXiv:2402.15611, https://arxiv.org/abs/2402.15611. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moment-Driven Predictive Control (MdPC): Variance Bounds and Trigger Algorithm

Formalization of Sections 4.2-4.3 (`\label{sec:mean-field}`, `\label{sec:MdPC}`) of Giacomo Albi,
Sara Bicego, Michael Herty, Yuyang Huang, Dante Kalise, and Chiara Segala,
"Data/moment-driven approaches for fast predictive control of collective dynamics"
(`arXiv:2402.15611`, `main_preprint.tex`).

## Main declarations

- `meanFieldMeanVel`, `meanFieldVelVariance`, `integral_pairwise_vel_sq_eq_two_mul_variance`,
  `integral_kernel_pairwise_vel_sq_bounds`, `meanFieldVelVariance_deriv_bounds`,
  `meanFieldVelVariance_exp_bounds`, `mdpcDampingFactor`, `mdpcBoundIntegralSigned`,
  `meanFieldVelVariance_upper_bound`, `meanFieldVelVariance_repaired_lower_bound`:
  mean-field velocity variance bounds and Proposition 2 (`\label{prop:Bounds}`, Eqs. (37)-(38)).
- `mdpcVarianceGap`, `mdpcNextTriggerTime`, `mdpcTriggerSeq`, `mdpcNextTriggerTime_ge`,
  `mdpcNextTriggerTime_gt`, `mdpcTriggerSeq_terminates`: variance error indicator
  `Δ_σ(t_0, t)` (`\label{eq:chk_bound}`, Eq. (39)) and adaptive recalibration trigger
  algorithm (`\label{alg:MPCsigma}`, Algorithm 1).

## Source correspondence

Corresponds to `main_preprint.tex`, Sections 4.2-4.3:
- Section 4.2, Eqs. (37)-(38) (`\label{sec:mean-field}`, `\label{prop:Bounds}`,
  `\label{ul_bounds}`, `\label{B}`): `meanFieldMeanVel`, `meanFieldVelVariance`,
  `meanFieldVelVariance_deriv_bounds`, `meanFieldVelVariance_exp_bounds`,
  `mdpcDampingFactor`, `mdpcBoundIntegralSigned`,
  `meanFieldVelVariance_upper_bound`, `meanFieldVelVariance_repaired_lower_bound`.
- Section 4.3, Eq. (39) & Algorithm 1 (`\label{sec:MdPC}`, `\label{alg:MPCsigma}`):
  `mdpcVarianceGap`, `mdpcNextTriggerTime`, `mdpcTriggerSeq`, `mdpcNextTriggerTime_gt`,
  `mdpcTriggerSeq_terminates`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2402_15611

/-! ### 1. Mean-Field Velocity Variance Estimates (Proposition 2) -/

/-- Mean-field ensemble mean velocity `v̄ = ∫ z, g(z) • z.2 ∂μ`. -/
noncomputable def meanFieldMeanVel {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ z, g z • z.2 ∂μ

/-- Mean-field velocity variance `σ²[g] = ∫ z, g(z) * ‖z.2 - v̄‖^2 ∂μ`. -/
noncomputable def meanFieldVelVariance {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (vBar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, g z * ‖z.2 - vBar‖ ^ 2 ∂μ

/-- Nonnegativity of `meanFieldVelVariance` for a nonnegative density `g`. -/
theorem meanFieldVelVariance_nonneg {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ z, 0 ≤ g z) (vBar : EuclideanSpace ℝ (Fin d)) :
    0 ≤ meanFieldVelVariance μ g vBar :=
  integral_nonneg fun z ↦ mul_nonneg (hg z) (sq_nonneg _)

/-- Double-integral pairwise velocity squared identity:
`∫ z₁, ∫ z₂, g(z₁) g(z₂) ‖z₂.2 - z₁.2‖^2 ∂μ ∂μ = 2 σ²[g]`
for any unit-mass density centered at `vBar`. -/
theorem integral_pairwise_vel_sq_eq_two_mul_variance {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {vBar : EuclideanSpace ℝ (Fin d)}
    (hmass : ∫ z, g z ∂μ = 1)
    (hmean : ∫ z, g z • (z.2 - vBar) ∂μ = 0)
    (hg_int : Integrable g μ)
    (hvar_int : Integrable (fun z ↦ g z * ‖z.2 - vBar‖ ^ 2) μ)
    (hlin_int : Integrable (fun z ↦ g z • (z.2 - vBar)) μ) :
    ∫ z₁, ∫ z₂, g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2 ∂μ ∂μ =
      2 * meanFieldVelVariance μ g vBar := by
  have hexp : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2 =
        g z₁ * (g z₂ * ‖z₂.2 - vBar‖ ^ 2) +
        (g z₁ * ‖z₁.2 - vBar‖ ^ 2) * g z₂ -
        2 * inner ℝ (g z₁ • (z₁.2 - vBar)) (g z₂ • (z₂.2 - vBar)) := by
    intro z₁ z₂
    have hsub : z₂.2 - z₁.2 = (z₂.2 - vBar) - (z₁.2 - vBar) := by abel
    rw [hsub, norm_sub_sq_real, inner_smul_left, inner_smul_right,
      real_inner_comm (z₂.2 - vBar) (z₁.2 - vBar)]
    simp only [conj_trivial]
    ring
  have hinner_zero : ∀ z₁,
      ∫ z₂, inner ℝ (g z₁ • (z₁.2 - vBar)) (g z₂ • (z₂.2 - vBar)) ∂μ = 0 := by
    intro z₁
    have hcomm :
        ∫ z₂, innerSL ℝ (g z₁ • (z₁.2 - vBar)) (g z₂ • (z₂.2 - vBar)) ∂μ =
          innerSL ℝ (g z₁ • (z₁.2 - vBar)) (∫ z₂, g z₂ • (z₂.2 - vBar) ∂μ) :=
      ContinuousLinearMap.integral_comp_comm _ hlin_int
    change ∫ z₂, innerSL ℝ (g z₁ • (z₁.2 - vBar)) (g z₂ • (z₂.2 - vBar)) ∂μ = 0
    rw [hcomm, hmean, map_zero]
  have hint₂ : ∀ z₁,
      ∫ z₂, g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2 ∂μ =
        g z₁ * meanFieldVelVariance μ g vBar + g z₁ * ‖z₁.2 - vBar‖ ^ 2 := by
    intro z₁
    simp_rw [hexp z₁]
    have hi1 : Integrable (fun z₂ ↦ g z₁ * (g z₂ * ‖z₂.2 - vBar‖ ^ 2)) μ :=
      hvar_int.const_mul _
    have hi2 : Integrable (fun z₂ ↦ (g z₁ * ‖z₁.2 - vBar‖ ^ 2) * g z₂) μ :=
      hg_int.const_mul _
    have hi12 : Integrable
        (fun z₂ ↦ g z₁ * (g z₂ * ‖z₂.2 - vBar‖ ^ 2) +
          (g z₁ * ‖z₁.2 - vBar‖ ^ 2) * g z₂) μ :=
      hi1.add hi2
    have hi3 : Integrable
        (fun z₂ ↦ 2 * inner ℝ (g z₁ • (z₁.2 - vBar)) (g z₂ • (z₂.2 - vBar))) μ :=
      ((innerSL ℝ (g z₁ • (z₁.2 - vBar))).integrable_comp hlin_int).const_mul 2
    rw [integral_sub hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hmass, hinner_zero z₁]
    simp only [meanFieldVelVariance, mul_one, mul_zero, sub_zero]
  simp_rw [hint₂]
  rw [integral_add (hg_int.mul_const _) hvar_int, integral_mul_const, hmass]
  simp only [meanFieldVelVariance, one_mul]
  ring

/-- Kernel-weighted pairwise velocity dissipation sandwich when `a(r) ∈ [-α, β]`
(`0 ≤ α`, `0 ≤ β`). -/
theorem integral_kernel_pairwise_vel_sq_bounds {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {a : ℝ → ℝ} {α β : ℝ} {vBar : EuclideanSpace ℝ (Fin d)}
    (hg_nonneg : ∀ z, 0 ≤ g z)
    (ha_lower : ∀ r, -α ≤ a r) (ha_upper : ∀ r, a r ≤ β)
    (hmass : ∫ z, g z ∂μ = 1)
    (hmean : ∫ z, g z • (z.2 - vBar) ∂μ = 0)
    (hg_int : Integrable g μ)
    (hvar_int : Integrable (fun z ↦ g z * ‖z.2 - vBar‖ ^ 2) μ)
    (hlin_int : Integrable (fun z ↦ g z • (z.2 - vBar)) μ)
    (hk_int_outer : Integrable
      (fun z₁ ↦ ∫ z₂, a ‖z₂.1 - z₁.1‖ * (g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2) ∂μ) μ)
    (hk_int_inner : ∀ z₁, Integrable
      (fun z₂ ↦ a ‖z₂.1 - z₁.1‖ * (g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2)) μ) :
    -2 * α * meanFieldVelVariance μ g vBar ≤
      ∫ z₁, ∫ z₂, a ‖z₂.1 - z₁.1‖ * (g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2) ∂μ ∂μ ∧
    ∫ z₁, ∫ z₂, a ‖z₂.1 - z₁.1‖ * (g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2) ∂μ ∂μ ≤
      2 * β * meanFieldVelVariance μ g vBar := by
  have hbase_int₂ : ∀ z₁, Integrable (fun z₂ ↦ g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2) μ := by
    intro z₁
    have hsplit : (fun z₂ ↦ g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2) =
        fun z₂ ↦ g z₁ * (g z₂ * ‖z₂.2 - vBar‖ ^ 2) +
          (g z₁ * ‖z₁.2 - vBar‖ ^ 2) * g z₂ -
          2 * inner ℝ (g z₁ • (z₁.2 - vBar)) (g z₂ • (z₂.2 - vBar)) := by
      ext z₂
      have hsub : z₂.2 - z₁.2 = (z₂.2 - vBar) - (z₁.2 - vBar) := by abel
      rw [hsub, norm_sub_sq_real, inner_smul_left, inner_smul_right,
        real_inner_comm (z₂.2 - vBar) (z₁.2 - vBar)]
      simp only [conj_trivial]
      ring
    rw [hsplit]
    exact ((hvar_int.const_mul _).add (hg_int.const_mul _)).sub
      (((innerSL ℝ (g z₁ • (z₁.2 - vBar))).integrable_comp hlin_int).const_mul 2)
  have hbase_int₁ : Integrable
      (fun z₁ ↦ ∫ z₂, g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2 ∂μ) μ := by
    have hform : (fun z₁ ↦ ∫ z₂, g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2 ∂μ) =
        fun z₁ ↦ g z₁ * meanFieldVelVariance μ g vBar + g z₁ * ‖z₁.2 - vBar‖ ^ 2 := by
      ext z₁
      have hsub : ∀ z₂, g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2 =
          g z₁ * (g z₂ * ‖z₂.2 - vBar‖ ^ 2) +
          (g z₁ * ‖z₁.2 - vBar‖ ^ 2) * g z₂ -
          2 * inner ℝ (g z₁ • (z₁.2 - vBar)) (g z₂ • (z₂.2 - vBar)) := by
        intro z₂
        have hs : z₂.2 - z₁.2 = (z₂.2 - vBar) - (z₁.2 - vBar) := by abel
        rw [hs, norm_sub_sq_real, inner_smul_left, inner_smul_right,
          real_inner_comm (z₂.2 - vBar) (z₁.2 - vBar)]
        simp only [conj_trivial]
        ring
      simp_rw [hsub]
      have hinner_z : ∫ z₂, inner ℝ (g z₁ • (z₁.2 - vBar)) (g z₂ • (z₂.2 - vBar)) ∂μ = 0 := by
        have hcomm :
            ∫ z₂, innerSL ℝ (g z₁ • (z₁.2 - vBar)) (g z₂ • (z₂.2 - vBar)) ∂μ =
              innerSL ℝ (g z₁ • (z₁.2 - vBar)) (∫ z₂, g z₂ • (z₂.2 - vBar) ∂μ) :=
          ContinuousLinearMap.integral_comp_comm _ hlin_int
        change ∫ z₂, innerSL ℝ (g z₁ • (z₁.2 - vBar)) (g z₂ • (z₂.2 - vBar)) ∂μ = 0
        rw [hcomm, hmean, map_zero]
      have hi1 : Integrable (fun z₂ ↦ g z₁ * (g z₂ * ‖z₂.2 - vBar‖ ^ 2)) μ :=
        hvar_int.const_mul _
      have hi2 : Integrable (fun z₂ ↦ (g z₁ * ‖z₁.2 - vBar‖ ^ 2) * g z₂) μ :=
        hg_int.const_mul _
      have hi12 : Integrable
          (fun z₂ ↦ g z₁ * (g z₂ * ‖z₂.2 - vBar‖ ^ 2) +
            (g z₁ * ‖z₁.2 - vBar‖ ^ 2) * g z₂) μ :=
        hi1.add hi2
      have hi3 : Integrable
          (fun z₂ ↦ 2 * inner ℝ (g z₁ • (z₁.2 - vBar)) (g z₂ • (z₂.2 - vBar))) μ :=
        ((innerSL ℝ (g z₁ • (z₁.2 - vBar))).integrable_comp hlin_int).const_mul 2
      rw [integral_sub hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hmass, hinner_z]
      simp [meanFieldVelVariance]
    rw [hform]
    exact (hg_int.mul_const _).add hvar_int
  have hpair_nonneg : ∀ z₁ z₂, 0 ≤ g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2 :=
    fun z₁ z₂ ↦ mul_nonneg (mul_nonneg (hg_nonneg z₁) (hg_nonneg z₂)) (sq_nonneg _)
  have htwo := integral_pairwise_vel_sq_eq_two_mul_variance hmass hmean hg_int hvar_int hlin_int
  constructor
  · have hle : (-α) * (2 * meanFieldVelVariance μ g vBar) ≤
        ∫ z₁, ∫ z₂, a ‖z₂.1 - z₁.1‖ * (g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2) ∂μ ∂μ := by
      rw [← htwo, ← integral_const_mul]
      refine integral_mono (hbase_int₁.const_mul (-α)) hk_int_outer fun z₁ ↦ ?_
      rw [← integral_const_mul]
      refine integral_mono ((hbase_int₂ z₁).const_mul (-α)) (hk_int_inner z₁) fun z₂ ↦ ?_
      exact mul_le_mul_of_nonneg_right (ha_lower _) (hpair_nonneg z₁ z₂)
    linarith
  · have hle : (∫ z₁, ∫ z₂, a ‖z₂.1 - z₁.1‖ * (g z₁ * g z₂ * ‖z₂.2 - z₁.2‖ ^ 2) ∂μ ∂μ) ≤
        β * (2 * meanFieldVelVariance μ g vBar) := by
      rw [← htwo, ← integral_const_mul]
      refine integral_mono hk_int_outer (hbase_int₁.const_mul β) fun z₁ ↦ ?_
      rw [← integral_const_mul]
      refine integral_mono (hk_int_inner z₁) ((hbase_int₂ z₁).const_mul β) fun z₂ ↦ ?_
      exact mul_le_mul_of_nonneg_right (ha_upper _) (hpair_nonneg z₁ z₂)
    linarith

/-- Variance differential inequality derived from the controlled Vlasov variance balance
`(σ²)'(t) = -∬ a(‖x₂ - x₁‖) g(t, z₁) g(t, z₂) ‖v₂ - v₁‖² - (2 / ν) k_d(t) σ²(t)`. -/
theorem meanFieldVelVariance_deriv_bounds {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))]
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    {g : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {σ_sq kd a : ℝ → ℝ} {α β ν : ℝ} {vBar : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hvar_eq : σ_sq t = meanFieldVelVariance μ (g t) vBar)
    (hbal : deriv σ_sq t =
      -(∫ z₁, ∫ z₂, a ‖z₂.1 - z₁.1‖ * (g t z₁ * g t z₂ * ‖z₂.2 - z₁.2‖ ^ 2) ∂μ ∂μ) -
        (2 / ν) * kd t * σ_sq t)
    (hg_nonneg : ∀ z, 0 ≤ g t z)
    (ha_lower : ∀ r, -α ≤ a r) (ha_upper : ∀ r, a r ≤ β)
    (hmass : ∫ z, g t z ∂μ = 1)
    (hmean : ∫ z, g t z • (z.2 - vBar) ∂μ = 0)
    (hg_int : Integrable (g t) μ)
    (hvar_int : Integrable (fun z ↦ g t z * ‖z.2 - vBar‖ ^ 2) μ)
    (hlin_int : Integrable (fun z ↦ g t z • (z.2 - vBar)) μ)
    (hk_int_outer : Integrable
      (fun z₁ ↦ ∫ z₂, a ‖z₂.1 - z₁.1‖ * (g t z₁ * g t z₂ * ‖z₂.2 - z₁.2‖ ^ 2) ∂μ) μ)
    (hk_int_inner : ∀ z₁, Integrable
      (fun z₂ ↦ a ‖z₂.1 - z₁.1‖ * (g t z₁ * g t z₂ * ‖z₂.2 - z₁.2‖ ^ 2)) μ) :
    (-2 * β - (2 / ν) * kd t) * σ_sq t ≤ deriv σ_sq t ∧
      deriv σ_sq t ≤ (2 * α - (2 / ν) * kd t) * σ_sq t := by
  obtain ⟨hlo, hhi⟩ := integral_kernel_pairwise_vel_sq_bounds hg_nonneg ha_lower ha_upper
    hmass hmean hg_int hvar_int hlin_int hk_int_outer hk_int_inner
  rw [← hvar_eq] at hlo hhi
  constructor <;> linarith

/-- Integrating-factor Gronwall exponential lower bound for variance evolution
satisfying `(-2β - (2/ν) kd(t)) σ²(t) ≤ (σ²)'(t)`. -/
theorem meanFieldVelVariance_exp_lower_bound {σ_sq kd : ℝ → ℝ} {β ν t : ℝ}
    (ht : 0 ≤ t)
    (hkd_cont : Continuous kd)
    (hdiff : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ σ_sq s)
    (hlower : ∀ s ∈ Icc (0 : ℝ) t, (-2 * β - (2 / ν) * kd s) * σ_sq s ≤ deriv σ_sq s) :
    σ_sq 0 * Real.exp (-2 * β * t) * Real.exp (-(2 / ν) * ∫ r in (0 : ℝ)..t, kd r) ≤
      σ_sq t := by
  have hint_deriv : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ ∫ r in (0 : ℝ)..τ, kd r) (kd s) s :=
    fun s ↦ intervalIntegral.integral_hasDerivAt_right (hkd_cont.intervalIntegrable 0 s)
      (hkd_cont.stronglyMeasurableAtFilter _ _) hkd_cont.continuousAt
  let φ : ℝ → ℝ := fun s ↦ σ_sq s * Real.exp (2 * β * s + (2 / ν) * ∫ r in (0 : ℝ)..s, kd r)
  have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt φ ((deriv σ_sq s + (2 * β + (2 / ν) * kd s) * σ_sq s) *
        Real.exp (2 * β * s + (2 / ν) * ∫ r in (0 : ℝ)..s, kd r)) s := by
    intro s hs
    have hexp_d : HasDerivAt
        (fun τ ↦ Real.exp (2 * β * τ + (2 / ν) * ∫ r in (0 : ℝ)..τ, kd r))
        (Real.exp (2 * β * s + (2 / ν) * ∫ r in (0 : ℝ)..s, kd r) *
          (2 * β + (2 / ν) * kd s)) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * β * τ) (2 * β) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * β)
      exact (hlin.add ((hint_deriv s).const_mul (2 / ν))).exp
    convert (hdiff s hs).hasDerivAt.mul hexp_d using 1
    ring
  have hφ_mono : MonotoneOn φ (Icc (0 : ℝ) t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' := interior_subset hs
    rw [(hφ_deriv s hs').deriv]
    exact mul_nonneg (by linarith [hlower s hs']) (Real.exp_pos _).le
  have h0le : φ 0 ≤ φ t := hφ_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [φ] at h0le
  simp only [mul_zero, intervalIntegral.integral_same, add_zero, Real.exp_zero, mul_one] at h0le
  have hpos : 0 < Real.exp (2 * β * t + (2 / ν) * ∫ r in (0 : ℝ)..t, kd r) := Real.exp_pos _
  calc
    σ_sq 0 * Real.exp (-2 * β * t) * Real.exp (-(2 / ν) * ∫ r in (0 : ℝ)..t, kd r)
      = σ_sq 0 * (Real.exp (2 * β * t + (2 / ν) * ∫ r in (0 : ℝ)..t, kd r))⁻¹ := by
          rw [← Real.exp_neg, mul_assoc, ← Real.exp_add]
          congr 2; ring
    _ ≤ σ_sq t := (mul_inv_le_iff₀ hpos).mpr h0le

/-- Integrating-factor Gronwall exponential upper bound for variance evolution
satisfying `(σ²)'(t) ≤ (2α - (2/ν) kd(t)) σ²(t)`. -/
theorem meanFieldVelVariance_exp_upper_bound {σ_sq kd : ℝ → ℝ} {α ν t : ℝ}
    (ht : 0 ≤ t)
    (hkd_cont : Continuous kd)
    (hdiff : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ σ_sq s)
    (hupper : ∀ s ∈ Icc (0 : ℝ) t, deriv σ_sq s ≤ (2 * α - (2 / ν) * kd s) * σ_sq s) :
    σ_sq t ≤
      σ_sq 0 * Real.exp (2 * α * t) * Real.exp (-(2 / ν) * ∫ r in (0 : ℝ)..t, kd r) := by
  have hint_deriv : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ ∫ r in (0 : ℝ)..τ, kd r) (kd s) s :=
    fun s ↦ intervalIntegral.integral_hasDerivAt_right (hkd_cont.intervalIntegrable 0 s)
      (hkd_cont.stronglyMeasurableAtFilter _ _) hkd_cont.continuousAt
  let ψ : ℝ → ℝ := fun s ↦ σ_sq s * Real.exp (-2 * α * s + (2 / ν) * ∫ r in (0 : ℝ)..s, kd r)
  have hψ_deriv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt ψ ((deriv σ_sq s + (-2 * α + (2 / ν) * kd s) * σ_sq s) *
        Real.exp (-2 * α * s + (2 / ν) * ∫ r in (0 : ℝ)..s, kd r)) s := by
    intro s hs
    have hexp_d : HasDerivAt
        (fun τ ↦ Real.exp (-2 * α * τ + (2 / ν) * ∫ r in (0 : ℝ)..τ, kd r))
        (Real.exp (-2 * α * s + (2 / ν) * ∫ r in (0 : ℝ)..s, kd r) *
          (-2 * α + (2 / ν) * kd s)) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -2 * α * τ) (-2 * α) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 * α)
      exact (hlin.add ((hint_deriv s).const_mul (2 / ν))).exp
    convert (hdiff s hs).hasDerivAt.mul hexp_d using 1
    ring
  have hψ_anti : AntitoneOn ψ (Icc (0 : ℝ) t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hs' := interior_subset hs
    rw [(hψ_deriv s hs').deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hupper s hs']) (Real.exp_pos _).le
  have htle : ψ t ≤ ψ 0 := hψ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [ψ] at htle
  simp only [mul_zero, intervalIntegral.integral_same, add_zero, Real.exp_zero, mul_one] at htle
  have hpos : 0 < Real.exp (-2 * α * t + (2 / ν) * ∫ r in (0 : ℝ)..t, kd r) := Real.exp_pos _
  calc
    σ_sq t ≤ σ_sq 0 * (Real.exp (-2 * α * t + (2 / ν) * ∫ r in (0 : ℝ)..t, kd r))⁻¹ :=
      (le_mul_inv_iff₀ hpos).mpr htle
    _ = σ_sq 0 * Real.exp (2 * α * t) * Real.exp (-(2 / ν) * ∫ r in (0 : ℝ)..t, kd r) := by
      rw [← Real.exp_neg, mul_assoc (σ_sq 0), ← Real.exp_add]
      congr 2; ring

/-- Integrating-factor Gronwall exponential lower and upper bounds for variance evolution
satisfying `(-2β - (2/ν) kd(t)) σ²(t) ≤ (σ²)'(t) ≤ (2α - (2/ν) kd(t)) σ²(t)`. -/
theorem meanFieldVelVariance_exp_bounds {σ_sq kd : ℝ → ℝ} {α β ν t : ℝ}
    (ht : 0 ≤ t)
    (hkd_cont : Continuous kd)
    (hdiff : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ σ_sq s)
    (hlower : ∀ s ∈ Icc (0 : ℝ) t, (-2 * β - (2 / ν) * kd s) * σ_sq s ≤ deriv σ_sq s)
    (hupper : ∀ s ∈ Icc (0 : ℝ) t, deriv σ_sq s ≤ (2 * α - (2 / ν) * kd s) * σ_sq s) :
    σ_sq 0 * Real.exp (-2 * β * t) * Real.exp (-(2 / ν) * ∫ r in (0 : ℝ)..t, kd r) ≤ σ_sq t ∧
    σ_sq t ≤ σ_sq 0 * Real.exp (2 * α * t) * Real.exp (-(2 / ν) * ∫ r in (0 : ℝ)..t, kd r) :=
  ⟨meanFieldVelVariance_exp_lower_bound ht hkd_cont hdiff hlower,
   meanFieldVelVariance_exp_upper_bound ht hkd_cont hdiff hupper⟩

/-- Linearized mean-field damping factor
`η(τ) = exp(-2 pBar τ - (1 / ν) ∫_0^τ k_d(r) dr)` (`\label{B}`, Eq. (38)). -/
noncomputable def mdpcDampingFactor (pBar ν : ℝ) (kd : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.exp (-2 * pBar * τ - (1 / ν) * ∫ r in (0 : ℝ)..τ, kd r)

/-- Unshifted Riccati damping factor `η₀(τ) = exp(-(1 / ν) ∫_0^τ k_d(r) dr)`
used in the repaired lower bound of Proposition 2. -/
noncomputable def mdpcRiccatiDampingFactor (ν : ℝ) (kd : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.exp (-(1 / ν) * ∫ r in (0 : ℝ)..τ, kd r)

/-- Error-bound integral `B^±_c(t₀, t)` (`\label{B}`, Eq. (38)) with `sign = 1` (`B^+_c`)
or `sign = -1` (`B^-_c`). -/
noncomputable def mdpcBoundIntegralSigned (pBar ν c sign : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (1 / ν) * ∫ s in t₀..t,
    mdpcDampingFactor pBar ν kd (s - t₀) * kd s * Real.exp (sign * c * (s - t₀))

/-- Repaired lower-bound integral `B^+_{0,c}(t₀, t)` using `mdpcRiccatiDampingFactor`. -/
noncomputable def mdpcRepairedLowerIntegral (ν c : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (1 / ν) * ∫ s in t₀..t,
    mdpcRiccatiDampingFactor ν kd (s - t₀) * kd s * Real.exp (c * (s - t₀))

/-- Nonnegativity of `mdpcBoundIntegralSigned pBar ν α (-1) kd 0 t` (`B^-_α(0, t)`)
for `0 < ν`, `0 ≤ t`, and `0 ≤ kd s` on `[0, t]`. -/
theorem mdpcBoundIntegral_neg_nonneg {pBar ν α t : ℝ} {kd : ℝ → ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (hkd_nonneg : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ kd s) :
    0 ≤ mdpcBoundIntegralSigned pBar ν α (-1) kd 0 t := by
  rw [mdpcBoundIntegralSigned]
  refine mul_nonneg (by positivity) ?_
  refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
  have h1 : 0 ≤ mdpcDampingFactor pBar ν kd (s - 0) := (Real.exp_pos _).le
  have h2 : 0 ≤ kd s := hkd_nonneg s hs
  have h3 : 0 ≤ Real.exp (-1 * α * (s - 0)) := (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- **Proposition 2 Upper Bound (`\label{prop:Bounds}`, Eq. (37))**:
For `0 < ν`, `0 ≤ t`, `0 ≤ σ²(0)`, and `0 ≤ kd s` on `[0, t]`,
`σ²(t) ≤ σ²(0) * exp(2 α t) * (1 + B^-_α(0, t))^2`. -/
theorem meanFieldVelVariance_upper_bound {σ_sq kd : ℝ → ℝ} {pBar α ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (hσ0 : 0 ≤ σ_sq 0)
    (hkd_cont : Continuous kd)
    (hkd_nonneg : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ kd s)
    (hdiff : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ σ_sq s)
    (hupper : ∀ s ∈ Icc (0 : ℝ) t, deriv σ_sq s ≤ (2 * α - (2 / ν) * kd s) * σ_sq s) :
    σ_sq t ≤ σ_sq 0 * Real.exp (2 * α * t) *
      (1 + mdpcBoundIntegralSigned pBar ν α (-1) kd 0 t) ^ 2 := by
  have hexp := meanFieldVelVariance_exp_upper_bound ht hkd_cont hdiff hupper
  have hint_nonneg : 0 ≤ ∫ r in (0 : ℝ)..t, kd r :=
    intervalIntegral.integral_nonneg ht hkd_nonneg
  have hexp_le_one : Real.exp (-(1 / ν) * ∫ r in (0 : ℝ)..t, kd r) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hint_nonneg
  have hB_nonneg : 0 ≤ mdpcBoundIntegralSigned pBar ν α (-1) kd 0 t :=
    mdpcBoundIntegral_neg_nonneg hν ht hkd_nonneg
  have hsq : Real.exp (-(2 / ν) * ∫ r in (0 : ℝ)..t, kd r) ≤
      (1 + mdpcBoundIntegralSigned pBar ν α (-1) kd 0 t) ^ 2 := by
    have hrewrite : Real.exp (-(2 / ν) * ∫ r in (0 : ℝ)..t, kd r) =
        (Real.exp (-(1 / ν) * ∫ r in (0 : ℝ)..t, kd r)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hrewrite]
    exact sq_le_sq' (by linarith [Real.exp_pos (-(1 / ν) * ∫ r in (0 : ℝ)..t, kd r)])
      (by linarith)
  calc
    σ_sq t ≤ σ_sq 0 * Real.exp (2 * α * t) * Real.exp (-(2 / ν) * ∫ r in (0 : ℝ)..t, kd r) :=
      hexp
    _ ≤ σ_sq 0 * Real.exp (2 * α * t) *
          (1 + mdpcBoundIntegralSigned pBar ν α (-1) kd 0 t) ^ 2 := by
      gcongr

/-- **Repaired Proposition 2 Lower Bound (`\label{prop:Bounds}`, Eq. (37))**:
Using the unshifted Riccati damping factor `η₀(τ) = exp(-(1/ν) ∫_0^τ k_d(r) dr)`
(without `-2 pBar τ`), `1 - B^+_{0,0}(0, t) = exp(-(1/ν) ∫_0^t k_d(r) dr)` and
`σ²(0) * exp(-2 β t) * (1 - B^+_{0,0}(0, t))^2 ≤ σ²(t)`. -/
theorem meanFieldVelVariance_repaired_lower_bound {σ_sq kd : ℝ → ℝ} {β ν t : ℝ}
    (ht : 0 ≤ t)
    (hkd_cont : Continuous kd)
    (hdiff : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ σ_sq s)
    (hlower : ∀ s ∈ Icc (0 : ℝ) t, (-2 * β - (2 / ν) * kd s) * σ_sq s ≤ deriv σ_sq s) :
    σ_sq 0 * Real.exp (-2 * β * t) * (1 - mdpcRepairedLowerIntegral ν 0 kd 0 t) ^ 2 ≤
      σ_sq t := by
  have hint_deriv : ∀ s : ℝ,
      HasDerivAt (fun τ ↦ ∫ r in (0 : ℝ)..τ, kd r) (kd s) s :=
    fun s ↦ intervalIntegral.integral_hasDerivAt_right (hkd_cont.intervalIntegrable 0 s)
      (hkd_cont.stronglyMeasurableAtFilter _ _) hkd_cont.continuousAt
  have hftc : (1 / ν) * ∫ s in (0 : ℝ)..t, mdpcRiccatiDampingFactor ν kd s * kd s =
      1 - mdpcRiccatiDampingFactor ν kd t := by
    have hderiv_eta : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun τ ↦ -mdpcRiccatiDampingFactor ν kd τ)
          ((1 / ν) * (mdpcRiccatiDampingFactor ν kd s * kd s)) s := by
      intro s _
      have hd : HasDerivAt (fun τ ↦ -(1 / ν) * ∫ r in (0 : ℝ)..τ, kd r)
          (-(1 / ν) * kd s) s :=
        (hint_deriv s).const_mul (-(1 / ν))
      have hexp : HasDerivAt (fun τ ↦ -Real.exp (-(1 / ν) * ∫ r in (0 : ℝ)..τ, kd r))
          (-(Real.exp (-(1 / ν) * ∫ r in (0 : ℝ)..s, kd r) * (-(1 / ν) * kd s))) s :=
        hd.exp.neg
      dsimp only [mdpcRiccatiDampingFactor]
      convert hexp using 1
      ring
    have hint_eta : IntervalIntegrable
        (fun s ↦ (1 / ν) * (mdpcRiccatiDampingFactor ν kd s * kd s)) volume 0 t := by
      refine Continuous.intervalIntegrable ?_ 0 t
      have hcont_int : Continuous (fun τ ↦ ∫ r in (0 : ℝ)..τ, kd r) :=
        continuous_iff_continuousAt.mpr fun s ↦ (hint_deriv s).continuousAt
      exact continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul hcont_int)).mul hkd_cont)
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_eta hint_eta
    rw [intervalIntegral.integral_const_mul] at hres
    dsimp only [mdpcRiccatiDampingFactor] at hres ⊢
    simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero] at hres
    linarith
  have hB0 : mdpcRepairedLowerIntegral ν 0 kd 0 t = 1 - mdpcRiccatiDampingFactor ν kd t := by
    rw [mdpcRepairedLowerIntegral]
    simp only [sub_zero, zero_mul, Real.exp_zero, mul_one]
    exact hftc
  have hsq : (1 - mdpcRepairedLowerIntegral ν 0 kd 0 t) ^ 2 =
      Real.exp (-(2 / ν) * ∫ r in (0 : ℝ)..t, kd r) := by
    rw [hB0, sub_sub_cancel]
    dsimp only [mdpcRiccatiDampingFactor]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hsq]
  exact meanFieldVelVariance_exp_lower_bound ht hkd_cont hdiff hlower

/-- Counterexample demonstrating that Proposition 2's literal lower bound
`σ²(0) * exp(-2 β t) * (1 - B^+_β(0, t))^2` (using `η(τ) = exp(-2 pBar τ - (1/ν) ∫ kd)`)
exceeds the true variance `σ²(t) = exp(-4)` when `a ≡ 1`, `α = 0`, `β = 1`, `pBar = 1`,
`ν = 1`, `kd ≡ 1`, `σ²(0) = 1`, and `t = 1`. -/
theorem errata_prop2_lower_bound_disproof :
    let kd : ℝ → ℝ := fun _ ↦ 1
    let σ_sq : ℝ → ℝ := fun t ↦ Real.exp (-4 * t)
    σ_sq 1 < σ_sq 0 * Real.exp (-2 * 1 * 1) *
      (1 - mdpcBoundIntegralSigned 1 1 1 1 kd 0 1) ^ 2 := by
  intro kd σ_sq
  have hint_kd : ∀ τ : ℝ, ∫ r in (0 : ℝ)..τ, kd r = τ := by
    intro τ; simp [kd]
  have hdamp : ∀ s : ℝ, mdpcDampingFactor 1 1 kd s = Real.exp (-3 * s) := by
    intro s
    dsimp only [mdpcDampingFactor]
    rw [hint_kd s]
    congr 1; ring
  have hB : mdpcBoundIntegralSigned 1 1 1 1 kd 0 1 = (1 - Real.exp (-2)) / 2 := by
    simp only [mdpcBoundIntegralSigned, sub_zero, kd, mul_one, one_div, inv_one, one_mul]
    have hfun : (fun s ↦ mdpcDampingFactor 1 1 (fun _ ↦ 1) s * Real.exp s) =
        fun s ↦ Real.exp (-2 * s) := by
      ext s
      rw [hdamp s, ← Real.exp_add]
      congr 1; ring
    rw [hfun]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ -Real.exp (-2 * τ) / 2) (Real.exp (-2 * s)) s := by
      intro s _
      have hd : HasDerivAt (fun τ : ℝ ↦ -2 * τ) (-2) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
      convert (hd.exp.neg.div_const (2 : ℝ)) using 1
      ring
    have hint : IntervalIntegrable (fun s ↦ Real.exp (-2 * s)) volume 0 1 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_zero, Real.exp_zero, mul_one]
    ring
  rw [hB]
  dsimp only [σ_sq]
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one]
  have hpos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hlt1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp4 : Real.exp (-4) = (Real.exp (-2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp4]
  have hmid : Real.exp (-2) < (1 + Real.exp (-2)) / 2 := by linarith
  have hsub : 1 - (1 - Real.exp (-2)) / 2 = (1 + Real.exp (-2)) / 2 := by ring
  rw [hsub]
  have hmul : Real.exp (-2) * Real.exp (-2) <
      Real.exp (-2) * ((1 + Real.exp (-2)) / 2) ^ 2 := by
    have hsq_lt : Real.exp (-2) < ((1 + Real.exp (-2)) / 2) ^ 2 := by
      nlinarith
    exact mul_lt_mul_of_pos_left hsq_lt hpos
  linarith [sq (Real.exp (-2))]

/-! ### 2. Moment-Driven Predictive Control (MdPC) Trigger Algorithm -/

/-- Predicted variance error gap `Δ_σ(t₀, t)` (`\label{eq:chk_bound}`, Eq. (39)). -/
noncomputable def mdpcVarianceGap (σ₀_sq pBar ν α β : ℝ) (kd : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  σ₀_sq * (Real.exp (2 * α * (t - t₀)) *
      (1 + mdpcBoundIntegralSigned pBar ν α (-1) kd t₀ t) ^ 2 -
    Real.exp (-2 * β * (t - t₀)) *
      (1 - mdpcBoundIntegralSigned pBar ν β 1 kd t₀ t) ^ 2)

/-- At `t = t₀`, `mdpcVarianceGap` vanishes identically for arbitrary `t₀`. -/
theorem mdpcVarianceGap_zero (σ₀_sq pBar ν α β : ℝ) (kd : ℝ → ℝ) (t₀ : ℝ) :
    mdpcVarianceGap σ₀_sq pBar ν α β kd t₀ t₀ = 0 := by
  simp [mdpcVarianceGap, mdpcBoundIntegralSigned]

/-- Next adaptive recalibration time `t_{k+1} = inf { t | t_k < t ≤ T ∧ δ_tol < Δ(t_k, t) }`
(Step 2 of Algorithm `\label{alg:MPCsigma}`). -/
noncomputable def mdpcNextTriggerTime (Δ : ℝ → ℝ → ℝ) (T δ_tol t_k : ℝ) : ℝ :=
  sInf {t : ℝ | t_k < t ∧ t ≤ T ∧ δ_tol < Δ t_k t}

/-- Recursive sequence of MdPC recalibration times `t_0 = 0`,
`t_{k+1} = mdpcNextTriggerTime Δ T δ_tol t_k` (Algorithm `\label{alg:MPCsigma}`). -/
noncomputable def mdpcTriggerSeq (Δ : ℝ → ℝ → ℝ) (T δ_tol : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => mdpcNextTriggerTime Δ T δ_tol (mdpcTriggerSeq Δ T δ_tol k)

/-- Initial trigger time `mdpcTriggerSeq Δ T δ_tol 0 = 0`. -/
@[simp] lemma mdpcTriggerSeq_zero (Δ : ℝ → ℝ → ℝ) (T δ_tol : ℝ) :
    mdpcTriggerSeq Δ T δ_tol 0 = 0 := rfl

/-- Step recurrence for `mdpcTriggerSeq`. -/
@[simp] lemma mdpcTriggerSeq_succ (Δ : ℝ → ℝ → ℝ) (T δ_tol : ℝ) (k : ℕ) :
    mdpcTriggerSeq Δ T δ_tol (k + 1) =
      mdpcNextTriggerTime Δ T δ_tol (mdpcTriggerSeq Δ T δ_tol k) := rfl

/-- When the trigger set is nonempty, `t_k ≤ mdpcNextTriggerTime Δ T δ_tol t_k ≤ T`. -/
theorem mdpcNextTriggerTime_ge {Δ : ℝ → ℝ → ℝ} {T δ_tol t_k : ℝ}
    (hne : {t : ℝ | t_k < t ∧ t ≤ T ∧ δ_tol < Δ t_k t}.Nonempty) :
    t_k ≤ mdpcNextTriggerTime Δ T δ_tol t_k ∧ mdpcNextTriggerTime Δ T δ_tol t_k ≤ T := by
  have hbdd : BddBelow {t : ℝ | t_k < t ∧ t ≤ T ∧ δ_tol < Δ t_k t} :=
    ⟨t_k, fun _ ht ↦ ht.1.le⟩
  obtain ⟨t₁, ht₁⟩ := hne
  exact ⟨le_csInf ⟨t₁, ht₁⟩ fun _ ht ↦ ht.1.le, (csInf_le hbdd ht₁).trans ht₁.2.1⟩

/-- Non-Zeno strict forward progression (`t_k < t_{k+1}`): when `Δ t_k` is continuous at
`t_k`, `Δ t_k t_k ≤ 0`, and `0 < δ_tol`, the next trigger time satisfies
`t_k < mdpcNextTriggerTime Δ T δ_tol t_k`. -/
theorem mdpcNextTriggerTime_gt {Δ : ℝ → ℝ → ℝ} {T δ_tol t_k : ℝ}
    (hne : {t : ℝ | t_k < t ∧ t ≤ T ∧ δ_tol < Δ t_k t}.Nonempty)
    (hcont : ContinuousAt (Δ t_k) t_k)
    (hzero : Δ t_k t_k ≤ 0) (hδ : 0 < δ_tol) :
    t_k < mdpcNextTriggerTime Δ T δ_tol t_k := by
  have hlt : Δ t_k t_k < δ_tol := lt_of_le_of_lt hzero hδ
  have hev : ∀ᶠ t in 𝓝 t_k, Δ t_k t < δ_tol := hcont.eventually (gt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hεpos, hε⟩ := hev
  have hle_inf : t_k + ε / 2 ≤ mdpcNextTriggerTime Δ T δ_tol t_k := by
    refine le_csInf hne fun t ht ↦ ?_
    by_contra hnot
    push Not at hnot
    have hdist : dist t t_k < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith
    have hsmall := hε hdist
    linarith [ht.2.2]
  linarith

/-- Finite-step termination of Algorithm `\label{alg:MPCsigma}` on `[0, T]`: if each active
trigger step advances by at least `τ > 0`, then within `⌈T / τ⌉ + 1` steps the trigger set
becomes empty (`t_{k+1} > T` or no exceedance in `(t_k, T]`). -/
theorem mdpcTriggerSeq_terminates {Δ : ℝ → ℝ → ℝ} {T δ_tol τ : ℝ}
    (hτ : 0 < τ)
    (hstep : ∀ t_k : ℝ, {t : ℝ | t_k < t ∧ t ≤ T ∧ δ_tol < Δ t_k t}.Nonempty →
      t_k + τ ≤ mdpcNextTriggerTime Δ T δ_tol t_k) :
    ∃ k ≤ Nat.ceil (T / τ) + 1,
      ¬ {t : ℝ | mdpcTriggerSeq Δ T δ_tol k < t ∧ t ≤ T ∧
        δ_tol < Δ (mdpcTriggerSeq Δ T δ_tol k) t}.Nonempty := by
  by_contra hall
  push Not at hall
  have hmono : ∀ k ≤ Nat.ceil (T / τ) + 1, (k : ℝ) * τ ≤ mdpcTriggerSeq Δ T δ_tol k := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
        have hm : m ≤ Nat.ceil (T / τ) + 1 := Nat.le_of_succ_le hk
        have hne_m := hall m hm
        calc
          ((m + 1 : ℕ) : ℝ) * τ = (m : ℝ) * τ + τ := by push_cast; ring
          _ ≤ mdpcTriggerSeq Δ T δ_tol m + τ := add_le_add_left (ih hm) τ
          _ ≤ mdpcTriggerSeq Δ T δ_tol (m + 1) := hstep _ hne_m
  let K := Nat.ceil (T / τ) + 1
  have hne_K := hall K le_rfl
  have hle_T : mdpcTriggerSeq Δ T δ_tol K ≤ T := by
    have h1 := (mdpcNextTriggerTime_ge hne_K).1
    have h2 := (mdpcNextTriggerTime_ge hne_K).2
    exact le_trans h1 h2
  have hge_K : (K : ℝ) * τ ≤ mdpcTriggerSeq Δ T δ_tol K := hmono K le_rfl
  have hceil : T / τ ≤ (Nat.ceil (T / τ) : ℝ) := Nat.le_ceil (T / τ)
  have hstrict : T < (K : ℝ) * τ := by
    have hmul : T ≤ (Nat.ceil (T / τ) : ℝ) * τ := (div_le_iff₀ hτ).mp hceil
    dsimp only [K]
    push_cast
    linarith
  linarith

end Papers.arxiv_2402_15611
