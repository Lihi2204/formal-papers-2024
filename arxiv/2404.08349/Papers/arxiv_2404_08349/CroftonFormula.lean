/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Bruna, Julià Cufí, Agustí Reventós,
   "On some relations between the Perimeter, the Area and the Visual Angle of a Convex Set",
   arXiv:2404.08349v1, https://arxiv.org/abs/2404.08349v1, DOI:
   https://doi.org/10.1515/advgeom-2024-0036. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08349.Defs
public import Papers.arxiv_2404_08349.VisualAngle

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2404_08349.FourierIsoptic

/-!
# Crofton's Formula and Exterior Change of Variables

This module proves the derivative identity `F'(α) = -∫₀²π r₁(φ, α) r₂(φ, α) / sin α dφ` for the
`α`-isoptic enclosed area, the Jacobian change-of-variables formula for exterior planar integrals
of functions of the visual angle, and the classical Crofton formula (Section 2 of
Bruna–Cufí–Reventós).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Geometry MeasureTheory Set
open scoped ENNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2404_08349

/-! ### 1. Derivative of the Isoptic Area -/

private theorem hasDerivAt_h (γ : SupportConvexCurve) (φ : ℝ) :
    HasDerivAt γ.h (deriv γ.h φ) φ :=
  ((γ.contDiff_h.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable
    one_ne_zero φ).hasDerivAt

private theorem hasDerivAt_deriv_h (γ : SupportConvexCurve) (φ : ℝ) :
    HasDerivAt (deriv γ.h) (deriv (deriv γ.h) φ) φ :=
  (((contDiff_succ_iff_deriv (n := 1)).mp γ.contDiff_h).2.2.differentiable
    one_ne_zero φ).hasDerivAt

private theorem continuous_deriv_deriv_h (γ : SupportConvexCurve) :
    Continuous (deriv (deriv γ.h)) :=
  (contDiff_one_iff_deriv.mp ((contDiff_succ_iff_deriv (n := 1)).mp γ.contDiff_h).2.2).2

private theorem continuous_rayLen_prod (γ : SupportConvexCurve) {α : ℝ} :
    Continuous (fun φ ↦ rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α) := by
  have := γ.continuous_h; have := γ.continuous_deriv_h
  simp_rw [rayLen1_def, rayLen2_def]; fun_prop

private theorem continuousOn_rayLen_prod (γ : SupportConvexCurve) :
    ContinuousOn (fun p : ℝ × ℝ ↦ rayLen1 γ p.1 p.2 * rayLen2 γ p.1 p.2 / Real.sin p.2)
      (Set.univ ×ˢ Set.Ioo 0 Real.pi) := by
  have := γ.continuous_h; have := γ.continuous_deriv_h
  simp_rw [rayLen1_def, rayLen2_def]
  fun_prop (disch := exact fun p hp ↦ (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne')

/-- Derivative of the `α`-isoptic enclosed area `F(α)` for `α ∈ (0, π)`:
`F'(α) = -∫₀²π (r₁(φ, α) r₂(φ, α) / sin α) dφ`. -/
theorem hasDerivAt_isotopicArea (γ : SupportConvexCurve) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt (isotopicArea γ)
      (-(∫ φ in (0 : ℝ)..(2 * Real.pi), rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α)) α := by
  let K : ℝ → ℝ → ℝ := fun β φ ↦
    γ.h φ ^ 2 + γ.h (φ + Real.pi - β) ^ 2 +
      2 * γ.h φ * γ.h (φ + Real.pi - β) * Real.cos β +
      (γ.h φ * deriv γ.h (φ + Real.pi - β) - deriv γ.h φ * γ.h (φ + Real.pi - β)) * Real.sin β
  let K' : ℝ → ℝ → ℝ := fun β φ ↦
    -2 * γ.h (φ + Real.pi - β) * deriv γ.h (φ + Real.pi - β) -
      2 * γ.h φ * deriv γ.h (φ + Real.pi - β) * Real.cos β -
      2 * γ.h φ * γ.h (φ + Real.pi - β) * Real.sin β +
      (-γ.h φ * deriv (deriv γ.h) (φ + Real.pi - β) +
        deriv γ.h φ * deriv γ.h (φ + Real.pi - β)) * Real.sin β +
      (γ.h φ * deriv γ.h (φ + Real.pi - β) -
        deriv γ.h φ * γ.h (φ + Real.pi - β)) * Real.cos β
  have hK_deriv : ∀ β φ, HasDerivAt (fun b ↦ K b φ) (K' β φ) β := fun β φ ↦ by
    have hsh : HasDerivAt (fun b ↦ φ + Real.pi - b) (-1) β :=
      ((hasDerivAt_const β (φ + Real.pi)).fun_sub (hasDerivAt_id β)).congr_deriv (zero_sub 1)
    have hp1 : HasDerivAt (fun b ↦ γ.h (φ + Real.pi - b)) (-deriv γ.h (φ + Real.pi - β)) β := by
      have hc : HasDerivAt (fun b ↦ γ.h (φ + Real.pi - b))
          (deriv γ.h (φ + Real.pi - β) * (-1)) β :=
        (hasDerivAt_h γ (φ + Real.pi - β)).comp β hsh
      exact hc.congr_deriv (by ring)
    have hp1' : HasDerivAt (fun b ↦ deriv γ.h (φ + Real.pi - b))
        (-deriv (deriv γ.h) (φ + Real.pi - β)) β := by
      have hc : HasDerivAt (fun b ↦ deriv γ.h (φ + Real.pi - b))
          (deriv (deriv γ.h) (φ + Real.pi - β) * (-1)) β :=
        (hasDerivAt_deriv_h γ (φ + Real.pi - β)).comp β hsh
      exact hc.congr_deriv (by ring)
    have h1 := (hp1.fun_pow 2).const_add (γ.h φ ^ 2)
    have h2 := (hp1.const_mul (2 * γ.h φ)).fun_mul (Real.hasDerivAt_cos β)
    have h3 := ((hp1'.const_mul (γ.h φ)).fun_sub
      (hp1.const_mul (deriv γ.h φ))).fun_mul (Real.hasDerivAt_sin β)
    exact ((h1.fun_add h2).fun_add h3).congr_deriv (by dsimp only [K']; ring)
  have hK'_cont : Continuous (fun p : ℝ × ℝ ↦ K' p.1 p.2) := by
    have := γ.continuous_h
    have := γ.continuous_deriv_h
    have := continuous_deriv_deriv_h γ
    dsimp only [K']; fun_prop
  have hK_cont : ∀ β, Continuous (K β) := fun β ↦ by
    have := γ.continuous_h
    have := γ.continuous_deriv_h
    dsimp only [K]; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.Icc (α - 1) (α + 1) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) hK'_cont.continuousOn
  have hG : HasDerivAt (fun β ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), K β φ)
      (∫ φ in (0 : ℝ)..(2 * Real.pi), K' α φ) α :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds α zero_lt_one)
      (Filter.Eventually.of_forall fun β ↦ (hK_cont β).aestronglyMeasurable)
      ((hK_cont α).intervalIntegrable _ _)
      (hK'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ hφ β hβ ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hβ
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hφ
        exact hM (β, φ) ⟨⟨by linarith, by linarith⟩, ⟨hφ.1.le, hφ.2⟩⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun φ _ β _ ↦ hK_deriv β φ)).2
  have hsin : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
  have hpref : HasDerivAt (fun β ↦ 1 / (2 * Real.sin β ^ 2))
      (-(Real.cos α / Real.sin α ^ 3)) α := by
    have hd : HasDerivAt (fun β ↦ 2 * Real.sin β ^ 2) (4 * Real.sin α * Real.cos α) α :=
      (((Real.hasDerivAt_sin α).fun_pow 2).const_mul 2).congr_deriv (by ring)
    have hinv := hd.fun_inv (by positivity : 2 * Real.sin α ^ 2 ≠ 0)
    exact (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun β ↦ by
      rw [one_div])).congr_deriv (by field_simp [hsin]; ring)
  have hev : isotopicArea γ =ᶠ[𝓝 α]
      fun β ↦ (1 / (2 * Real.sin β ^ 2)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), K β φ := by
    filter_upwards [isOpen_Ioo.mem_nhds hα] with β _hβ
    exact isotopicArea_eq_integral γ β
  refine ((hpref.fun_mul hG).congr_of_eventuallyEq hev).congr_deriv ?_
  have hK_int : IntervalIntegrable (K α) volume 0 (2 * Real.pi) :=
    (hK_cont α).intervalIntegrable _ _
  have hK'_int : IntervalIntegrable (K' α) volume 0 (2 * Real.pi) :=
    (hK'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hr_neg : IntervalIntegrable (fun φ ↦ -(rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α))
      volume 0 (2 * Real.pi) := ((continuous_rayLen_prod γ).neg).intervalIntegrable _ _
  have hneg_r : -(∫ φ in (0 : ℝ)..(2 * Real.pi), rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), -(rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α) := by
    rw [show -(∫ φ in (0 : ℝ)..(2 * Real.pi), rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α) =
        (-1 : ℝ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α
        by ring, ← intervalIntegral.integral_const_mul]
    congr 1; ext φ; ring
  rw [hneg_r, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hK_int.const_mul _) (hK'_int.const_mul _)]
  suffices hzero : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ((-(Real.cos α / Real.sin α ^ 3) * K α φ + 1 / (2 * Real.sin α ^ 2) * K' α φ) -
        (-(rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α))) = 0 by
    rw [intervalIntegral.integral_sub ((hK_int.const_mul _).add (hK'_int.const_mul _)) hr_neg]
      at hzero
    linarith
  let W : ℝ → ℝ := fun φ ↦
    -(Real.cos α / (2 * Real.sin α ^ 2)) * (γ.h φ * γ.h (φ + Real.pi - α)) -
      (1 / (2 * Real.sin α ^ 2)) * (γ.h φ ^ 2) -
      (1 / (2 * Real.sin α)) * (γ.h φ * deriv γ.h (φ + Real.pi - α))
  have halg : ∀ (h0 h1 d0 d1 dd1 s c : ℝ), s ≠ 0 → c ^ 2 + s ^ 2 = 1 →
      -(c / (2 * s ^ 2)) * (d0 * h1 + h0 * d1) -
        (1 / (2 * s ^ 2)) * (2 * h0 ^ (2 - 1) * d0) -
        (1 / (2 * s)) * (d0 * d1 + h0 * dd1) =
      -(c / s ^ 3) * (h0 ^ 2 + h1 ^ 2 + 2 * h0 * h1 * c + (h0 * d1 - d0 * h1) * s) +
        1 / (2 * s ^ 2) * (-2 * h1 * d1 - 2 * h0 * d1 * c - 2 * h0 * h1 * s +
          (-h0 * dd1 + d0 * d1) * s + (h0 * d1 - d0 * h1) * c) -
        -(((h1 + h0 * c - d0 * s) / s) * ((h0 + h1 * c + d1 * s) / s) / s) := by
    intro h0 h1 d0 d1 dd1 s c hs hsc
    field_simp [hs]
    linear_combination 2 * h0 * h1 * hsc
  have hW_deriv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt W ((-(Real.cos α / Real.sin α ^ 3) * K α φ +
        1 / (2 * Real.sin α ^ 2) * K' α φ) -
        (-(rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α))) φ := fun φ _ ↦ by
    have hsh : HasDerivAt (fun ψ ↦ ψ + Real.pi - α) 1 φ :=
      (((hasDerivAt_id φ).add_const Real.pi).sub_const α)
    have hp0 := hasDerivAt_h γ φ
    have hp1 : HasDerivAt (fun ψ ↦ γ.h (ψ + Real.pi - α)) (deriv γ.h (φ + Real.pi - α)) φ := by
      have hc := (hasDerivAt_h γ (φ + Real.pi - α)).comp φ hsh
      exact hc.congr_deriv (mul_one _)
    have hp1' : HasDerivAt (fun ψ ↦ deriv γ.h (ψ + Real.pi - α))
        (deriv (deriv γ.h) (φ + Real.pi - α)) φ := by
      have hc := (hasDerivAt_deriv_h γ (φ + Real.pi - α)).comp φ hsh
      exact hc.congr_deriv (mul_one _)
    refine ((((hp0.fun_mul hp1).const_mul (-(Real.cos α / (2 * Real.sin α ^ 2)))).fun_sub
      ((hp0.fun_pow 2).const_mul (1 / (2 * Real.sin α ^ 2)))).fun_sub
      ((hp0.fun_mul hp1').const_mul (1 / (2 * Real.sin α)))).congr_deriv ?_
    simp only [K, K', rayLen1_def, rayLen2_def, Nat.cast_ofNat]
    exact halg (γ.h φ) (γ.h (φ + Real.pi - α)) (deriv γ.h φ) (deriv γ.h (φ + Real.pi - α))
      (deriv (deriv γ.h) (φ + Real.pi - α)) (Real.sin α) (Real.cos α) hsin
      (Real.cos_sq_add_sin_sq α)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv
    (((hK_int.const_mul _).add (hK'_int.const_mul _)).sub hr_neg)]
  have hp_per : γ.h (2 * Real.pi) = γ.h 0 := by simpa using γ.periodic_h 0
  have hps_per : γ.h (2 * Real.pi + Real.pi - α) = γ.h (0 + Real.pi - α) := by
    rw [show 2 * Real.pi + Real.pi - α = (0 + Real.pi - α) + 2 * Real.pi by ring, γ.periodic_h]
  have hdps_per : deriv γ.h (2 * Real.pi + Real.pi - α) = deriv γ.h (0 + Real.pi - α) := by
    rw [show 2 * Real.pi + Real.pi - α = (0 + Real.pi - α) + 2 * Real.pi by ring,
      γ.periodic_deriv_h]
  simp only [W, hp_per, hps_per, hdps_per, sub_self]

/-! ### 2. Jacobian Determinant and Exterior Change-of-Variables Formula -/

private def isoMap (γ : SupportConvexCurve) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  isotopicPoint γ (q.ofLp 0) (q.ofLp 1)

private theorem differentiableAt_isoMap (γ : SupportConvexCurve)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q.ofLp 1 ∈ Set.Ioo 0 Real.pi) :
    DifferentiableAt ℝ (isoMap γ) q := by
  have hp0 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.differentiableAt
  have hp1 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.differentiableAt
  have hinv : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.sin (x.ofLp 1))⁻¹) q :=
    hp1.sin.inv (Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2).ne'
  have hh0 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ γ.h (x.ofLp 0)) q :=
    (hasDerivAt_h γ (q.ofLp 0)).differentiableAt.comp q hp0
  have hh1 : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ γ.h (x.ofLp 0 + Real.pi - x.ofLp 1)) q :=
    (hasDerivAt_h γ _).differentiableAt.comp q ((hp0.add (differentiableAt_const _)).sub hp1)
  have hpi : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (isoMap γ x).ofLp) q := by
    rw [differentiableAt_pi]
    intro i; fin_cases i
    · change DifferentiableAt ℝ (fun x ↦ (isotopicPoint γ (x.ofLp 0) (x.ofLp 1)).ofLp 0) q
      simp_rw [isotopicPoint_ofLp_zero]
      exact hinv.fun_neg.fun_mul ((hh0.fun_mul (hp0.fun_sub hp1).sin).fun_add
        (hh1.fun_mul hp0.sin))
    · change DifferentiableAt ℝ (fun x ↦ (isotopicPoint γ (x.ofLp 0) (x.ofLp 1)).ofLp 1) q
      simp_rw [isotopicPoint_ofLp_one]
      exact hinv.fun_mul ((hh0.fun_mul (hp0.fun_sub hp1).cos).fun_add (hh1.fun_mul hp0.cos))
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.differentiableAt.comp q hpi

private theorem hasDerivAt_unitOuterNormal (ψ : ℝ) :
    HasDerivAt unitOuterNormal (unitTangent ψ) ψ := by
  have hpi : HasDerivAt (fun φ ↦ (unitOuterNormal φ).ofLp) (unitTangent ψ).ofLp ψ := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · change HasDerivAt (fun φ ↦ (unitOuterNormal φ).ofLp 0) ((unitTangent ψ).ofLp 0) ψ
      simp_rw [unitOuterNormal_ofLp_zero, unitTangent_ofLp_zero]
      exact Real.hasDerivAt_cos ψ
    · change HasDerivAt (fun φ ↦ (unitOuterNormal φ).ofLp 1) ((unitTangent ψ).ofLp 1) ψ
      simp_rw [unitOuterNormal_ofLp_one, unitTangent_ofLp_one]
      exact Real.hasDerivAt_sin ψ
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt ψ hpi

private theorem det_fderiv_isoMap (γ : SupportConvexCurve)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q.ofLp 1 ∈ Set.Ioo 0 Real.pi) :
    (fderiv ℝ (isoMap γ) q).det =
      rayLen1 γ (q.ofLp 0) (q.ofLp 1) * rayLen2 γ (q.ofLp 0) (q.ofLp 1) / Real.sin (q.ofLp 1) := by
  set φ := q.ofLp 0
  set α := q.ofLp 1
  set L := fderiv ℝ (isoMap γ) q
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hL : HasFDerivAt (isoMap γ) L q := (differentiableAt_isoMap γ hq).hasFDerivAt
  have hq0 : ∀ t : ℝ, q + (t - φ) • b 0 = WithLp.toLp 2 ![t, α] := fun t ↦ by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply, φ, α]
  have hq1 : ∀ s : ℝ, q + (s - α) • b 1 = WithLp.toLp 2 ![φ, s] := fun s ↦ by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply, φ, α]
  have hdv0 : HasDerivAt (fun t ↦ isotopicPoint γ t α) (L (b 0)) φ := by
    have hl : HasDerivAt (fun t : ℝ ↦ q + (t - φ) • b 0) (b 0) φ :=
      ((((hasDerivAt_id φ).sub_const φ).smul_const (b 0)).const_add q).congr_deriv (one_smul _ _)
    have hL0 : HasFDerivAt (isoMap γ) L (q + (φ - φ) • b 0) := by simpa using hL
    exact (hL0.comp_hasDerivAt φ hl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [Function.comp_apply, isoMap]; rw [hq0 t]; rfl)
  have hdv1 : HasDerivAt (fun s ↦ isotopicPoint γ φ s) (L (b 1)) α := by
    have hl : HasDerivAt (fun s : ℝ ↦ q + (s - α) • b 1) (b 1) α :=
      ((((hasDerivAt_id α).sub_const α).smul_const (b 1)).const_add q).congr_deriv (one_smul _ _)
    have hL1 : HasFDerivAt (isoMap γ) L (q + (α - α) • b 1) := by simpa using hL
    exact (hL1.comp_hasDerivAt α hl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_apply, isoMap]; rw [hq1 s]; rfl)
  have hp_t1 : ⟪isotopicPoint γ φ α, unitTangent φ⟫ = deriv γ.h φ + rayLen1 γ φ α := by
    rw [isotopicPoint_eq_point_add_rayLen1 γ hq φ, SupportConvexCurve.point_apply,
      inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_unitOuterNormal_unitTangent, real_inner_self_eq_norm_sq, norm_unitTangent,
      conj_trivial, conj_trivial, conj_trivial]; ring
  have hp_t2 : ⟪isotopicPoint γ φ α, unitTangent (φ + Real.pi - α)⟫ =
      deriv γ.h (φ + Real.pi - α) - rayLen2 γ φ α := by
    rw [isotopicPoint_eq_point_sub_rayLen2 γ hq φ, SupportConvexCurve.point_apply,
      inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_unitOuterNormal_unitTangent, real_inner_self_eq_norm_sq, norm_unitTangent,
      conj_trivial, conj_trivial, conj_trivial]; ring
  have h00 : ⟪L (b 0), unitOuterNormal φ⟫ = -rayLen1 γ φ α := by
    have h1 := hdv0.inner ℝ (hasDerivAt_unitOuterNormal φ)
    have h2 := (hasDerivAt_h γ φ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
      inner_isotopicPoint_unitOuterNormal γ hq t)
    linarith [h1.unique h2, hp_t1]
  have h01 : ⟪L (b 1), unitOuterNormal φ⟫ = 0 := by
    have h1 := hdv1.inner ℝ (hasDerivAt_const α (unitOuterNormal φ))
    have h2 := (hasDerivAt_const α (γ.h φ)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hq] with s hs
      exact inner_isotopicPoint_unitOuterNormal γ hs φ)
    have hu := h1.unique h2; simp only [inner_zero_right, zero_add] at hu; exact hu
  have h10 : ⟪L (b 0), unitOuterNormal (φ + Real.pi - α)⟫ = rayLen2 γ φ α := by
    have hsh : HasDerivAt (fun t ↦ t + Real.pi - α) 1 φ :=
      ((hasDerivAt_id φ).add_const Real.pi).sub_const α
    have hu := (hasDerivAt_unitOuterNormal (φ + Real.pi - α)).scomp φ hsh; rw [one_smul] at hu
    have h1 := hdv0.inner ℝ hu
    have hc := (hasDerivAt_h γ (φ + Real.pi - α)).comp φ hsh
    have h2 : HasDerivAt (fun t ↦ ⟪isotopicPoint γ t α, unitOuterNormal (t + Real.pi - α)⟫)
        (deriv γ.h (φ + Real.pi - α)) φ :=
      (hc.congr_deriv (mul_one _)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
        inner_isotopicPoint_unitOuterNormal_shift γ hq t)
    have hu2 := h1.unique h2; dsimp only [Function.comp_apply] at hu2; linarith [hu2, hp_t2]
  have h11 : ⟪L (b 1), unitOuterNormal (φ + Real.pi - α)⟫ = -rayLen2 γ φ α := by
    have hsh : HasDerivAt (fun s ↦ φ + Real.pi - s) (-1) α :=
      ((hasDerivAt_const α (φ + Real.pi)).fun_sub (hasDerivAt_id α)).congr_deriv (zero_sub 1)
    have hu := (hasDerivAt_unitOuterNormal (φ + Real.pi - α)).scomp α hsh; rw [neg_one_smul] at hu
    have h1 := hdv1.inner ℝ hu
    have hc := (hasDerivAt_h γ (φ + Real.pi - α)).comp α hsh
    have h2 : HasDerivAt (fun s ↦ ⟪isotopicPoint γ φ s, unitOuterNormal (φ + Real.pi - s)⟫)
        (-deriv γ.h (φ + Real.pi - α)) α :=
      (hc.congr_deriv (by ring)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hq] with s hs
        exact inner_isotopicPoint_unitOuterNormal_shift γ hs φ)
    have hu2 := h1.unique h2
    dsimp only [Function.comp_apply] at hu2
    rw [inner_neg_right] at hu2
    linarith [hu2, hp_t2]
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of
    ![![(unitOuterNormal φ).ofLp 0, (unitOuterNormal φ).ofLp 1],
      ![(unitOuterNormal (φ + Real.pi - α)).ofLp 0, (unitOuterNormal (φ + Real.pi - α)).ofLp 1]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap
  have hdetM : L.det = M.det := (LinearMap.det_toMatrix b.toBasis L.toLinearMap).symm
  have hM : ∀ i j : Fin 2, M i j = (L (b j)).ofLp i := fun i j ↦ by
    simp [M, LinearMap.toMatrix_apply, b]
  have hUM : U * M =
      Matrix.of ![![-rayLen1 γ φ α, 0], ![rayLen2 γ φ α, -rayLen2 γ φ α]] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change U 0 0 * M 0 0 + U 0 1 * M 1 0 = -rayLen1 γ φ α
      rw [hM, hM, ← h00]; simp [U, inner_finTwo]; ring
    · change U 0 0 * M 0 1 + U 0 1 * M 1 1 = 0
      rw [hM, hM, ← h01]; simp [U, inner_finTwo]; ring
    · change U 1 0 * M 0 0 + U 1 1 * M 1 0 = rayLen2 γ φ α
      rw [hM, hM, ← h10]; simp [U, inner_finTwo]; ring
    · change U 1 0 * M 0 1 + U 1 1 * M 1 1 = -rayLen2 γ φ α
      rw [hM, hM, ← h11]; simp [U, inner_finTwo]; ring
  have hdetU : U.det = Real.sin α := by
    rw [Matrix.det_fin_two]
    simp only [U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      unitOuterNormal_ofLp_zero, unitOuterNormal_ofLp_one]
    rw [show φ + Real.pi - α = (φ - α) + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]
    have hsub : Real.sin φ * Real.cos (φ - α) - Real.cos φ * Real.sin (φ - α) = Real.sin α := by
      rw [← Real.sin_sub]; congr 1; ring
    linarith
  have hprod : U.det * M.det = rayLen1 γ φ α * rayLen2 γ φ α := by
    rw [← Matrix.det_mul, hUM, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hdetM]
  exact eq_div_of_mul_eq (Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2).ne'
    (by rw [mul_comm, ← hdetU, hprod])

/-- Change-of-variables formula expressing exterior planar integrals of functions of the visual
angle as a one-dimensional integral against `-deriv (isotopicArea γ)`. -/
theorem integral_compl_body_eq_integral_deriv_isotopicArea (γ : SupportConvexCurve)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 Real.pi)))
    (hf_int : IntervalIntegrable (fun α ↦ f α * (-deriv (isotopicArea γ) α))
      volume 0 Real.pi) :
    ∫ P in (γ.body)ᶜ, f (visualAngle γ P) =
      ∫ α in (0 : ℝ)..Real.pi, f α * (-deriv (isotopicArea γ) α) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have he_app : ∀ q : EuclideanSpace ℝ (Fin 2), e q = (q.ofLp 0, q.ofLp 1) := fun _ ↦ rfl
  let T : Set (ℝ × ℝ) := Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi
  let S : Set (EuclideanSpace ℝ (Fin 2)) := e ⁻¹' T
  have hS_meas : MeasurableSet S := e.measurable (measurableSet_Ico.prod measurableSet_Ioo)
  have hbij := isotopicPoint_bijOn γ
  have himg : isoMap γ '' S = (γ.body)ᶜ := by
    ext P; simp only [Set.mem_image, S, Set.mem_preimage, isoMap, he_app]
    exact ⟨fun ⟨q, hq, hP⟩ ↦ hP ▸ hbij.mapsTo hq, fun hP ↦ by
      obtain ⟨⟨φ, α⟩, hm, hEq⟩ := hbij.surjOn hP; exact ⟨WithLp.toLp 2 ![φ, α], hm, hEq⟩⟩
  have hinj : Set.InjOn (isoMap γ) S := fun q₁ h1 q₂ h2 hEq ↦
    e.injective (hbij.injOn h1 h2 hEq)
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas
    (fun q hq ↦ (differentiableAt_isoMap γ hq.2).hasFDerivAt.hasFDerivWithinAt) hinj]
  let G : ℝ × ℝ → ℝ := fun p ↦ (rayLen1 γ p.1 p.2 * rayLen2 γ p.1 p.2 / Real.sin p.2) * f p.2
  have hcongr : ∫ q in S, |(fderiv ℝ (isoMap γ) q).det| • f (visualAngle γ (isoMap γ q)) =
      ∫ q in S, G (e q) := setIntegral_congr_fun hS_meas fun q hq ↦ by
    have hα : q.ofLp 1 ∈ Set.Ioo 0 Real.pi := hq.2
    have hpos : 0 < rayLen1 γ (q.ofLp 0) (q.ofLp 1) * rayLen2 γ (q.ofLp 0) (q.ofLp 1) /
        Real.sin (q.ofLp 1) := div_pos (mul_pos (rayLen1_pos γ hα _) (rayLen2_pos γ hα _))
      (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)
    rw [det_fderiv_isoMap γ hα, abs_of_pos hpos, smul_eq_mul, isoMap,
      visualAngle_isotopicPoint γ hα]; rfl
  rw [hcongr, he_mp.setIntegral_preimage_emb e.measurableEmbedding G T]
  have hderiv_eq : ∀ α ∈ Set.Ioo 0 Real.pi, -deriv (isotopicArea γ) α =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α := fun α hα ↦ by
    rw [(hasDerivAt_isotopicArea γ hα).deriv, neg_neg]
  have hG_int : Integrable G
      ((volume.restrict (Set.Ico 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioo 0 Real.pi))) := by
    have hJ_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ rayLen1 γ p.1 p.2 * rayLen2 γ p.1 p.2 / Real.sin p.2) T :=
      (continuousOn_rayLen_prod γ).mono (Set.prod_mono (Set.subset_univ _) Subset.rfl)
    have hJ_m : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ rayLen1 γ p.1 p.2 * rayLen2 γ p.1 p.2 / Real.sin p.2)
        ((volume.restrict (Set.Ico 0 (2 * Real.pi))).prod
          (volume.restrict (Set.Ioo 0 Real.pi))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hJ_cont.aestronglyMeasurable (measurableSet_Ico.prod measurableSet_Ioo)
    have hG_m : AEStronglyMeasurable G
        ((volume.restrict (Set.Ico 0 (2 * Real.pi))).prod
          (volume.restrict (Set.Ioo 0 Real.pi))) := hJ_m.mul hf_meas.comp_snd
    rw [integrable_prod_iff' hG_m]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with α _
      have hc : Continuous fun φ ↦ G (φ, α) :=
        (continuous_rayLen_prod γ).mul (continuous_const : Continuous fun _ : ℝ ↦ f α)
      exact hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    · have hnorm_int : Integrable (fun α ↦ ‖f α * (-deriv (isotopicArea γ) α)‖)
          (volume.restrict (Set.Ioo 0 Real.pi)) := by
        have h1 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hf_int).norm
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact h1
      refine hnorm_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
      have hpos : ∀ φ, 0 ≤ rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α := fun φ ↦
        (div_pos (mul_pos (rayLen1_pos γ hα φ) (rayLen2_pos γ hα φ))
          (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)).le
      have hinner : ∫ φ in Set.Ico 0 (2 * Real.pi), ‖G (φ, α)‖ =
          |f α| * ∫ φ in (0 : ℝ)..(2 * Real.pi), rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α := by
        rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
          show (fun φ ↦ ‖G (φ, α)‖) =
            fun φ ↦ |f α| * (rayLen1 γ φ α * rayLen2 γ φ α / Real.sin α) from funext fun φ ↦ by
              simp only [G, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos φ), mul_comm],
          intervalIntegral.integral_const_mul]
      have hd_nn : 0 ≤ -deriv (isotopicArea γ) α := by
        rw [hderiv_eq α hα]
        exact intervalIntegral.integral_nonneg (by positivity) fun φ _ ↦ hpos φ
      rw [hinner, ← hderiv_eq α hα, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_nn]
  have hprod_eq : ∫ p in T, G p =
      ∫ α in Set.Ioo 0 Real.pi, ∫ φ in Set.Ico 0 (2 * Real.pi), G (φ, α) := by
    have hvol : (volume : Measure (ℝ × ℝ)).restrict T =
        (volume.restrict (Set.Ico 0 (2 * Real.pi))).prod (volume.restrict (Set.Ioo 0 Real.pi)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hvol, MeasureTheory.integral_prod_symm G hG_int]
  rw [hprod_eq, intervalIntegral.integral_of_le Real.pi_pos.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  dsimp only [G]
  rw [intervalIntegral.integral_mul_const, ← hderiv_eq α hα, mul_comm]

/-! ### 3. Classical Crofton Formula -/

private theorem sin_le_and_sub_sin_le {α : ℝ} (h0 : 0 ≤ α) :
    0 ≤ α - Real.sin α ∧ α - Real.sin α ≤ α ^ 3 / 6 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht ↦ sub_nonneg.mpr (Real.sin_le ht)
  have hcos : ∀ t : ℝ, 0 ≤ t → 1 - Real.cos t ≤ t ^ 2 / 2 := fun t ht ↦ by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u ↦ u ^ 2 / 2 - (1 - Real.cos u))
        (x - Real.sin x) x := fun x _ ↦
      ((((hasDerivAt_id x).fun_pow 2).div_const 2).fun_sub
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x))).congr_deriv
        (by dsimp only [id_eq]; ring)
    have hnn := intervalIntegral.integral_nonneg (μ := volume) ht (fun x hx ↦ h1 x hx.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.sub Real.continuous_sin).intervalIntegrable 0 t)] at hnn
    simp only [zero_pow two_ne_zero, zero_div, Real.cos_zero, sub_self, sub_zero] at hnn; linarith
  refine ⟨h1 α h0, ?_⟩
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) α, HasDerivAt (fun u ↦ u ^ 3 / 6 - (u - Real.sin u))
      (x ^ 2 / 2 - (1 - Real.cos x)) x := fun x _ ↦
    ((((hasDerivAt_id x).fun_pow 3).div_const 6).fun_sub
      ((hasDerivAt_id x).fun_sub (Real.hasDerivAt_sin x))).congr_deriv
      (by dsimp only [id_eq]; ring)
  have hnn := intervalIntegral.integral_nonneg (μ := volume) h0
    (fun x hx ↦ sub_nonneg.mpr (hcos x hx.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((((continuous_id.pow 2).div_const 2).sub
      (continuous_const.sub Real.continuous_cos)).intervalIntegrable 0 α)] at hnn
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.sin_zero, sub_self, sub_zero] at hnn
  linarith

private theorem sum_odd_eq (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((2 * j + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_even_eq (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((2 * (j + 1) : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem abs_sum_nat_cos_le {n : ℕ} (c : ℕ → ℕ) (α : ℝ) :
    |∑ j ∈ Finset.range n, ((c j : ℕ) : ℝ) * Real.cos (((c j : ℕ) : ℝ) * α)| ≤
      ∑ j ∈ Finset.range n, ((c j : ℕ) : ℝ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_cos_le_one _))

private def hurwitzReg (k : ℕ) (α : ℝ) : ℝ :=
  if k % 2 = 0 then
    (1 - Real.cos α)⁻¹ +
      2 * ∑ j ∈ Finset.range (k / 2),
        ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * α)
  else
    -2 * ∑ j ∈ Finset.range ((k - 1) / 2),
      ((2 * (j + 1) : ℕ) : ℝ) * Real.cos (((2 * (j + 1) : ℕ) : ℝ) * α)

private theorem hurwitzReg_eq_div_sin_sq {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hsin : Real.sin α ≠ 0) :
    hurwitzReg k α = hurwitzG k α / Real.sin α ^ 2 := by
  dsimp only [hurwitzReg]; split_ifs with hev
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * (m + 1) := ⟨k / 2 - 1, by omega⟩
    rw [show 2 * (m + 1) / 2 = m + 1 by omega, hurwitzG_div_sin_sq_even m hsin]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 3 := ⟨(k - 3) / 2, by omega⟩
    rw [show (2 * m + 3 - 1) / 2 = m + 1 by omega, hurwitzG_div_sin_sq_odd m hsin]

private theorem hurwitzReg_at_pi {k : ℕ} (hk : 2 ≤ k) :
    hurwitzReg k Real.pi = -(((k : ℝ) ^ 2 - 1) / 2) := by
  dsimp only [hurwitzReg]; split_ifs with hev
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * (m + 1) := ⟨k / 2 - 1, by omega⟩
    rw [show 2 * (m + 1) / 2 = m + 1 by omega, Real.cos_pi]
    have hsum : ∑ j ∈ Finset.range (m + 1),
        ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * Real.pi) =
        -(((m + 1 : ℕ) : ℝ) ^ 2) := by
      have hterm : ∀ j, ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * Real.pi) =
          -((2 * j + 1 : ℕ) : ℝ) := fun j ↦ by
        rw [Real.cos_nat_mul_pi (2 * j + 1), pow_succ, pow_mul, neg_one_sq, one_pow]; ring
      simp_rw [hterm, Finset.sum_neg_distrib, sum_odd_eq]
    rw [hsum]; push_cast; ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 3 := ⟨(k - 3) / 2, by omega⟩
    rw [show (2 * m + 3 - 1) / 2 = m + 1 by omega]
    have hsum : ∑ j ∈ Finset.range (m + 1),
        ((2 * (j + 1) : ℕ) : ℝ) * Real.cos (((2 * (j + 1) : ℕ) : ℝ) * Real.pi) =
        ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
      have hterm : ∀ j, ((2 * (j + 1) : ℕ) : ℝ) * Real.cos (((2 * (j + 1) : ℕ) : ℝ) * Real.pi) =
          ((2 * (j + 1) : ℕ) : ℝ) := fun j ↦ by
        rw [Real.cos_nat_mul_pi (2 * (j + 1)), pow_mul, neg_one_sq, one_pow, mul_one]
      simp_rw [hterm, sum_even_eq]
    rw [hsum]; push_cast; ring

private theorem abs_hurwitzReg_le {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα : α ∈ Set.Icc (Real.pi / 2) Real.pi) : |hurwitzReg k α| ≤ (k : ℝ) ^ 2 := by
  dsimp only [hurwitzReg]; split_ifs with hev
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * (m + 1) := ⟨k / 2 - 1, by omega⟩
    rw [show 2 * (m + 1) / 2 = m + 1 by omega]
    have hcos : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hα.1
      (by linarith [hα.2, Real.pi_pos])
    have hinv : |(1 - Real.cos α)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_le_one_of_one_le₀ (by linarith)
    have hsum := (abs_sum_nat_cos_le (n := m + 1) (fun j ↦ 2 * j + 1) α).trans_eq (sum_odd_eq m)
    have htri := abs_add_le (1 - Real.cos α)⁻¹ (2 * ∑ j ∈ Finset.range (m + 1),
      ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * α))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    have hnat : 1 + 2 * ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * (m + 1) : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 3 := ⟨(k - 3) / 2, by omega⟩
    rw [show (2 * m + 3 - 1) / 2 = m + 1 by omega, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum := (abs_sum_nat_cos_le (n := m + 1) (fun j ↦ 2 * (j + 1)) α).trans_eq (sum_even_eq m)
    have hnat : 2 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) ≤ ((2 * m + 3 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith

private theorem summable_sq_mul_fourierAmpSq (γ : SupportConvexCurve) :
    Summable (fun k : ℕ ↦ Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * fourierAmpSq γ (k + 2)) :=
  ((hasSum_integral_deriv_h_sq γ).summable).comp_injective (fun _ _ h ↦ by omega)

private theorem tendsto_isotopicArea_pi (γ : SupportConvexCurve) :
    Tendsto (isotopicArea γ) (nhdsWithin Real.pi (Set.Iio Real.pi)) (𝓝 γ.area) := by
  let F_tail : ℕ → ℝ → ℝ := fun k α ↦ Real.pi * hurwitzReg (k + 2) α * fourierAmpSq γ (k + 2)
  have hcont_k : ∀ k, ContinuousOn (F_tail k) (Set.Icc (Real.pi / 2) Real.pi) := fun k ↦ by
    dsimp only [F_tail, hurwitzReg]; split_ifs
    · have hinv : ContinuousOn (fun α ↦ (1 - Real.cos α)⁻¹) (Set.Icc (Real.pi / 2) Real.pi) :=
        (continuousOn_const.fun_sub Real.continuous_cos.continuousOn).inv₀ fun α hα ↦ by
          have hcos : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hα.1
            (by linarith [hα.2, Real.pi_pos])
          linarith
      have hsum : Continuous fun α ↦ 2 * ∑ j ∈ Finset.range ((k + 2) / 2),
          ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * α) := by fun_prop
      exact (continuousOn_const.fun_mul (hinv.fun_add hsum.continuousOn)).fun_mul continuousOn_const
    · exact (by fun_prop : Continuous _).continuousOn
  have htsum_cont : ContinuousOn (fun α ↦ ∑' k, F_tail k α) (Set.Icc (Real.pi / 2) Real.pi) :=
    continuousOn_tsum hcont_k (summable_sq_mul_fourierAmpSq γ) fun k α hα ↦ by
      simp only [F_tail, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_nonneg (fourierAmpSq_nonneg γ (k + 2))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_hurwitzReg_le (k := k + 2) (by omega) hα) Real.pi_pos.le)
        (fourierAmpSq_nonneg γ (k + 2))
  have hval_pi : ∑' k, F_tail k Real.pi = -(γ.perimeter ^ 2 / (4 * Real.pi) - γ.area) :=
    ((hasSum_area γ).neg.congr_fun fun k ↦ by
      simp only [F_tail, hurwitzReg_at_pi (k := k + 2) (by omega)]; ring).tsum_eq
  have hlead : Tendsto (fun α ↦ γ.perimeter ^ 2 / (4 * Real.pi * Real.sin (α / 2) ^ 2))
      (nhdsWithin Real.pi (Set.Iio Real.pi)) (𝓝 (γ.perimeter ^ 2 / (4 * Real.pi))) := by
    have hc : ContinuousAt (fun α ↦ γ.perimeter ^ 2 / (4 * Real.pi * Real.sin (α / 2) ^ 2))
        Real.pi := continuousAt_const.div (continuousAt_const.mul ((Real.continuous_sin.comp
      (continuous_id.div_const 2)).continuousAt.pow 2)) (by rw [Real.sin_pi_div_two]; positivity)
    simpa [Real.sin_pi_div_two] using hc.continuousWithinAt.tendsto
  have htail : Tendsto (fun α ↦ ∑' k, F_tail k α) (nhdsWithin Real.pi (Set.Iio Real.pi))
      (𝓝 (-(γ.perimeter ^ 2 / (4 * Real.pi) - γ.area))) := by
    have hsub : nhdsWithin Real.pi (Set.Iio Real.pi) ≤
        nhdsWithin Real.pi (Set.Icc (Real.pi / 2) Real.pi) := by
      rw [nhdsWithin_le_iff, mem_nhdsWithin]
      exact ⟨Set.Ioi (Real.pi / 2), isOpen_Ioi,
        Set.mem_Ioi.mpr (by linarith [Real.pi_pos]),
        fun x hx ↦ ⟨(Set.mem_Ioi.mp hx.1).le, (Set.mem_Iio.mp hx.2).le⟩⟩
    exact hval_pi ▸ (htsum_cont Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩).mono_left hsub
  have hsum := hlead.add htail
  rw [show γ.perimeter ^ 2 / (4 * Real.pi) + -(γ.perimeter ^ 2 / (4 * Real.pi) - γ.area) =
    γ.area by ring] at hsum
  refine hsum.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [Ioi_mem_nhds Real.pi_pos] with α hα0 hαpi
  have hα : α ∈ Set.Ioo 0 Real.pi := ⟨hα0, hαpi⟩
  have hs := hasSum_isotopicArea γ hα
  rw [show (fun k : ℕ ↦ F_tail k α) =
      fun k : ℕ ↦ (Real.pi / Real.sin α ^ 2) * hurwitzG (k + 2) α * fourierAmpSq γ (k + 2) from
    funext fun k ↦ by
      simp only [F_tail, hurwitzReg_eq_div_sin_sq (k := k + 2) (by omega)
        (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne']; ring, hs.tsum_eq]; ring

private theorem integral_cos_nat_mul_zero_pi {j : ℕ} (hj : 1 ≤ j) :
    ∫ α in (0 : ℝ)..Real.pi, Real.cos ((j : ℝ) * α) = 0 := by
  have hjne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : ∀ α ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x ↦ Real.sin ((j : ℝ) * x) / (j : ℝ)) (Real.cos ((j : ℝ) * α)) α :=
    fun α _ ↦ by
      have h1 : HasDerivAt (fun x ↦ Real.sin ((j : ℝ) * x))
          (Real.cos ((j : ℝ) * α) * ((j : ℝ) * 1)) α :=
        (Real.hasDerivAt_sin ((j : ℝ) * α)).comp α ((hasDerivAt_id α).const_mul (j : ℝ))
      exact (h1.div_const (j : ℝ)).congr_deriv (by field_simp [hjne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x ↦ Real.cos ((j : ℝ) * x)).intervalIntegrable _ _)]
  simp [Real.sin_nat_mul_pi]

private theorem integral_cos_mul_cos_nat_zero_pi {j : ℕ} (hj : 1 ≤ j) :
    ∫ α in (0 : ℝ)..Real.pi, Real.cos α * Real.cos ((j : ℝ) * α) =
      if j = 1 then Real.pi / 2 else 0 := by
  have hprod : (fun α ↦ Real.cos α * Real.cos ((j : ℝ) * α)) =
      fun α ↦ (Real.cos (((j : ℝ) - 1) * α) + Real.cos (((j : ℝ) + 1) * α)) / 2 := funext fun α ↦ by
    have h1 := Real.cos_add ((j : ℝ) * α) α; have h2 := Real.cos_sub ((j : ℝ) * α) α
    rw [show ((j : ℝ) - 1) * α = (j : ℝ) * α - α by ring,
      show ((j : ℝ) + 1) * α = (j : ℝ) * α + α by ring]; linarith
  rw [hprod, intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun α ↦ Real.cos (((j : ℝ) - 1) * α)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun α ↦ Real.cos (((j : ℝ) + 1) * α)).intervalIntegrable _ _),
    show ∫ α in (0 : ℝ)..Real.pi, Real.cos (((j : ℝ) + 1) * α) = 0 by
      simpa [Nat.cast_add, Nat.cast_one] using integral_cos_nat_mul_zero_pi (j := j + 1) (by omega),
    add_zero]
  split_ifs with hj1
  · subst hj1; simp
  · have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj]; simp
    rw [show ∫ α in (0 : ℝ)..Real.pi, Real.cos (((j : ℝ) - 1) * α) = 0 by
      simpa [hcast] using integral_cos_nat_mul_zero_pi (j := j - 1) (by omega), zero_div]

private def hurwitzMul (γ : SupportConvexCurve) (k : ℕ) (α : ℝ) : ℝ :=
  if (k + 2) % 2 = 0 then
    Real.pi * (1 + 2 * (1 - Real.cos α) * ∑ j ∈ Finset.range ((k + 2) / 2),
      ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * α)) * fourierAmpSq γ (k + 2)
  else
    Real.pi * (-2 * (1 - Real.cos α) * ∑ j ∈ Finset.range ((k + 2 - 1) / 2),
      ((2 * (j + 1) : ℕ) : ℝ) * Real.cos (((2 * (j + 1) : ℕ) : ℝ) * α)) * fourierAmpSq γ (k + 2)

private theorem exists_continuous_one_sub_cos_mul_isotopicArea (γ : SupportConvexCurve) :
    ∃ H : ℝ → ℝ, Continuous H ∧
      (∀ α ∈ Set.Ioo 0 Real.pi, (1 - Real.cos α) * (isotopicArea γ α - γ.area) = H α) ∧
      ∫ α in (0 : ℝ)..Real.pi, H α = γ.perimeter ^ 2 / 2 - Real.pi * γ.area := by
  have hcont_k : ∀ k, Continuous (hurwitzMul γ k) := fun k ↦ by
    change Continuous fun α ↦ hurwitzMul γ k α
    dsimp only [hurwitzMul]; split_ifs <;> fun_prop
  have hbound : ∀ k α, ‖hurwitzMul γ k α‖ ≤
      3 * Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * fourierAmpSq γ (k + 2) := fun k α ↦ by
    have h1mc : |1 - Real.cos α| ≤ 2 := by
      have := Real.abs_cos_le_one α; rw [abs_le] at this ⊢; constructor <;> linarith
    have hpi_mul : ∀ {x c n : ℝ}, x ≤ 3 * c → 0 ≤ n → Real.pi * x * n ≤ 3 * Real.pi * c * n :=
      fun hxc hn ↦ by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxc Real.pi_pos.le) hn
        linarith
    dsimp only [hurwitzMul]; split_ifs with hev
    · obtain ⟨m, hm⟩ : ∃ m, k + 2 = 2 * (m + 1) := ⟨(k + 2) / 2 - 1, by omega⟩
      rw [hm, show 2 * (m + 1) / 2 = m + 1 by omega]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_nonneg (fourierAmpSq_nonneg γ (2 * (m + 1)))]
      refine hpi_mul ?_ (fourierAmpSq_nonneg γ (2 * (m + 1)))
      have hs := (abs_sum_nat_cos_le (n := m + 1) (fun j ↦ 2 * j + 1) α).trans_eq (sum_odd_eq m)
      have htri := abs_add_le (1 : ℝ) (2 * (1 - Real.cos α) * ∑ j ∈ Finset.range (m + 1),
        ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * α))
      rw [abs_one, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      have hmul := mul_le_mul h1mc hs (abs_nonneg _) zero_le_two
      have hnat : 1 + 4 * ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 3 * ((2 * (m + 1) : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
    · obtain ⟨m, hm⟩ : ∃ m, k + 2 = 2 * m + 3 := ⟨(k + 2 - 3) / 2, by omega⟩
      rw [hm, show (2 * m + 3 - 1) / 2 = m + 1 by omega]
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (fourierAmpSq_nonneg γ (2 * m + 3))]
      refine hpi_mul ?_ (fourierAmpSq_nonneg γ (2 * m + 3))
      have hs := (abs_sum_nat_cos_le (n := m + 1) (fun j ↦ 2 * (j + 1)) α).trans_eq (sum_even_eq m)
      have hmul := mul_le_mul h1mc hs (abs_nonneg _) zero_le_two
      have hsq : 4 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) ≤ 3 * ((2 * m + 3 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
  have htsum_cont : Continuous (fun α ↦ ∑' k, hurwitzMul γ k α) := by
    rw [← continuousOn_univ]
    exact continuousOn_tsum (fun k ↦ (hcont_k k).continuousOn)
      (by simpa [mul_assoc] using (summable_sq_mul_fourierAmpSq γ).mul_left 3)
      (fun k α _ ↦ hbound k α)
  have hint_k : ∀ k, ∫ α in (0 : ℝ)..Real.pi, hurwitzMul γ k α = 0 := fun k ↦ by
    have hcos_sub : ∀ c : ℕ, 1 ≤ c →
        ∫ α in (0 : ℝ)..Real.pi,
          (Real.cos ((c : ℝ) * α) - Real.cos α * Real.cos ((c : ℝ) * α)) =
          if c = 1 then -(Real.pi / 2) else 0 := fun c hc ↦ by
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun α ↦ Real.cos ((c : ℝ) * α)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun α ↦ Real.cos α * Real.cos ((c : ℝ) * α)).intervalIntegrable
          _ _),
        integral_cos_nat_mul_zero_pi hc, integral_cos_mul_cos_nat_zero_pi hc]
      split_ifs <;> ring
    have hint_sum : ∀ (n : ℕ) (F : ℕ → ℝ → ℝ), (∀ j, Continuous (F j)) →
        ∫ α in (0 : ℝ)..Real.pi, ∑ j ∈ Finset.range n, F j α =
          ∑ j ∈ Finset.range n, ∫ α in (0 : ℝ)..Real.pi, F j α := fun n F hF ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous fun α ↦ ∑ j ∈ Finset.range n, F j α).intervalIntegrable _ _)
            ((hF n).intervalIntegrable _ _), ih]
    dsimp only [hurwitzMul]; split_ifs with hev
    · obtain ⟨m, hm⟩ : ∃ m, k + 2 = 2 * (m + 1) := ⟨(k + 2) / 2 - 1, by omega⟩
      rw [hm, show 2 * (m + 1) / 2 = m + 1 by omega, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul]
      have hsum_int : ∫ α in (0 : ℝ)..Real.pi,
          (2 * (1 - Real.cos α) * ∑ j ∈ Finset.range (m + 1),
            ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * α)) = -Real.pi := by
        rw [show (fun α ↦ 2 * (1 - Real.cos α) * ∑ j ∈ Finset.range (m + 1),
            ((2 * j + 1 : ℕ) : ℝ) * Real.cos (((2 * j + 1 : ℕ) : ℝ) * α)) =
            fun α ↦ ∑ j ∈ Finset.range (m + 1), 2 * ((2 * j + 1 : ℕ) : ℝ) *
              (Real.cos (((2 * j + 1 : ℕ) : ℝ) * α) -
                Real.cos α * Real.cos (((2 * j + 1 : ℕ) : ℝ) * α)) from funext fun α ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          hint_sum (m + 1) _ fun j ↦ by fun_prop]
        rw [Finset.sum_eq_single 0]
        · rw [intervalIntegral.integral_const_mul, hcos_sub 1 le_rfl]; simp; ring
        · intro j _ hj
          rw [intervalIntegral.integral_const_mul, hcos_sub (2 * j + 1) (by omega)]
          simp [hj]
        · simp
      rw [intervalIntegral.integral_add intervalIntegrable_const
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, hsum_int, add_neg_cancel,
        mul_zero, zero_mul]
    · obtain ⟨m, hm⟩ : ∃ m, k + 2 = 2 * m + 3 := ⟨(k + 2 - 3) / 2, by omega⟩
      rw [hm, show (2 * m + 3 - 1) / 2 = m + 1 by omega, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul,
        show (fun α ↦ -2 * (1 - Real.cos α) * ∑ j ∈ Finset.range (m + 1),
          ((2 * (j + 1) : ℕ) : ℝ) * Real.cos (((2 * (j + 1) : ℕ) : ℝ) * α)) =
          fun α ↦ ∑ j ∈ Finset.range (m + 1), -2 * ((2 * (j + 1) : ℕ) : ℝ) *
            (Real.cos (((2 * (j + 1) : ℕ) : ℝ) * α) -
              Real.cos α * Real.cos (((2 * (j + 1) : ℕ) : ℝ) * α)) from funext fun α ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hint_sum (m + 1) _ fun j ↦ by fun_prop,
        Finset.sum_eq_zero fun j _ ↦ by
          rw [intervalIntegral.integral_const_mul, hcos_sub (2 * (j + 1)) (by omega)]
          simp [show 2 * (j + 1) ≠ 1 by omega], mul_zero, zero_mul]
  refine ⟨fun α ↦ γ.perimeter ^ 2 / (2 * Real.pi) - (1 - Real.cos α) * γ.area +
      ∑' k, hurwitzMul γ k α,
    (continuous_const.sub ((continuous_const.sub Real.continuous_cos).mul continuous_const)).add
      htsum_cont, ?_, ?_⟩
  · intro α hα
    have hsin : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2).ne'
    have h1mc : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
      conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (α / 2)]
    have hsh : Real.sin (α / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])).ne'
    have h1mc_ne : 1 - Real.cos α ≠ 0 := by rw [h1mc]; positivity
    have hs := (hasSum_isotopicArea γ hα).mul_left (1 - Real.cos α)
    rw [show (fun k : ℕ ↦ (1 - Real.cos α) * ((Real.pi / Real.sin α ^ 2) *
          hurwitzG (k + 2) α * fourierAmpSq γ (k + 2))) = fun k ↦ hurwitzMul γ k α from
      funext fun k ↦ by
        rw [show (1 - Real.cos α) * ((Real.pi / Real.sin α ^ 2) * hurwitzG (k + 2) α *
              fourierAmpSq γ (k + 2)) = Real.pi * ((1 - Real.cos α) *
              (hurwitzG (k + 2) α / Real.sin α ^ 2)) * fourierAmpSq γ (k + 2) by ring,
          ← hurwitzReg_eq_div_sin_sq (k := k + 2) (by omega) hsin]
        dsimp only [hurwitzReg, hurwitzMul]; split_ifs
        · rw [mul_add, mul_inv_cancel₀ h1mc_ne]; ring
        · ring] at hs
    have hts := hs.tsum_eq; rw [mul_sub] at hts
    have hlead : (1 - Real.cos α) * (γ.perimeter ^ 2 / (4 * Real.pi * Real.sin (α / 2) ^ 2)) =
        γ.perimeter ^ 2 / (2 * Real.pi) := by rw [h1mc]; field_simp [Real.pi_ne_zero, hsh]; ring
    linarith
  · have hsum_int : ∫ α in (0 : ℝ)..Real.pi, (∑' k, hurwitzMul γ k α) = 0 := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        ← MeasureTheory.integral_tsum_of_summable_integral_norm
          (fun k ↦ (hcont_k k).integrableOn_Ioc)]
      · simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le, hint_k, tsum_zero]
      · refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun k ↦ (setIntegral_mono_on (hcont_k k).norm.integrableOn_Ioc
            (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun α _ ↦ hbound k α).trans_eq (by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le Real.pi_pos.le,
                sub_zero]))
          (by simpa [mul_assoc, mul_left_comm] using
            (summable_sq_mul_fourierAmpSq γ).mul_left (3 * Real.pi))
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun α ↦
          γ.perimeter ^ 2 / (2 * Real.pi) - (1 - Real.cos α) * γ.area).intervalIntegrable _ _)
        (htsum_cont.intervalIntegrable _ _),
      hsum_int, add_zero, intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun α ↦ (1 - Real.cos α) * γ.area).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        (Real.continuous_cos.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_cos]
    simp only [smul_eq_mul, sub_zero, Real.sin_pi, Real.sin_zero, sub_self, mul_one]
    field_simp [Real.pi_ne_zero]

/-- Classical Crofton formula (eq. (0103)):
`∫_{P ∉ K} (w(P) - sin w(P)) dP = L² / 2 - π A`. -/
theorem crofton_formula (γ : SupportConvexCurve) :
    ∫ P in (γ.body)ᶜ, (visualAngle γ P - Real.sin (visualAngle γ P)) =
      γ.perimeter ^ 2 / 2 - Real.pi * γ.area := by
  obtain ⟨H, hH_cont, hH_eq, hH_int⟩ := exists_continuous_one_sub_cos_mul_isotopicArea γ
  let g : ℝ → ℝ := fun α ↦ (α - Real.sin α) * (-deriv (isotopicArea γ) α)
  have hg_cont : ContinuousOn g (Set.Ioo 0 Real.pi) := by
    have hJ_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        rayLen1 γ p.2 p.1 * rayLen2 γ p.2 p.1 / Real.sin p.1)
        (Set.Ioo 0 Real.pi ×ˢ Set.univ) :=
      (continuousOn_rayLen_prod γ).comp continuous_swap.continuousOn fun p hp ↦ ⟨trivial, hp.1⟩
    have hcont_d : ContinuousOn (fun α ↦ -deriv (isotopicArea γ) α) (Set.Ioo 0 Real.pi) := by
      refine ContinuousOn.congr ?_ fun α hα ↦ by rw [(hasDerivAt_isotopicArea γ hα).deriv, neg_neg]
      intro α₀ hα₀
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo α₀ hα₀
      have hsub : Set.Icc (α₀ - δ / 2) (α₀ + δ / 2) ⊆ Set.Ioo 0 Real.pi := fun α hα ↦
        hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hα.1, hα.2])
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Set.Icc (α₀ - δ / 2) (α₀ + δ / 2) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
        (hJ_cont.mono (Set.prod_mono hsub (Set.subset_univ _)))
      refine (intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C)
        (Filter.Eventually.of_forall fun α ↦ (continuous_rayLen_prod γ).aestronglyMeasurable)
        ?_ intervalIntegrable_const ?_).continuousWithinAt
      · filter_upwards [Metric.ball_mem_nhds α₀ (by positivity : 0 < δ / 2)] with α hα
        filter_upwards with φ hφ
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hφ
        exact hC (α, φ) ⟨⟨by linarith, by linarith⟩, ⟨hφ.1.le, hφ.2⟩⟩
      · exact Filter.Eventually.of_forall fun φ _ ↦
          (hJ_cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hα₀, trivial⟩)).comp
            (continuousAt_id.prodMk continuousAt_const)
    exact (continuous_id.sub Real.continuous_sin).continuousOn.mul hcont_d
  have hg_nn : ∀ α ∈ Set.Ioo 0 Real.pi, 0 ≤ g α := fun α hα ↦ by
    refine mul_nonneg (sin_le_and_sub_sin_le hα.1.le).1 ?_
    rw [(hasDerivAt_isotopicArea γ hα).deriv, neg_neg]
    exact intervalIntegral.integral_nonneg (by positivity) fun φ _ ↦
      (div_pos (mul_pos (rayLen1_pos γ hα φ) (rayLen2_pos γ hα φ))
        (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)).le
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  have heps_lt : ∀ n, eps n < Real.pi / 2 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [Real.pi_gt_three]
  have heps_lim : Tendsto eps atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp [eps]; push_cast; ring)
      (Filter.Eventually.of_forall heps_pos)
  have hpi_sub : Tendsto (fun n ↦ Real.pi - eps n) atTop (nhdsWithin Real.pi (Set.Iio Real.pi)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using tendsto_const_nhds.sub (heps_lim.mono_right nhdsWithin_le_nhds))
      (Filter.Eventually.of_forall fun n ↦ Set.mem_Iio.mpr (by linarith [heps_pos n]))
  have hibp : ∀ n : ℕ, ∫ α in eps n..(Real.pi - eps n), g α =
      -((Real.pi - eps n - Real.sin (Real.pi - eps n)) *
          (isotopicArea γ (Real.pi - eps n) - γ.area)) +
        (eps n - Real.sin (eps n)) * (isotopicArea γ (eps n) - γ.area) +
        ∫ α in eps n..(Real.pi - eps n), H α := fun n ↦ by
    have hsub : Set.uIcc (eps n) (Real.pi - eps n) ⊆ Set.Ioo 0 Real.pi := by
      rw [Set.uIcc_of_le (by linarith [heps_lt n])]
      exact fun α hα ↦ ⟨lt_of_lt_of_le (heps_pos n) hα.1, by linarith [hα.2, heps_pos n]⟩
    have hd : ∀ α ∈ Set.uIcc (eps n) (Real.pi - eps n),
        HasDerivAt (fun x ↦ -((x - Real.sin x) * (isotopicArea γ x - γ.area)))
          (g α - H α) α := fun α hα ↦ by
      have hF := (hasDerivAt_isotopicArea γ (hsub hα)).sub_const γ.area
      have hF' : HasDerivAt (fun x ↦ isotopicArea γ x - γ.area) (deriv (isotopicArea γ) α) α := by
        rwa [(hasDerivAt_isotopicArea γ (hsub hα)).deriv]
      refine ((((hasDerivAt_id α).fun_sub (Real.hasDerivAt_sin α)).fun_mul hF').fun_neg).congr_deriv
        ?_
      rw [← hH_eq α (hsub hα)]; dsimp only [id_eq, g]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hg_cont.mono hsub).intervalIntegrable.sub (hH_cont.intervalIntegrable _ _))
    rw [intervalIntegral.integral_sub (hg_cont.mono hsub).intervalIntegrable
      (hH_cont.intervalIntegrable _ _)] at hftc
    linarith
  have hlim_rhs : Tendsto (fun n ↦ ∫ α in eps n..(Real.pi - eps n), g α) atTop
      (𝓝 (γ.perimeter ^ 2 / 2 - Real.pi * γ.area)) := by
    have h1 : Tendsto (fun n ↦ -((Real.pi - eps n - Real.sin (Real.pi - eps n)) *
        (isotopicArea γ (Real.pi - eps n) - γ.area))) atTop (𝓝 0) := by
      have ha := (continuous_id.sub Real.continuous_sin).continuousAt.tendsto.comp
        (hpi_sub.mono_right nhdsWithin_le_nhds)
      have hb : Tendsto (fun n ↦ isotopicArea γ (Real.pi - eps n) - γ.area) atTop (𝓝 0) := by
        simpa using ((tendsto_isotopicArea_pi γ).comp hpi_sub).sub_const γ.area
      simpa using (ha.mul hb).neg
    have h2 : Tendsto (fun n ↦ (eps n - Real.sin (eps n)) *
        (isotopicArea γ (eps n) - γ.area)) atTop (𝓝 0) := by
      have hq : Tendsto (fun α : ℝ ↦ (α - Real.sin α) / (1 - Real.cos α))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds : Tendsto (fun α : ℝ ↦ (Real.pi ^ 2 / 12) * α)
              (nhdsWithin 0 (Set.Ioi 0)) (𝓝 _)))
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds Real.pi_pos] with α hαpi hα0
        rw [Set.mem_Iio] at hαpi
        rw [Set.mem_Ioi] at hα0
        have h1mc : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
          conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (α / 2)]
        have hsin_lb : α / Real.pi ≤ Real.sin (α / 2) := by
          have := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ α / 2) (by linarith)
          linarith [show 2 / Real.pi * (α / 2) = α / Real.pi by field_simp [Real.pi_ne_zero]]
        have hden_pos : 0 < 2 * (α / Real.pi) ^ 2 := by positivity
        have hden_le : 2 * (α / Real.pi) ^ 2 ≤ 1 - Real.cos α := by
          rw [h1mc]; nlinarith [show 0 ≤ α / Real.pi by positivity]
        have hsub := sin_le_and_sub_sin_le hα0.le
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hsub.1 (by linarith))]
        calc (α - Real.sin α) / (1 - Real.cos α)
            ≤ (α ^ 3 / 6) / (2 * (α / Real.pi) ^ 2) :=
              div_le_div₀ (by positivity) hsub.2 hden_pos hden_le
          _ = Real.pi ^ 2 / 12 * α := by field_simp [hα0.ne', Real.pi_ne_zero]; ring
      have hmul : Tendsto (fun α ↦ ((α - Real.sin α) / (1 - Real.cos α)) * H α)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa using hq.mul (hH_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      refine (hmul.comp heps_lim).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      have hα : eps n ∈ Set.Ioo 0 Real.pi := ⟨heps_pos n, by linarith [heps_lt n, Real.pi_pos]⟩
      have h1mc_ne : 1 - Real.cos (eps n) ≠ 0 := by
        have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hα.2.le hα.1
        rw [Real.cos_zero] at hlt; linarith
      rw [← hH_eq (eps n) hα]; field_simp [h1mc_ne]
    have h3 : Tendsto (fun n ↦ ∫ α in eps n..(Real.pi - eps n), H α) atTop
        (𝓝 (γ.perimeter ^ 2 / 2 - Real.pi * γ.area)) := by
      have hprim : Continuous (fun x ↦ ∫ α in (0 : ℝ)..x, H α) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hH_cont.intervalIntegrable a b) 0
      have hlim_r := hprim.continuousAt.tendsto.comp (hpi_sub.mono_right nhdsWithin_le_nhds)
      have hlim_l := hprim.continuousAt.tendsto.comp (heps_lim.mono_right nhdsWithin_le_nhds)
      have hsub := hlim_r.sub hlim_l
      rw [intervalIntegral.integral_same, sub_zero, hH_int] at hsub
      refine hsub.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hH_cont.intervalIntegrable 0 (eps n))
        (hH_cont.intervalIntegrable (eps n) (Real.pi - eps n))]
      ring
    have hsum := (h1.add h2).add h3
    rw [zero_add, zero_add] at hsum
    exact hsum.congr fun n ↦ (hibp n).symm
  have hIoo_eq : (⋃ n : ℕ, Set.Ioo (eps n) (Real.pi - eps n)) = Set.Ioo 0 Real.pi := by
    ext α; simp only [Set.mem_iUnion, Set.mem_Ioo]
    refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨lt_trans (heps_pos n) h1, by linarith [heps_pos n]⟩,
      fun ⟨h1, h2⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / α) (1 / (Real.pi - α)))
    refine ⟨n, ?_, ?_⟩
    · have hgt : 1 / α < (n : ℝ) + 2 := lt_of_le_of_lt (le_max_left _ _) (by linarith)
      dsimp [eps]; rw [div_lt_iff₀ (by positivity)] at hgt ⊢; linarith [mul_comm α ((n : ℝ) + 2)]
    · have hgt : 1 / (Real.pi - α) < (n : ℝ) + 2 := lt_of_le_of_lt (le_max_right _ _) (by linarith)
      dsimp [eps]
      have hlt : 1 / ((n : ℝ) + 2) < Real.pi - α := by
        rw [div_lt_iff₀ (by positivity)] at hgt ⊢; linarith [mul_comm (Real.pi - α) ((n : ℝ) + 2)]
      linarith
  have hmono : Monotone (fun n : ℕ ↦ Set.Ioo (eps n) (Real.pi - eps n)) := fun m n hmn α hα ↦ by
    have hle : eps n ≤ eps m :=
      one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 2) (by gcongr)
    exact ⟨lt_of_le_of_lt hle hα.1, by linarith [hα.2, hle]⟩
  have hlint_n : ∀ n : ℕ, ∫⁻ α in Set.Ioo (eps n) (Real.pi - eps n), ENNReal.ofReal (g α) =
      ENNReal.ofReal (∫ α in eps n..(Real.pi - eps n), g α) := fun n ↦ by
    have hcc : Set.Icc (eps n) (Real.pi - eps n) ⊆ Set.Ioo 0 Real.pi := fun α hα ↦
      ⟨lt_of_lt_of_le (heps_pos n) hα.1, by linarith [hα.2, heps_pos n]⟩
    have hint_n : IntegrableOn g (Set.Ioo (eps n) (Real.pi - eps n)) volume :=
      (hg_cont.mono hcc).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [intervalIntegral.integral_of_le (by linarith [heps_lt n]),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_n
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun α hα ↦
          hg_nn α (hcc (Set.Ioo_subset_Icc_self hα))))]
  have hlint_all : ∫⁻ α in Set.Ioo 0 Real.pi, ENNReal.ofReal (g α) =
      ENNReal.ofReal (γ.perimeter ^ 2 / 2 - Real.pi * γ.area) := by
    rw [← hIoo_eq, MeasureTheory.setLIntegral_iUnion_of_directed _ hmono.directed_le]
    simp_rw [hlint_n]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ by
      rw [← hlint_n m, ← hlint_n n]; exact MeasureTheory.lintegral_mono_set (hmono hmn))
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_rhs)
  have hg_iint : IntervalIntegrable g volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le, IntegrableOn,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ⟨hg_cont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioo
      (fun α hα ↦ Real.eNorm_eq_ofReal (hg_nn α hα)), hlint_all]
    exact ENNReal.ofReal_lt_top
  have hnonneg_lim : 0 ≤ γ.perimeter ^ 2 / 2 - Real.pi * γ.area :=
    ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall fun n ↦
      intervalIntegral.integral_nonneg (by linarith [heps_lt n]) fun α hα ↦
        hg_nn α ⟨lt_of_lt_of_le (heps_pos n) hα.1, by linarith [hα.2, heps_pos n]⟩)
  rw [integral_compl_body_eq_integral_deriv_isotopicArea γ (f := fun α ↦ α - Real.sin α)
      ((continuous_id.sub Real.continuous_sin).aestronglyMeasurable) hg_iint]
  change ∫ α in (0 : ℝ)..Real.pi, g α = _
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hg_nn))
      (hg_cont.aestronglyMeasurable measurableSet_Ioo),
    hlint_all, ENNReal.toReal_ofReal hnonneg_lim]

end Papers.arxiv_2404_08349

end
