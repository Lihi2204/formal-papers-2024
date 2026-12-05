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
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_11872.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2404_11872.Flows
import Papers.arxiv_2404_11872.HeatSolver
import Papers.arxiv_2404_11872.LengthPreserving

/-!
# Section 5: Geometric Inequalities via the Length-Preserving Inverse Curvature Flow

Geometric inequalities and sharp rigidity characterizations for closed unit-`ℓ` Legendre curves
(`arXiv:2404.11872`, Section 5 and Section 1.2), derived faithfully from the global existence,
monotonicity, and asymptotic convergence of the length-preserving inverse curvature flow
(`\eqref{jh1}`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `thm5_0`, `hasDerivWithinAt_U_lengthFlow`: isoperimetric inequality `L² - 4π A ≥ 0` and circle
  rigidity via `U(t) = L(t)² - 4π A(t)`.
* `hasDerivWithinAt_integral_sq_legendreCurvatureBeta_lengthFlow`, `hasDerivWithinAt_W_lengthFlow`,
  `deriv_W_le_lengthFlow`, `pro5_1`, `cor5_2`: one-parameter `L²`-curvature inequality for
  `τ ≤ 8`, rigidity for circles (`τ < 8`) and degree-`≤ 2` support functions (`τ = 8`), and the
  zero-length specialization (`τ ≤ 6`).
* `hasDerivWithinAt_V_lengthFlow`, `deriv_V_le_lengthFlow`, `thm_j1`, `cor5_3`: one-parameter
  gradient-curvature inequality `∫ β_θ² ≥ ξ (L² / (4π) - A)` for `ξ ≤ 24`, rigidity for circles
  (`ξ < 24`) and degree-`≤ 2` support functions (`ξ = 24`), and the zero-length specialization.
* `eqn_in_0`, `eqn_in_1`, `eqn_in_2`, `eqn_in_3`: Section 1.2 Li–Wang inequalities and equality
  characterizations.

## Source correspondence (`l-convex-2.tex`)

* Section 5:
  - Theorem (`\label{thm5.0}`, `\eqref{eqn5.0}`): `thm5_0`.
  - Proposition (`\label{pro5.1}`, `\eqref{eqn5.1}`): `hasDerivWithinAt_W_lengthFlow`,
    `deriv_W_le_lengthFlow`, `pro5_1`.
  - Corollary (`\label{cor5.2}`, `\eqref{eqn5.2cr}`): `cor5_2`.
  - Theorem (`\label{thm-j1}`, `\eqref{in-j1}`): `hasDerivWithinAt_V_lengthFlow`,
    `deriv_V_le_lengthFlow`, `thm_j1`.
  - Corollary (`\label{cor5.3}`, `\eqref{eqn5.3cr}`): `cor5_3`.
* Section 1.2 (`\eqref{in-0}`–`\eqref{in-3}`): `eqn_in_0`, `eqn_in_1`, `eqn_in_2`, `eqn_in_3`.
-/

public section

namespace Papers.arxiv_2404_11872

open Geometry MeasureTheory Set Filter intervalIntegral
open scoped ContDiff Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Elementary periodic-integral, flow-limit, and degree-two support helpers -/

private lemma deriv_eq_of_eq {f g : ℝ → ℝ} {f' θ : ℝ} (hd : HasDerivAt g f' θ)
    (hfg : ∀ s, f s = g s) : deriv f θ = f' := by
  rw [funext hfg]; exact hd.deriv

private lemma closedCurve_of_length {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) {t : ℝ} (ht : 0 ≤ t) :
    ν t = unitOuterNormal ∧ IsClosedUnitLegendreCurve (γ t) :=
  isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow
    (isLengthPreservingUnitFlow_iff.mp hflow) ht

private lemma hasDerivAt_cos_mul (k : ℝ) (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (k * s)) (-k * Real.sin (k * θ)) θ :=
  ((Real.hasDerivAt_cos (k * θ)).scomp θ ((hasDerivAt_id θ).const_mul k) :
    HasDerivAt (fun s ↦ Real.cos (k * s)) _ θ).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (k : ℝ) (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (k * s)) (k * Real.cos (k * θ)) θ :=
  ((Real.hasDerivAt_sin (k * θ)).scomp θ ((hasDerivAt_id θ).const_mul k) :
    HasDerivAt (fun s ↦ Real.sin (k * s)) _ θ).congr_deriv (by ring)

private lemma integral_two_pi_trig24 (c₀ c₂ d₂ c₄ d₄ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (c₀ + c₂ * Real.cos (2 * θ) + d₂ * Real.sin (2 * θ) +
        c₄ * Real.cos (4 * θ) + d₄ * Real.sin (4 * θ)) = 2 * Real.pi * c₀ := by
  have h2 : 2 * (2 * Real.pi) = 0 + 2 * Real.pi + 2 * Real.pi := by ring
  have h4 : 4 * (2 * Real.pi) =
      0 + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi := by ring
  have hs2 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [h2, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_zero]
  have hc2 : Real.cos (2 * (2 * Real.pi)) = 1 := by
    rw [h2, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_zero]
  have hs4 : Real.sin (4 * (2 * Real.pi)) = 0 := by
    rw [h4, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi,
      Real.sin_add_two_pi, Real.sin_zero]
  have hc4 : Real.cos (4 * (2 * Real.pi)) = 1 := by
    rw [h4, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi,
      Real.cos_add_two_pi, Real.cos_zero]
  have hF : ∀ θ, HasDerivAt
      (fun s ↦ c₀ * s + (c₂ / 2) * Real.sin (2 * s) - (d₂ / 2) * Real.cos (2 * s) +
        (c₄ / 4) * Real.sin (4 * s) - (d₄ / 4) * Real.cos (4 * s))
      (c₀ + c₂ * Real.cos (2 * θ) + d₂ * Real.sin (2 * θ) +
        c₄ * Real.cos (4 * θ) + d₄ * Real.sin (4 * θ)) θ := fun θ ↦
    ((((((hasDerivAt_id θ).const_mul c₀).add
      ((hasDerivAt_sin_mul 2 θ).const_mul (c₂ / 2))).sub
      ((hasDerivAt_cos_mul 2 θ).const_mul (d₂ / 2))).add
      ((hasDerivAt_sin_mul 4 θ).const_mul (c₄ / 4))).sub
      ((hasDerivAt_cos_mul 4 θ).const_mul (d₄ / 4))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, hs2, hc2, hs4, hc4]; ring

private lemma integral_two_pi_trig2_sq (c₀ c₂ d₂ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (c₀ + c₂ * Real.cos (2 * θ) + d₂ * Real.sin (2 * θ)) ^ 2 =
      2 * Real.pi * c₀ ^ 2 + Real.pi * (c₂ ^ 2 + d₂ ^ 2) := by
  have hrew : (fun θ ↦ (c₀ + c₂ * Real.cos (2 * θ) + d₂ * Real.sin (2 * θ)) ^ 2) =
      fun θ ↦ (c₀ ^ 2 + (c₂ ^ 2 + d₂ ^ 2) / 2) + (2 * c₀ * c₂) * Real.cos (2 * θ) +
        (2 * c₀ * d₂) * Real.sin (2 * θ) + ((c₂ ^ 2 - d₂ ^ 2) / 2) * Real.cos (4 * θ) +
        (c₂ * d₂) * Real.sin (4 * θ) := funext fun θ ↦ by
    have h4c : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    have h4s : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul]
    rw [h4c, h4s]
    linear_combination d₂ ^ 2 * Real.cos_sq_add_sin_sq (2 * θ)
  rw [hrew, integral_two_pi_trig24]; ring

private lemma degreeTwoSupportFun_formulas {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ)
    {a₀ a₁ b₁ a₂ b₂ : ℝ}
    (hp : ∀ θ, legendreSupportFun γ θ =
      a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ + a₂ * Real.cos (2 * θ) + b₂ * Real.sin (2 * θ)) :
    algebraicLength γ unitOuterNormal = 2 * Real.pi * a₀ ∧
      algebraicArea γ = Real.pi * a₀ ^ 2 - (3 * Real.pi / 2) * (a₂ ^ 2 + b₂ ^ 2) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2 =
        2 * Real.pi * a₀ ^ 2 + 9 * Real.pi * (a₂ ^ 2 + b₂ ^ 2) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 =
        36 * Real.pi * (a₂ ^ 2 + b₂ ^ 2) := by
  have hp_d1 : ∀ θ, deriv (legendreSupportFun γ) θ =
      -a₁ * Real.sin θ + b₁ * Real.cos θ - 2 * a₂ * Real.sin (2 * θ) +
        2 * b₂ * Real.cos (2 * θ) := fun θ ↦ by
    have hd := ((((hasDerivAt_const θ a₀).add ((Real.hasDerivAt_cos θ).const_mul a₁)).add
      ((Real.hasDerivAt_sin θ).const_mul b₁)).add ((hasDerivAt_cos_mul 2 θ).const_mul a₂)).add
      ((hasDerivAt_sin_mul 2 θ).const_mul b₂)
    rw [deriv_eq_of_eq hd hp]; ring
  have hp_d2 : ∀ θ, deriv (deriv (legendreSupportFun γ)) θ =
      -a₁ * Real.cos θ - b₁ * Real.sin θ - 4 * a₂ * Real.cos (2 * θ) -
        4 * b₂ * Real.sin (2 * θ) := fun θ ↦ by
    have hd := ((((Real.hasDerivAt_sin θ).const_mul (-a₁)).add
      ((Real.hasDerivAt_cos θ).const_mul b₁)).sub
      ((hasDerivAt_sin_mul 2 θ).const_mul (2 * a₂))).add
      ((hasDerivAt_cos_mul 2 θ).const_mul (2 * b₂))
    rw [deriv_eq_of_eq hd hp_d1]; ring
  have hβ : ∀ θ, legendreCurvatureBeta γ unitOuterNormal θ =
      a₀ + (-3 * a₂) * Real.cos (2 * θ) + (-3 * b₂) * Real.sin (2 * θ) := fun θ ↦ by
    rw [legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hγ θ, hp θ, hp_d2 θ]; ring
  have hβ' : ∀ θ, deriv (legendreCurvatureBeta γ unitOuterNormal) θ =
      0 + (-6 * b₂) * Real.cos (2 * θ) + (6 * a₂) * Real.sin (2 * θ) := fun θ ↦ by
    have hd := ((hasDerivAt_const θ a₀).add ((hasDerivAt_cos_mul 2 θ).const_mul (-3 * a₂))).add
      ((hasDerivAt_sin_mul 2 θ).const_mul (-3 * b₂))
    rw [deriv_eq_of_eq hd hβ]; ring
  have hL : algebraicLength γ unitOuterNormal = 2 * Real.pi * a₀ := by
    have hrew : legendreCurvatureBeta γ unitOuterNormal = fun θ ↦
        a₀ + (-3 * a₂) * Real.cos (2 * θ) + (-3 * b₂) * Real.sin (2 * θ) +
          0 * Real.cos (4 * θ) + 0 * Real.sin (4 * θ) := funext fun θ ↦ by rw [hβ θ]; ring
    rw [algebraicLength_def, hrew]
    exact integral_two_pi_trig24 a₀ (-3 * a₂) (-3 * b₂) 0 0
  have hA : algebraicArea γ = Real.pi * a₀ ^ 2 - (3 * Real.pi / 2) * (a₂ ^ 2 + b₂ ^ 2) := by
    obtain ⟨hcos, hsin⟩ := integral_legendreCurvatureBeta_mul_cos_sin_eq_zero hγ
    have hβc := hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
    have hexp : ∀ θ, legendreSupportFun γ θ *
          (legendreSupportFun γ θ + deriv (deriv (legendreSupportFun γ)) θ) =
        (a₀ + a₂ * Real.cos (2 * θ) + b₂ * Real.sin (2 * θ)) *
            legendreCurvatureBeta γ unitOuterNormal θ +
          a₁ * (legendreCurvatureBeta γ unitOuterNormal θ * Real.cos θ) +
          b₁ * (legendreCurvatureBeta γ unitOuterNormal θ * Real.sin θ) := fun θ ↦ by
      rw [← legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hγ θ, hp θ]; ring
    have hquad : (fun θ ↦
          (a₀ + a₂ * Real.cos (2 * θ) + b₂ * Real.sin (2 * θ)) *
            legendreCurvatureBeta γ unitOuterNormal θ) =
        fun θ ↦ (a₀ ^ 2 - (3 / 2) * (a₂ ^ 2 + b₂ ^ 2)) + (-2 * a₀ * a₂) * Real.cos (2 * θ) +
          (-2 * a₀ * b₂) * Real.sin (2 * θ) + (-(3 / 2) * (a₂ ^ 2 - b₂ ^ 2)) * Real.cos (4 * θ) +
          (-3 * a₂ * b₂) * Real.sin (4 * θ) := funext fun θ ↦ by
      have h4c : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
        rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
      have h4s : Real.sin (4 * θ) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) := by
        rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul]
      rw [hβ θ, h4c, h4s]
      linear_combination -(3 * b₂ ^ 2) * Real.cos_sq_add_sin_sq (2 * θ)
    rw [algebraicArea_eq_integral_supportFun hγ]
    simp_rw [hexp]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos, hsin,
      mul_zero, mul_zero, add_zero, add_zero, hquad, integral_two_pi_trig24]
    · ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hB2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2 =
      2 * Real.pi * a₀ ^ 2 + 9 * Real.pi * (a₂ ^ 2 + b₂ ^ 2) := by
    simp_rw [hβ]; rw [integral_two_pi_trig2_sq]; ring
  have hB'2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 =
      36 * Real.pi * (a₂ ^ 2 + b₂ ^ 2) := by
    simp_rw [hβ']; rw [integral_two_pi_trig2_sq]; ring
  exact ⟨hL, hA, hB2, hB'2⟩

private lemma circle_invariants {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ)
    (hcirc : IsLegendreCircle γ) :
    algebraicArea γ = algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2 =
        algebraicLength γ unitOuterNormal ^ 2 / (2 * Real.pi) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 = 0 := by
  obtain ⟨a₀, a₁, b₁, hp⟩ := (isLegendreCircle_iff_exists_first_harmonic_supportFun hγ).mp hcirc
  obtain ⟨hL, hA, hB2, hB'2⟩ := degreeTwoSupportFun_formulas hγ (a₀ := a₀) (a₁ := a₁) (b₁ := b₁)
    (a₂ := 0) (b₂ := 0) (fun θ ↦ by rw [hp θ]; ring)
  rw [hL, hA, hB2, hB'2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, by ring⟩ <;> · field_simp [hpi]; ring

private lemma integral_sq_sub_mean_eq {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (g θ - (∫ u in (0 : ℝ)..(2 * Real.pi), g u) / (2 * Real.pi)) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) ^ 2 / (2 * Real.pi) := by
  set L := ∫ u in (0 : ℝ)..(2 * Real.pi), g u
  set c := L / (2 * Real.pi)
  simp_rw [sub_sq]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
    show (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * g θ * c) =
        (2 * c) * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  · change (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2) - 2 * (L / (2 * Real.pi)) * L +
        2 * Real.pi * (L / (2 * Real.pi)) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ^ 2) - L ^ 2 / (2 * Real.pi)
    field_simp [Real.two_pi_pos.ne']; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma isLegendreCircle_of_integral_sq_beta_eq {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ)
    (heq : (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2) -
      algebraicLength γ unitOuterNormal ^ 2 / (2 * Real.pi) = 0) :
    IsLegendreCircle γ := by
  rw [isLegendreCircle_iff_legendreCurvatureBeta_eq_const hγ]
  set β := legendreCurvatureBeta γ unitOuterNormal
  set c := algebraicLength γ unitOuterNormal / (2 * Real.pi)
  have hβc : Continuous β :=
    hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (β θ - c) ^ 2 = 0 := by
    have hm := integral_sq_sub_mean_eq hβc
    rw [← algebraicLength_def] at hm; rwa [hm]
  intro θ; by_contra hne
  obtain ⟨r, hr, hθr⟩ :=
    (periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hγ).exists_mem_Ico₀
      Real.two_pi_pos θ
  have hpos : 0 < ∫ u in (0 : ℝ)..(2 * Real.pi), (β u - c) ^ 2 :=
    intervalIntegral.integral_pos Real.two_pi_pos ((hβc.sub continuous_const).pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _)
      ⟨r, Ico_subset_Icc_self hr, sq_pos_of_ne_zero (sub_ne_zero.mpr fun hr' ↦ hne (hθr.trans hr'))⟩
  linarith

private lemma nonneg_at_zero_and_deriv_zero_of_antitone_tendsto_zero {g g' : ℝ → ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hle : ∀ t ≥ 0, g' t ≤ 0) (htend : Tendsto g atTop (𝓝 0)) :
    0 ≤ g 0 ∧ (g 0 = 0 → g' 0 = 0) := by
  have hanti : AntitoneOn g (Set.Ici 0) := antitoneOn_Ici_of_hasDerivWithinAt_nonpos hd hle
  have hnn : ∀ t ≥ 0, 0 ≤ g t := fun t ht ↦ le_of_tendsto htend (by
    filter_upwards [Ici_mem_atTop t] with s hs
    exact hanti (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr (ht.trans hs)) hs)
  refine ⟨hnn 0 le_rfl, fun hg0 ↦ ?_⟩
  have hzero : ∀ t ≥ 0, g t = 0 := fun t ht ↦
    le_antisymm (by simpa only [hg0] using hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht)
      (hnn t ht)
  exact UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffOn_Ici 0 0 le_rfl) (hd 0 le_rfl)
    ((hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr (fun s hs ↦ hzero s hs)
      (hzero 0 le_rfl))

private lemma hasDerivWithinAt_length_sq_div {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ algebraicLength (γ s) (ν s) ^ 2 / c) 0 (Set.Ici 0) t :=
  (hasDerivWithinAt_const t (Set.Ici 0) (algebraicLength γ₀ unitOuterNormal ^ 2 / c)).congr
    (fun s hs ↦ by rw [algebraicLength_eq_of_isLengthPreservingUnitFlow hflow hs])
    (by rw [algebraicLength_eq_of_isLengthPreservingUnitFlow hflow ht])

private lemma isDegreeAtMostTwoSupportFun_zero_length_iff {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) (hL : algebraicLength γ unitOuterNormal = 0) :
    IsDegreeAtMostTwoSupportFun (legendreSupportFun γ) ↔
      ∃ a₁ b₁ a₂ b₂ : ℝ, ∀ θ : ℝ, legendreSupportFun γ θ =
        a₁ * Real.cos θ + b₁ * Real.sin θ + a₂ * Real.cos (2 * θ) +
          b₂ * Real.sin (2 * θ) := by
  rw [isDegreeAtMostTwoSupportFun_iff]
  refine ⟨?_, fun ⟨a₁, b₁, a₂, b₂, hp⟩ ↦ ⟨0, a₁, b₁, a₂, b₂, fun θ ↦ by simp only [hp θ, zero_add]⟩⟩
  rintro ⟨a₀, a₁, b₁, a₂, b₂, hp⟩
  obtain ⟨hL_eq, _, _, _⟩ := degreeTwoSupportFun_formulas hγ hp
  have ha0 : a₀ = 0 := by nlinarith [Real.two_pi_pos, hL, hL_eq]
  exact ⟨a₁, b₁, a₂, b₂, fun θ ↦ by simp only [hp θ, ha0, zero_add]⟩

private lemma isLegendreCircle_iff_point_of_length_zero {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) (hL : algebraicLength γ unitOuterNormal = 0) :
    IsLegendreCircle γ ↔ IsLegendrePoint γ := by
  rw [← isLegendreCircle_and_algebraicLength_eq_zero_iff_isLegendrePoint hγ]
  exact ⟨fun h ↦ ⟨h, hL⟩, fun h ↦ h.1⟩

/-! ### 2. Isoperimetric inequality via the length-preserving flow (`thm5_0`) -/

/-- Time derivative of the isoperimetric deficit `U(t) = L(t)² - 4π A(t)` along the
length-preserving unit-`ℓ` flow on `[0, +∞)`. -/
theorem hasDerivWithinAt_U_lengthFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ algebraicLength (γ s) (ν s) ^ 2 - 4 * Real.pi * algebraicArea (γ s))
      (-4 * Real.pi * ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
        algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi)))
      (Set.Ici 0) t := by
  have hdL : HasDerivWithinAt (fun s ↦ algebraicLength (γ s) (ν s) ^ 2) 0 (Set.Ici 0) t := by
    simpa only [div_one] using hasDerivWithinAt_length_sq_div hflow 1 ht
  exact (hdL.sub ((hasDerivWithinAt_algebraicArea_lengthFlow hflow ht).const_mul
    (4 * Real.pi))).congr_deriv (by ring)

/-- Isoperimetric inequality `L² - 4π A ≥ 0` and circle rigidity for closed unit-`ℓ` Legendre
curves, proved via the length-preserving inverse curvature flow. -/
theorem thm5_0 {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    0 ≤ algebraicLength γ unitOuterNormal ^ 2 - 4 * Real.pi * algebraicArea γ ∧
      (algebraicLength γ unitOuterNormal ^ 2 - 4 * Real.pi * algebraicArea γ = 0 ↔
        IsLegendreCircle γ) := by
  obtain ⟨γu, hflow, _, _, _⟩ := exists_isLengthPreservingUnitFlow hγ
  let νu : ℝ → ℝ → ℝ² := fun _ ↦ unitOuterNormal
  let U : ℝ → ℝ := fun s ↦ algebraicLength (γu s) (νu s) ^ 2 - 4 * Real.pi * algebraicArea (γu s)
  obtain ⟨hL_const, _, hA'_nn, _⟩ := jx_1 hflow
  have hγ0 : γu 0 = γ :=
    (isGaugeFixedLegendreFlow_iff.mp (isLengthPreservingUnitFlow_iff.mp hflow)).2.2.2.1
  have hUtend : Tendsto U atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := algebraicLength γ unitOuterNormal ^ 2)).sub
      ((tendsto_algebraicArea_of_isLengthPreservingUnitFlow hflow).const_mul (4 * Real.pi))
    have h0 : algebraicLength γ unitOuterNormal ^ 2 -
        4 * Real.pi * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi)) = 0 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [h0] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
    dsimp only [U, νu]; rw [hL_const s hs]
  obtain ⟨hnn, hderiv0⟩ := nonneg_at_zero_and_deriv_zero_of_antitone_tendsto_zero
    (fun s hs ↦ hasDerivWithinAt_U_lengthFlow hflow hs)
    (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (hA'_nn s hs)) hUtend
  simp only [hγ0] at hnn hderiv0
  refine ⟨hnn, ⟨fun heq ↦ ?_, fun hcirc ↦ ?_⟩⟩
  · have hzero : (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2) -
        algebraicLength γ unitOuterNormal ^ 2 / (2 * Real.pi) = 0 :=
      (mul_eq_zero.mp (hderiv0 heq)).resolve_left (by linarith [Real.pi_pos])
    exact isLegendreCircle_of_integral_sq_beta_eq hγ hzero
  · rw [(circle_invariants hγ hcirc).1]; field_simp [Real.pi_ne_zero]; ring

/-! ### 3. One-parameter `L²`-curvature inequality and zero-length corollary (`pro5_1`, `cor5_2`) -/

/-- Time derivative of `∫₀^{2π} β(θ, t)² dθ` along the length-preserving unit-`ℓ` flow on
`[0, +∞)`. -/
theorem hasDerivWithinAt_integral_sq_legendreCurvatureBeta_lengthFlow {γ₀ : ℝ → ℝ²}
    {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ s) (ν s) θ ^ 2)
      ((-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) +
        2 * ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
          algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi)))
      (Set.Ici 0) t := by
  have hg := isGaugeFixedLegendreFlow_iff.mp (isLengthPreservingUnitFlow_iff.mp hflow)
  have hB2 : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ legendreCurvatureBeta (γ s) (ν s) θ ^ 2)
      (Set.Ici 0 ×ˢ Set.univ) :=
    (contDiffOn_legendreCurvatureBeta_of_contDiffOn_Ici hg.1 hg.2.1).pow 2
  have hd := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hB2
    (H_t := fun s θ ↦ 2 * legendreCurvatureBeta (γ s) (ν s) θ *
      (iteratedDeriv 2 (legendreCurvatureBeta (γ s) (ν s)) θ + legendreCurvatureBeta (γ s) (ν s) θ -
        lengthNonlocalTerm (γ s) (ν s)))
    (fun s hs θ ↦ ((hasDerivWithinAt_legendreCurvatureBeta_of_isNonlocalUnitFlow
      hflow.isNonlocalUnitFlow hs θ).pow 2).congr_deriv (by ring)) ht
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_length hflow ht
  have hβ_cd := hνt ▸ hclosed.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ
  have hβ_per := hνt ▸ periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hclosed
  obtain ⟨_, hβ'⟩ := contDiff_infty_iff_deriv.mp hβ_cd
  obtain ⟨_, hβ''⟩ := contDiff_infty_iff_deriv.mp hβ'
  have hβ_cont := hβ_cd.continuous
  have hβ'_cont := hβ'.continuous
  have hibp := integral_two_pi_iteratedDeriv_mul_add_eq_zero hβ_cd hβ_per
  have hc1 : Continuous fun θ ↦ 2 * (legendreCurvatureBeta (γ t) (ν t) θ *
      deriv (deriv (legendreCurvatureBeta (γ t) (ν t))) θ +
        deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) := by
    have := hβ''.continuous; fun_prop
  have hc2 : Continuous fun θ ↦ 2 * (legendreCurvatureBeta (γ t) (ν t) θ ^ 2 -
      deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 -
      lengthNonlocalTerm (γ t) (ν t) * legendreCurvatureBeta (γ t) (ν t) θ) := by fun_prop
  refine hd.congr_deriv ?_
  simp_rw [show ∀ θ, 2 * legendreCurvatureBeta (γ t) (ν t) θ *
      (iteratedDeriv 2 (legendreCurvatureBeta (γ t) (ν t)) θ + legendreCurvatureBeta (γ t) (ν t) θ -
        lengthNonlocalTerm (γ t) (ν t)) =
      2 * (legendreCurvatureBeta (γ t) (ν t) θ *
          deriv (deriv (legendreCurvatureBeta (γ t) (ν t))) θ +
        deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) +
      2 * (legendreCurvatureBeta (γ t) (ν t) θ ^ 2 -
          deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2 -
        lengthNonlocalTerm (γ t) (ν t) * legendreCurvatureBeta (γ t) (ν t) θ) from fun θ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; ring]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hibp, mul_zero, zero_add,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, ← algebraicLength_def, lengthNonlocalTerm_def]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Time derivative of `W(t) = ∫ β² - 2 A - τ (L² / (4π) - A)` along the length-preserving
unit-`ℓ` flow on `[0, +∞)`. -/
theorem hasDerivWithinAt_W_lengthFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ s) (ν s) θ ^ 2) -
        2 * algebraicArea (γ s) -
        τ * (algebraicLength (γ s) (ν s) ^ 2 / (4 * Real.pi) - algebraicArea (γ s)))
      ((-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) +
        τ * ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
          algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi)))
      (Set.Ici 0) t := by
  have hdB2 := hasDerivWithinAt_integral_sq_legendreCurvatureBeta_lengthFlow hflow ht
  have hdA := hasDerivWithinAt_algebraicArea_lengthFlow hflow ht
  have hdL := hasDerivWithinAt_length_sq_div hflow (4 * Real.pi) ht
  exact ((hdB2.sub (hdA.const_mul 2)).sub ((hdL.sub hdA).const_mul τ)).congr_deriv (by ring)

/-- Wirtinger upper bound `W'(t) ≤ (τ - 8) A'(t)` along the length-preserving unit-`ℓ` flow on
`[0, +∞)`. -/
theorem deriv_W_le_lengthFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) +
      τ * ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
        algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi)) ≤
      (τ - 8) * ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
        algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi)) := by
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_length hflow ht
  have hw := four_mul_integral_sq_legendreCurvatureBeta_sub_le hclosed
  have hmean := integral_sq_sub_mean_eq
    hclosed.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
  rw [← algebraicLength_def, ← lengthNonlocalTerm_def] at hmean
  rw [hmean] at hw; rw [hνt]; linarith

/-- One-parameter `L²`-curvature geometric inequality for closed unit-`ℓ` Legendre curves
(`τ ≤ 8`), with sharp circle rigidity (`τ < 8`) and degree-`≤ 2` support rigidity (`τ = 8`). -/
theorem pro5_1 {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) {τ : ℝ} (hτ : τ ≤ 8) :
    2 * algebraicArea γ +
        τ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2 ∧
    (IsLegendreCircle γ →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2 =
        2 * algebraicArea γ +
          τ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ)) ∧
    (τ < 8 →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2 =
        2 * algebraicArea γ +
          τ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) ↔
        IsLegendreCircle γ)) ∧
    (τ = 8 →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2 =
        2 * algebraicArea γ +
          τ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) ↔
        IsDegreeAtMostTwoSupportFun (legendreSupportFun γ))) := by
  obtain ⟨γu, hflow, _, _, _⟩ := exists_isLengthPreservingUnitFlow hγ
  let νu : ℝ → ℝ → ℝ² := fun _ ↦ unitOuterNormal
  let W : ℝ → ℝ := fun s ↦
    (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γu s) (νu s) θ ^ 2) -
      2 * algebraicArea (γu s) -
      τ * (algebraicLength (γu s) (νu s) ^ 2 / (4 * Real.pi) - algebraicArea (γu s))
  obtain ⟨hL_const, _, hA'_nn, _⟩ := jx_1 hflow
  have hγ0 : γu 0 = γ :=
    (isGaugeFixedLegendreFlow_iff.mp (isLengthPreservingUnitFlow_iff.mp hflow)).2.2.2.1
  have hW_tend : Tendsto W atTop (𝓝 0) := by
    have hB2 := tendsto_integral_sq_beta_of_isLengthPreservingUnitFlow hflow
    have hA := tendsto_algebraicArea_of_isLengthPreservingUnitFlow hflow
    have hconst : Tendsto (fun _ : ℝ ↦ algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi))
        atTop (𝓝 (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi))) := tendsto_const_nhds
    have hcomb := (hB2.sub (hA.const_mul 2)).sub ((hconst.sub hA).const_mul τ)
    have h0 : algebraicLength γ unitOuterNormal ^ 2 / (2 * Real.pi) -
        2 * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi)) -
        τ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) -
          algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi)) = 0 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [h0] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
    dsimp only [W, νu]; rw [hL_const s hs]
  obtain ⟨hnn, hderiv0⟩ := nonneg_at_zero_and_deriv_zero_of_antitone_tendsto_zero
    (fun s hs ↦ hasDerivWithinAt_W_lengthFlow hflow τ hs)
    (fun s hs ↦ (deriv_W_le_lengthFlow hflow τ hs).trans
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hA'_nn s hs)))
    hW_tend
  have hcirc_eq : IsLegendreCircle γ →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2 =
        2 * algebraicArea γ +
          τ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) := by
    intro hcirc; obtain ⟨hA, hB2, _⟩ := circle_invariants hγ hcirc; rw [hA, hB2]; ring
  simp only [hγ0] at hnn hderiv0
  refine ⟨by linarith, hcirc_eq, fun hlt ↦ ⟨fun heq ↦ ?_, hcirc_eq⟩, fun h8 ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hW'0 : (-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2) +
        τ * ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2) -
          algebraicLength γ unitOuterNormal ^ 2 / (2 * Real.pi)) = 0 := hderiv0 (by linarith)
    have hle := deriv_W_le_lengthFlow hflow τ le_rfl
    have hA'0_nn := hA'_nn 0 le_rfl
    simp only [hγ0] at hle hA'0_nn
    exact isLegendreCircle_of_integral_sq_beta_eq hγ (by nlinarith)
  · have hW'0 := hderiv0 (by linarith)
    have heq4 : 4 * ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          legendreCurvatureBeta γ unitOuterNormal θ ^ 2) -
        algebraicLength γ unitOuterNormal ^ 2 / (2 * Real.pi)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 := by
      rw [h8] at hW'0; linarith
    have hmean := integral_sq_sub_mean_eq
      hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
    rw [← algebraicLength_def, ← lengthNonlocalTerm_def] at hmean
    rw [← hmean] at heq4
    exact (four_mul_integral_sq_legendreCurvatureBeta_sub_eq_iff hγ).mp heq4
  · rintro hdeg
    obtain ⟨a₀, a₁, b₁, a₂, b₂, hp⟩ := isDegreeAtMostTwoSupportFun_iff.mp hdeg
    obtain ⟨hL, hA, hB2, _⟩ := degreeTwoSupportFun_formulas hγ hp
    rw [h8, hL, hA, hB2]; field_simp [Real.pi_ne_zero]; ring

/-- Zero-length specialization of `pro5_1` (`τ ≤ 6`): `∫₀^{2π} β² dθ + τ A ≥ 0`, with point
rigidity for `τ < 6` and zero-mean degree-`≤ 2` support rigidity for `τ = 6`. -/
theorem cor5_2 {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ)
    (hL : algebraicLength γ unitOuterNormal = 0) {τ : ℝ} (hτ : τ ≤ 6) :
    0 ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2) +
        τ * algebraicArea γ ∧
    (IsLegendrePoint γ →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2) +
        τ * algebraicArea γ = 0) ∧
    (τ < 6 →
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2) +
        τ * algebraicArea γ = 0 ↔ IsLegendrePoint γ)) ∧
    (τ = 6 →
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2) +
        τ * algebraicArea γ = 0 ↔
        ∃ a₁ b₁ a₂ b₂ : ℝ, ∀ θ : ℝ, legendreSupportFun γ θ =
          a₁ * Real.cos θ + b₁ * Real.sin θ + a₂ * Real.cos (2 * θ) +
            b₂ * Real.sin (2 * θ))) := by
  obtain ⟨hineq, hcirc_eq, hlt, h8⟩ := pro5_1 hγ (τ := τ + 2) (by linarith)
  have hrhs : 2 * algebraicArea γ +
      (τ + 2) * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) =
      -(τ * algebraicArea γ) := by rw [hL]; ring
  rw [hrhs] at hineq hcirc_eq hlt h8
  have hpt_iff := isLegendreCircle_iff_point_of_length_zero hγ hL
  refine ⟨by linarith, fun hpt ↦ by linarith [hcirc_eq (hpt_iff.mpr hpt)], fun hτlt ↦ ?_,
    fun hτ6 ↦ ?_⟩
  · have hiff := hlt (by linarith)
    rw [hpt_iff] at hiff; rw [add_eq_zero_iff_eq_neg, hiff]
  · have hiff := h8 (by linarith)
    rw [isDegreeAtMostTwoSupportFun_zero_length_iff hγ hL] at hiff
    rw [add_eq_zero_iff_eq_neg, hiff]

/-! ### 4. Gradient-curvature inequality and zero-length corollary (`thm_j1`, `cor5_3`) -/

/-- Time derivative of `V(t) = ∫ β_θ² - ξ (L² / (4π) - A)` along the length-preserving unit-`ℓ`
flow on `[0, +∞)`. -/
theorem hasDerivWithinAt_V_lengthFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) (ξ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ s) (ν s)) θ ^ 2) -
        ξ * (algebraicLength (γ s) (ν s) ^ 2 / (4 * Real.pi) - algebraicArea (γ s)))
      ((-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          iteratedDeriv 2 (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) +
        2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) +
        ξ * ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
          algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi)))
      (Set.Ici 0) t := by
  have hd1 :=
    hasDerivWithinAt_integral_sq_iteratedDeriv_legendreCurvatureBeta hflow.isNonlocalUnitFlow
      (i := 1) le_rfl ht
  simp_rw [iteratedDeriv_one, show (1 + 1 : ℕ) = 2 from rfl] at hd1
  have hdA := hasDerivWithinAt_algebraicArea_lengthFlow hflow ht
  have hdL := hasDerivWithinAt_length_sq_div hflow (4 * Real.pi) ht
  exact (hd1.sub ((hdL.sub hdA).const_mul ξ)).congr_deriv (by ring)

/-- Higher-order Wirtinger upper bound `V'(t) ≤ (ξ - 24) A'(t)` along the length-preserving
unit-`ℓ` flow on `[0, +∞)`. -/
theorem deriv_V_le_lengthFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsLengthPreservingUnitFlow γ₀ γ ν) (ξ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (-2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        iteratedDeriv 2 (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) +
      2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γ t) (ν t)) θ ^ 2) +
      ξ * ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
        algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi)) ≤
      (ξ - 24) * ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
        algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi)) := by
  obtain ⟨hνt, hclosed⟩ := closedCurve_of_length hflow ht
  have hw1 := four_mul_integral_sq_legendreCurvatureBeta_sub_le hclosed
  have hw2 := four_mul_integral_sq_iteratedDeriv_legendreCurvatureBeta_le hclosed (i := 1) le_rfl
  rw [iteratedDeriv_one, show (1 + 1 : ℕ) = 2 from rfl] at hw2
  have hmean := integral_sq_sub_mean_eq
    hclosed.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
  rw [← algebraicLength_def, ← lengthNonlocalTerm_def] at hmean
  rw [hmean] at hw1; rw [hνt]; linarith

/-- Gradient-curvature geometric inequality `∫₀^{2π} β_θ² dθ ≥ ξ (L² / (4π) - A)` for closed
unit-`ℓ` Legendre curves (`ξ ≤ 24`), with sharp circle rigidity (`ξ < 24`) and degree-`≤ 2`
support rigidity (`ξ = 24`). -/
theorem thm_j1 {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) {ξ : ℝ} (hξ : ξ ≤ 24) :
    ξ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 ∧
    (IsLegendreCircle γ →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 =
        ξ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ)) ∧
    (ξ < 24 →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 =
        ξ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) ↔
        IsLegendreCircle γ)) ∧
    (ξ = 24 →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 =
        ξ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) ↔
        IsDegreeAtMostTwoSupportFun (legendreSupportFun γ))) := by
  obtain ⟨γu, hflow, _, _, _⟩ := exists_isLengthPreservingUnitFlow hγ
  let νu : ℝ → ℝ → ℝ² := fun _ ↦ unitOuterNormal
  let V : ℝ → ℝ := fun s ↦
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta (γu s) (νu s)) θ ^ 2) -
      ξ * (algebraicLength (γu s) (νu s) ^ 2 / (4 * Real.pi) - algebraicArea (γu s))
  obtain ⟨hL_const, _, hA'_nn, _⟩ := jx_1 hflow
  have hγ0 : γu 0 = γ :=
    (isGaugeFixedLegendreFlow_iff.mp (isLengthPreservingUnitFlow_iff.mp hflow)).2.2.2.1
  have hV_tend : Tendsto V atTop (𝓝 0) := by
    have hB' := tendsto_integral_sq_deriv_beta_of_isLengthPreservingUnitFlow hflow
    have hA := tendsto_algebraicArea_of_isLengthPreservingUnitFlow hflow
    have hconst : Tendsto (fun _ : ℝ ↦ algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi))
        atTop (𝓝 (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi))) := tendsto_const_nhds
    have hcomb := hB'.sub ((hconst.sub hA).const_mul ξ)
    rw [show (0 : ℝ) - ξ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) -
        algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi)) = 0 by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
    dsimp only [V, νu]; rw [hL_const s hs]
  obtain ⟨hnn, hderiv0⟩ := nonneg_at_zero_and_deriv_zero_of_antitone_tendsto_zero
    (fun s hs ↦ hasDerivWithinAt_V_lengthFlow hflow ξ hs)
    (fun s hs ↦ (deriv_V_le_lengthFlow hflow ξ hs).trans
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hA'_nn s hs)))
    hV_tend
  have hcirc_eq : IsLegendreCircle γ →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 =
        ξ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) := by
    intro hcirc; obtain ⟨hA, _, hB'2⟩ := circle_invariants hγ hcirc; rw [hA, hB'2]; ring
  simp only [hγ0] at hnn hderiv0
  refine ⟨by linarith, hcirc_eq, fun hlt ↦ ⟨fun heq ↦ ?_, hcirc_eq⟩, fun h24 ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hV'0 := hderiv0 (by linarith)
    have hle := deriv_V_le_lengthFlow hflow ξ le_rfl
    have hA'0_nn := hA'_nn 0 le_rfl
    simp only [hγ0] at hle hA'0_nn
    exact isLegendreCircle_of_integral_sq_beta_eq hγ (by nlinarith)
  · have hV'0 := hderiv0 (by linarith)
    rw [h24] at hV'0
    have hw1 := four_mul_integral_sq_legendreCurvatureBeta_sub_le hγ
    have hw2 := four_mul_integral_sq_iteratedDeriv_legendreCurvatureBeta_le hγ (i := 1) le_rfl
    rw [iteratedDeriv_one, show (1 + 1 : ℕ) = 2 from rfl] at hw2
    have hmean := integral_sq_sub_mean_eq
      hγ.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous
    rw [← algebraicLength_def, ← lengthNonlocalTerm_def] at hmean
    rw [hmean] at hw1
    have heq4 : 4 * ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          legendreCurvatureBeta γ unitOuterNormal θ ^ 2) -
          algebraicLength γ unitOuterNormal ^ 2 / (2 * Real.pi)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2 := by
      linarith
    rw [← hmean] at heq4
    exact (four_mul_integral_sq_legendreCurvatureBeta_sub_eq_iff hγ).mp heq4
  · rintro hdeg
    obtain ⟨a₀, a₁, b₁, a₂, b₂, hp⟩ := isDegreeAtMostTwoSupportFun_iff.mp hdeg
    obtain ⟨hL, hA, _, hB'2⟩ := degreeTwoSupportFun_formulas hγ hp
    rw [h24, hL, hA, hB'2]; field_simp [Real.pi_ne_zero]; ring

/-- Zero-length specialization of `thm_j1` (`ξ ≤ 24`): `∫₀^{2π} β_θ² dθ + ξ A ≥ 0`, with point
rigidity for `ξ < 24` and zero-mean degree-`≤ 2` support rigidity for `ξ = 24`. -/
theorem cor5_3 {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ)
    (hL : algebraicLength γ unitOuterNormal = 0) {ξ : ℝ} (hξ : ξ ≤ 24) :
    0 ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2) +
        ξ * algebraicArea γ ∧
    (IsLegendrePoint γ →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2) +
        ξ * algebraicArea γ = 0) ∧
    (ξ < 24 →
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2) +
        ξ * algebraicArea γ = 0 ↔ IsLegendrePoint γ)) ∧
    (ξ = 24 →
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2) +
        ξ * algebraicArea γ = 0 ↔
        ∃ a₁ b₁ a₂ b₂ : ℝ, ∀ θ : ℝ, legendreSupportFun γ θ =
          a₁ * Real.cos θ + b₁ * Real.sin θ + a₂ * Real.cos (2 * θ) +
            b₂ * Real.sin (2 * θ))) := by
  obtain ⟨hineq, hcirc_eq, hlt, h24⟩ := thm_j1 hγ hξ
  have hrhs : ξ * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) =
      -(ξ * algebraicArea γ) := by rw [hL]; ring
  rw [hrhs] at hineq hcirc_eq hlt h24
  have hpt_iff := isLegendreCircle_iff_point_of_length_zero hγ hL
  refine ⟨by linarith, fun hpt ↦ by linarith [hcirc_eq (hpt_iff.mpr hpt)], fun hξlt ↦ ?_,
    fun hξ24 ↦ ?_⟩
  · have hiff := hlt hξlt
    rw [hpt_iff] at hiff; rw [add_eq_zero_iff_eq_neg, hiff]
  · have hiff := h24 hξ24
    rw [isDegreeAtMostTwoSupportFun_zero_length_iff hγ hL] at hiff
    rw [add_eq_zero_iff_eq_neg, hiff]

/-! ### 5. Section 1.2 geometric inequalities (`eqn_in_0`–`eqn_in_3`) -/

/-- Isoperimetric inequality `L² - 4π A ≥ 0` with circle equality characterization. -/
theorem eqn_in_0 {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    0 ≤ algebraicLength γ unitOuterNormal ^ 2 - 4 * Real.pi * algebraicArea γ ∧
      (algebraicLength γ unitOuterNormal ^ 2 - 4 * Real.pi * algebraicArea γ = 0 ↔
        IsLegendreCircle γ) :=
  thm5_0 hγ

/-- `L²`-curvature area inequality `∫₀^{2π} β² dθ - 2 A ≥ 0` with circle equality
characterization. -/
theorem eqn_in_1 {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    0 ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2) -
        2 * algebraicArea γ ∧
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2) -
        2 * algebraicArea γ = 0 ↔ IsLegendreCircle γ) := by
  obtain ⟨hineq, _, hlt, _⟩ := pro5_1 hγ (τ := 0) (by norm_num)
  have hiff := hlt (by norm_num)
  simp only [zero_mul, add_zero, sub_nonneg, sub_eq_zero] at hineq hiff ⊢
  exact ⟨hineq, hiff⟩

/-- Sharp `L²`-curvature isoperimetric inequality `∫₀^{2π} β² dθ - 2 A - 8 (L² / (4π) - A) ≥ 0`
with degree-`≤ 2` support equality characterization. -/
theorem eqn_in_2 {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    0 ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2) -
        2 * algebraicArea γ -
        8 * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) ∧
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ unitOuterNormal θ ^ 2) -
        2 * algebraicArea γ -
        8 * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) = 0 ↔
        IsDegreeAtMostTwoSupportFun (legendreSupportFun γ)) := by
  obtain ⟨hineq, _, _, h8⟩ := pro5_1 hγ (τ := 8) le_rfl
  have hiff := h8 rfl
  refine ⟨by linarith, ?_⟩
  rw [← hiff, sub_eq_zero, sub_eq_iff_eq_add]; ring_nf

/-- Sharp gradient-curvature isoperimetric inequality
`(1 / 12) ∫₀^{2π} β'² dθ - 2 (L² / (4π) - A) ≥ 0` with degree-`≤ 2` support equality
characterization. -/
theorem eqn_in_3 {γ : ℝ → ℝ²} (hγ : IsClosedUnitLegendreCurve γ) :
    0 ≤ (1 / 12 : ℝ) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2) -
        2 * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) ∧
      ((1 / 12 : ℝ) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (legendreCurvatureBeta γ unitOuterNormal) θ ^ 2) -
        2 * (algebraicLength γ unitOuterNormal ^ 2 / (4 * Real.pi) - algebraicArea γ) = 0 ↔
        IsDegreeAtMostTwoSupportFun (legendreSupportFun γ)) := by
  obtain ⟨hineq, _, _, h24⟩ := thm_j1 hγ (ξ := 24) le_rfl
  have hiff := h24 rfl
  refine ⟨by linarith, ?_⟩
  rw [← hiff]; constructor <;> intro h <;> linarith

end Papers.arxiv_2404_11872
