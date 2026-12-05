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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Flow Definitions, Area-Sign Examples, and Evolution Equations (`arXiv:2404.11872`)

Foundational flow definitions, concrete area-sign examples, `[0, +∞)` calculus infrastructure, and
Section 2 evolution equations for length-preserving and area-preserving inverse curvature flows of
planar `ℓ`-convex Legendre curves with singularities (`arXiv:2404.11872`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Concrete closed unit-`ℓ` Legendre curve area-sign examples:
  `fig1_posAreaSupportFun`, `fig1_posArea_curve`, `fig1_zeroAreaSupportFun`, `fig1_zeroArea_curve`,
  `fig1_negAreaSupportFun`, `fig1_negArea_curve`, `fig1_astroidSupportFun`, `fig1_astroid_curve`,
  `remark1_2_zeroAreaZeroLength`, `remark1_2_negAreaZeroLength`.
* Smooth `C^∞` convergence and Legendre flow predicates:
  `TendstoInCInfty`, `IsGeneralLegendreFlow`, `IsGaugeFixedLegendreFlow`, `areaNonlocalTerm`,
  `invariantAreaNonlocalTerm`, `lengthNonlocalTerm`, `IsNonlocalUnitFlow`,
  `IsAreaPreservingUnitFlow`, `IsLengthPreservingUnitFlow`, `IsAreaPreservingModelFlow`,
  `IsLengthPreservingModelFlow`, `IsUnnormalizedAreaModelFlow`, `IsUnnormalizedLengthModelFlow`.
* Reusable `[0, +∞)` calculus and mixed-partial helpers:
  `hasDerivWithinAt_Ici_of_hasDerivAt_Ioi`, `eq_on_Ici_of_hasDerivWithinAt_zero`,
  `antitoneOn_Ici_of_hasDerivWithinAt_nonpos`, `monotoneOn_Ici_of_hasDerivWithinAt_nonneg`,
  `le_mul_exp_of_hasDerivWithinAt_le`, `contDiff_slice_of_contDiffOn_Ici`,
  `contDiffOn_time_slice_of_contDiffOn_Ici`, `contDiffOn_deriv_of_contDiffOn_Ici`,
  `contDiffOn_iteratedDeriv_of_contDiffOn_Ici`, `hasDerivAt_deriv_of_contDiffOn_Ici`,
  `hasDerivWithinAt_deriv_of_contDiffOn_Ici`, `hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici`.
* Frame and support-function evolution equations:
  `nu_eq_initial_of_isGaugeFixedLegendreFlow`, `eqn2_10`, `eqn2_11`, `eqn2_12`,
  `isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow`, `eqn2_6`, `eqn2_7`, `eqn2_8`,
  `eqn2_9`, `lem2_1`.

## Source correspondence (`l-convex-2.tex`)

* Section 1.1 Figure 1 (`\label{fig1-1}`–`\label{fig1-4}`) and Remark 1.2:
  `fig1_posAreaSupportFun`–`fig1_astroid_curve`, `remark1_2_zeroAreaZeroLength`,
  `remark1_2_negAreaZeroLength`.
* Section 1.2 & Section 2 (`\eqref{model}`, `\eqref{yl}`, `\eqref{jh}`, `\eqref{jh2}`,
  `\eqref{jh1}`): `TendstoInCInfty`, `IsGeneralLegendreFlow`–`IsUnnormalizedLengthModelFlow`.
* Section 2 (`\eqref{eqn2.10}`–`\eqref{eqn2.12}`, Lemma 2.1 `\label{lem2.1}`
  `\eqref{eqn2.6}`–`\eqref{eqn2.9}`): `nu_eq_initial_of_isGaugeFixedLegendreFlow`,
  `eqn2_10`–`eqn2_12`, `eqn2_6`–`eqn2_9`, `lem2_1`.
-/

public section

namespace Papers.arxiv_2404_11872

open Geometry MeasureTheory Set Filter intervalIntegral
open scoped ContDiff InnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Area-sign examples for closed unit-`ℓ` Legendre curves -/

private lemma deriv_eq_of_eq {f g : ℝ → ℝ} {f' θ : ℝ} (hd : HasDerivAt g f' θ)
    (hfg : ∀ s, f s = g s) : deriv f θ = f' := by
  rw [funext hfg]; exact hd.deriv

private lemma integral_two_pi_eq_sub (F f : ℝ → ℝ) (hF : ∀ θ, HasDerivAt F (f θ) θ)
    (hf : Continuous f) : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = F (2 * Real.pi) - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF θ) (hf.intervalIntegrable _ _)

private lemma hasDerivAt_cos_two_mul (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (2 * s)) (-2 * Real.sin (2 * θ)) θ :=
  ((Real.hasDerivAt_cos (2 * θ)).scomp θ ((hasDerivAt_id θ).const_mul (2 : ℝ)) :
    HasDerivAt (fun s ↦ Real.cos (2 * s)) _ θ).congr_deriv (by ring)

private lemma hasDerivAt_sin_two_mul (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (2 * s)) (2 * Real.cos (2 * θ)) θ :=
  ((Real.hasDerivAt_sin (2 * θ)).scomp θ ((hasDerivAt_id θ).const_mul (2 : ℝ)) :
    HasDerivAt (fun s ↦ Real.sin (2 * s)) _ θ).congr_deriv (by ring)

private lemma hasDerivAt_cos_four_mul (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (4 * s)) (-4 * Real.sin (4 * θ)) θ :=
  ((Real.hasDerivAt_cos (4 * θ)).scomp θ ((hasDerivAt_id θ).const_mul (4 : ℝ)) :
    HasDerivAt (fun s ↦ Real.cos (4 * s)) _ θ).congr_deriv (by ring)

private lemma hasDerivAt_sin_four_mul (θ : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (4 * s)) (4 * Real.cos (4 * θ)) θ :=
  ((Real.hasDerivAt_sin (4 * θ)).scomp θ ((hasDerivAt_id θ).const_mul (4 : ℝ)) :
    HasDerivAt (fun s ↦ Real.sin (4 * s)) _ θ).congr_deriv (by ring)

private lemma sin_cos_multiples_two_pi :
    Real.sin (2 * (2 * Real.pi)) = 0 ∧ Real.cos (2 * (2 * Real.pi)) = 1 ∧
      Real.sin (4 * (2 * Real.pi)) = 0 ∧ Real.cos (4 * (2 * Real.pi)) = 1 := by
  have h2 : 2 * (2 * Real.pi) = 0 + 2 * Real.pi + 2 * Real.pi := by ring
  have h4 : 4 * (2 * Real.pi) = 0 + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi := by
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_zero]
  · rw [h2, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_zero]
  · rw [h4, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi,
      Real.sin_zero]
  · rw [h4, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi,
      Real.cos_zero]

private lemma degreeTwoSupportFun_invariants (a₀ a₁ b₁ a₂ b₂ : ℝ) {p : ℝ → ℝ}
    (hp : ∀ θ, p θ = a₀ + a₁ * Real.cos θ + b₁ * Real.sin θ +
      a₂ * Real.cos (2 * θ) + b₂ * Real.sin (2 * θ)) :
    IsClosedUnitLegendreCurve (curveOfSupportFun p) ∧
      algebraicLength (curveOfSupportFun p) unitOuterNormal = 2 * Real.pi * a₀ ∧
      algebraicArea (curveOfSupportFun p) =
        Real.pi * a₀ ^ 2 - (3 * Real.pi / 2) * (a₂ ^ 2 + b₂ ^ 2) := by
  obtain ⟨hs2, hc2, hs4, hc4⟩ := sin_cos_multiples_two_pi
  have hp_smooth : ContDiff ℝ ∞ p := by rw [funext hp]; fun_prop
  have hp_per : Function.Periodic p (2 * Real.pi) := fun θ ↦ by
    rw [hp (θ + 2 * Real.pi), hp θ, show 2 * (θ + 2 * Real.pi) =
        2 * θ + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hclosed := isClosedUnitLegendreCurve_curveOfSupportFun hp_smooth hp_per
  let q : ℝ → ℝ := fun θ ↦ a₀ + a₂ * Real.cos (2 * θ) + b₂ * Real.sin (2 * θ)
  have hq_smooth : ContDiff ℝ ∞ q := by simp only [q]; fun_prop
  have hq_per : Function.Periodic q (2 * Real.pi) := fun θ ↦ by
    simp only [q]; rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hq_closed := isClosedUnitLegendreCurve_curveOfSupportFun hq_smooth hq_per
  have hq_d1 : deriv q = fun θ ↦ -2 * a₂ * Real.sin (2 * θ) + 2 * b₂ * Real.cos (2 * θ) :=
    funext fun θ ↦ by
      have hd := ((hasDerivAt_const θ a₀).add ((hasDerivAt_cos_two_mul θ).const_mul a₂)).add
        ((hasDerivAt_sin_two_mul θ).const_mul b₂)
      rw [deriv_eq_of_eq hd (fun s ↦ by dsimp [q])]; ring
  have hp_d1 : ∀ θ, deriv p θ = deriv q θ - a₁ * Real.sin θ + b₁ * Real.cos θ := fun θ ↦ by
    have hd := ((((hasDerivAt_const θ a₀).add ((Real.hasDerivAt_cos θ).const_mul a₁)).add
      ((Real.hasDerivAt_sin θ).const_mul b₁)).add ((hasDerivAt_cos_two_mul θ).const_mul a₂)).add
      ((hasDerivAt_sin_two_mul θ).const_mul b₂)
    rw [deriv_eq_of_eq hd hp, hq_d1]; ring
  let v : ℝ² := WithLp.toLp 2 ![a₁, b₁]
  have hcurve_shift : ∀ θ, curveOfSupportFun q θ = curveOfSupportFun p θ - v := fun θ ↦ by
    rw [curveOfSupportFun_def, curveOfSupportFun_def, hp θ, hp_d1 θ, hq_d1, unitOuterNormal_def,
      unitTangent_def]
    ext i
    fin_cases i
    · simp only [q, v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
        Fin.isValue, Matrix.cons_val_zero]
      linear_combination -a₁ * Real.cos_sq_add_sin_sq θ
    · simp only [q, v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one,
        Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination -b₁ * Real.cos_sq_add_sin_sq θ
  have hL : algebraicLength (curveOfSupportFun p) unitOuterNormal = 2 * Real.pi * a₀ := by
    rw [← algebraicLength_sub_const (curveOfSupportFun p) unitOuterNormal v,
      ← funext hcurve_shift, algebraicLength_eq_integral_supportFun hq_closed,
      legendreSupportFun_curveOfSupportFun,
      integral_two_pi_eq_sub
        (fun θ ↦ a₀ * θ + (a₂ / 2) * Real.sin (2 * θ) - (b₂ / 2) * Real.cos (2 * θ)) q
        (fun θ ↦ ((((hasDerivAt_id θ).const_mul a₀).add
          ((hasDerivAt_sin_two_mul θ).const_mul (a₂ / 2))).sub
          ((hasDerivAt_cos_two_mul θ).const_mul (b₂ / 2))).congr_deriv (by simp only [q]; ring))
        hq_smooth.continuous]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, hs2, hc2]; ring
  have hA : algebraicArea (curveOfSupportFun p) =
      Real.pi * a₀ ^ 2 - (3 * Real.pi / 2) * (a₂ ^ 2 + b₂ ^ 2) := by
    rw [← algebraicArea_sub_const (hclosed.contDiff.of_le (by decide)) hclosed.periodic v,
      ← funext hcurve_shift, algebraicArea_eq_half_integral_sq_sub_deriv_sq hq_closed,
      legendreSupportFun_curveOfSupportFun, hq_d1]
    dsimp only
    simp_rw [show ∀ θ, q θ ^ 2 - (-2 * a₂ * Real.sin (2 * θ) + 2 * b₂ * Real.cos (2 * θ)) ^ 2 =
        (a₀ ^ 2 - (3 / 2) * (a₂ ^ 2 + b₂ ^ 2)) + 2 * a₀ * a₂ * Real.cos (2 * θ) +
          2 * a₀ * b₂ * Real.sin (2 * θ) + (5 / 2) * (a₂ ^ 2 - b₂ ^ 2) * Real.cos (4 * θ) +
          5 * a₂ * b₂ * Real.sin (4 * θ) from fun θ ↦ by
      simp only [q, show 4 * θ = 2 * (2 * θ) by ring]
      have hcs := Real.cos_sq_add_sin_sq (2 * θ)
      have hc2t : Real.cos (2 * (2 * θ)) = 2 * Real.cos (2 * θ) ^ 2 - 1 := Real.cos_two_mul _
      have hs2t : Real.sin (2 * (2 * θ)) = 2 * Real.sin (2 * θ) * Real.cos (2 * θ) :=
        Real.sin_two_mul _
      rw [hc2t, hs2t]
      linear_combination -(3 / 2) * (a₂ ^ 2 + b₂ ^ 2) * hcs +
        (5 / 2) * (b₂ ^ 2 - a₂ ^ 2) * hcs]
    have hF : ∀ θ, HasDerivAt
        (fun s ↦ (a₀ ^ 2 - (3 / 2) * (a₂ ^ 2 + b₂ ^ 2)) * s + a₀ * a₂ * Real.sin (2 * s) -
          a₀ * b₂ * Real.cos (2 * s) + (5 / 8) * (a₂ ^ 2 - b₂ ^ 2) * Real.sin (4 * s) -
          (5 / 4) * a₂ * b₂ * Real.cos (4 * s))
        ((a₀ ^ 2 - (3 / 2) * (a₂ ^ 2 + b₂ ^ 2)) + 2 * a₀ * a₂ * Real.cos (2 * θ) +
          2 * a₀ * b₂ * Real.sin (2 * θ) + (5 / 2) * (a₂ ^ 2 - b₂ ^ 2) * Real.cos (4 * θ) +
          5 * a₂ * b₂ * Real.sin (4 * θ)) θ := fun θ ↦
      ((((((hasDerivAt_id θ).const_mul (a₀ ^ 2 - (3 / 2) * (a₂ ^ 2 + b₂ ^ 2))).add
        ((hasDerivAt_sin_two_mul θ).const_mul (a₀ * a₂))).sub
        ((hasDerivAt_cos_two_mul θ).const_mul (a₀ * b₂))).add
        ((hasDerivAt_sin_four_mul θ).const_mul ((5 / 8) * (a₂ ^ 2 - b₂ ^ 2)))).sub
        ((hasDerivAt_cos_four_mul θ).const_mul ((5 / 4) * a₂ * b₂))).congr_deriv (by ring)
    rw [integral_two_pi_eq_sub _ _ hF (by fun_prop)]
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, hs2, hc2, hs4, hc4]; ring
  exact ⟨hclosed, hL, hA⟩

/-- Support function `p(θ) = 2 + sin(2θ)` with positive algebraic length and positive algebraic
area. -/
noncomputable def fig1_posAreaSupportFun (θ : ℝ) : ℝ := 2 + Real.sin (2 * θ)

theorem fig1_posAreaSupportFun_def :
    fig1_posAreaSupportFun = fun θ ↦ 2 + Real.sin (2 * θ) := by rfl

@[simp, grind =] theorem fig1_posAreaSupportFun_apply (θ : ℝ) :
    fig1_posAreaSupportFun θ = 2 + Real.sin (2 * θ) := by rfl

/-- Closed unit-`ℓ` Legendre curve for `fig1_posAreaSupportFun` with `L = 4π` and
`A = 5π / 2 > 0`. -/
theorem fig1_posArea_curve :
    IsClosedUnitLegendreCurve (curveOfSupportFun fig1_posAreaSupportFun) ∧
      algebraicLength (curveOfSupportFun fig1_posAreaSupportFun) unitOuterNormal = 4 * Real.pi ∧
      algebraicArea (curveOfSupportFun fig1_posAreaSupportFun) = 5 * Real.pi / 2 ∧
      0 < algebraicArea (curveOfSupportFun fig1_posAreaSupportFun) := by
  obtain ⟨hc, hL, hA⟩ := degreeTwoSupportFun_invariants 2 0 0 0 1 (p := fig1_posAreaSupportFun)
    (fun θ ↦ by simp)
  have hA' : algebraicArea (curveOfSupportFun fig1_posAreaSupportFun) = 5 * Real.pi / 2 := by
    rw [hA]; ring
  exact ⟨hc, by rw [hL]; ring, hA', by rw [hA']; positivity⟩

/-- Support function `p(θ) = √(3 / 2) + sin(2θ)` with positive algebraic length and vanishing
algebraic area. -/
noncomputable def fig1_zeroAreaSupportFun (θ : ℝ) : ℝ := Real.sqrt (3 / 2) + Real.sin (2 * θ)

theorem fig1_zeroAreaSupportFun_def :
    fig1_zeroAreaSupportFun = fun θ ↦ Real.sqrt (3 / 2) + Real.sin (2 * θ) := by rfl

@[simp, grind =] theorem fig1_zeroAreaSupportFun_apply (θ : ℝ) :
    fig1_zeroAreaSupportFun θ = Real.sqrt (3 / 2) + Real.sin (2 * θ) := by rfl

/-- Closed unit-`ℓ` Legendre curve for `fig1_zeroAreaSupportFun` with `L = 2π √(3 / 2) > 0` and
`A = 0`. -/
theorem fig1_zeroArea_curve :
    IsClosedUnitLegendreCurve (curveOfSupportFun fig1_zeroAreaSupportFun) ∧
      algebraicLength (curveOfSupportFun fig1_zeroAreaSupportFun) unitOuterNormal =
        2 * Real.pi * Real.sqrt (3 / 2) ∧
      0 < algebraicLength (curveOfSupportFun fig1_zeroAreaSupportFun) unitOuterNormal ∧
      algebraicArea (curveOfSupportFun fig1_zeroAreaSupportFun) = 0 := by
  obtain ⟨hc, hL, hA⟩ := degreeTwoSupportFun_invariants (Real.sqrt (3 / 2)) 0 0 0 1
    (p := fig1_zeroAreaSupportFun) (fun θ ↦ by simp)
  exact ⟨hc, hL, by rw [hL]; positivity,
    by rw [hA, Real.sq_sqrt (by positivity)]; ring⟩

/-- Support function `p(θ) = 1 / 2 + sin(2θ)` with positive algebraic length and negative
algebraic area. -/
noncomputable def fig1_negAreaSupportFun (θ : ℝ) : ℝ := 1 / 2 + Real.sin (2 * θ)

theorem fig1_negAreaSupportFun_def :
    fig1_negAreaSupportFun = fun θ ↦ 1 / 2 + Real.sin (2 * θ) := by rfl

@[simp, grind =] theorem fig1_negAreaSupportFun_apply (θ : ℝ) :
    fig1_negAreaSupportFun θ = 1 / 2 + Real.sin (2 * θ) := by rfl

/-- Closed unit-`ℓ` Legendre curve for `fig1_negAreaSupportFun` with `L = π > 0` and
`A = -5π / 4 < 0`. -/
theorem fig1_negArea_curve :
    IsClosedUnitLegendreCurve (curveOfSupportFun fig1_negAreaSupportFun) ∧
      algebraicLength (curveOfSupportFun fig1_negAreaSupportFun) unitOuterNormal = Real.pi ∧
      0 < algebraicLength (curveOfSupportFun fig1_negAreaSupportFun) unitOuterNormal ∧
      algebraicArea (curveOfSupportFun fig1_negAreaSupportFun) = -5 * Real.pi / 4 ∧
      algebraicArea (curveOfSupportFun fig1_negAreaSupportFun) < 0 := by
  obtain ⟨hc, hL, hA⟩ := degreeTwoSupportFun_invariants (1 / 2) 0 0 0 1
    (p := fig1_negAreaSupportFun) (fun θ ↦ by simp)
  have hL' : algebraicLength (curveOfSupportFun fig1_negAreaSupportFun) unitOuterNormal =
      Real.pi := by rw [hL]; ring
  have hA' : algebraicArea (curveOfSupportFun fig1_negAreaSupportFun) = -5 * Real.pi / 4 := by
    rw [hA]; ring
  exact ⟨hc, hL', hL' ▸ Real.pi_pos, hA', by rw [hA']; linarith [Real.pi_pos]⟩

/-- Support function `p(θ) = 2 sin(2θ)` of the four-cusped astroid with zero algebraic length and
negative algebraic area. -/
noncomputable def fig1_astroidSupportFun (θ : ℝ) : ℝ := 2 * Real.sin (2 * θ)

theorem fig1_astroidSupportFun_def :
    fig1_astroidSupportFun = fun θ ↦ 2 * Real.sin (2 * θ) := by rfl

@[simp, grind =] theorem fig1_astroidSupportFun_apply (θ : ℝ) :
    fig1_astroidSupportFun θ = 2 * Real.sin (2 * θ) := by rfl

/-- Closed unit-`ℓ` Legendre curve for `fig1_astroidSupportFun` with `L = 0` and `A = -6π < 0`. -/
theorem fig1_astroid_curve :
    IsClosedUnitLegendreCurve (curveOfSupportFun fig1_astroidSupportFun) ∧
      algebraicLength (curveOfSupportFun fig1_astroidSupportFun) unitOuterNormal = 0 ∧
      algebraicArea (curveOfSupportFun fig1_astroidSupportFun) = -6 * Real.pi ∧
      algebraicArea (curveOfSupportFun fig1_astroidSupportFun) < 0 := by
  obtain ⟨hc, _, _, hL, hA, hA_neg, _, _⟩ := Geometry.singularAstroid_witness
  rw [← fig1_astroidSupportFun_def] at hc hL hA hA_neg
  exact ⟨hc, hL, hA, hA_neg⟩

/-- Closed unit-`ℓ` Legendre curve with support function `p₀(θ) = sin θ + 2 cos θ` having
`L = 0` and `A = 0`. -/
theorem remark1_2_zeroAreaZeroLength :
    IsClosedUnitLegendreCurve (curveOfSupportFun (fun θ ↦ Real.sin θ + 2 * Real.cos θ)) ∧
      algebraicLength (curveOfSupportFun (fun θ ↦ Real.sin θ + 2 * Real.cos θ))
        unitOuterNormal = 0 ∧
      algebraicArea (curveOfSupportFun (fun θ ↦ Real.sin θ + 2 * Real.cos θ)) = 0 := by
  obtain ⟨hc, hL, hA⟩ := degreeTwoSupportFun_invariants 0 2 1 0 0
    (p := fun θ ↦ Real.sin θ + 2 * Real.cos θ) (fun θ ↦ by ring)
  exact ⟨hc, by rw [hL]; ring, by rw [hA]; ring⟩

/-- Closed unit-`ℓ` Legendre curve with support function
`p₀(θ) = sin θ + 2 cos θ + sin(2θ) + 2 cos(2θ)` having `L = 0` and `A = -15π / 2 < 0`. -/
theorem remark1_2_negAreaZeroLength :
    IsClosedUnitLegendreCurve (curveOfSupportFun
      (fun θ ↦ Real.sin θ + 2 * Real.cos θ + Real.sin (2 * θ) + 2 * Real.cos (2 * θ))) ∧
      algebraicLength (curveOfSupportFun
        (fun θ ↦ Real.sin θ + 2 * Real.cos θ + Real.sin (2 * θ) + 2 * Real.cos (2 * θ)))
        unitOuterNormal = 0 ∧
      algebraicArea (curveOfSupportFun
        (fun θ ↦ Real.sin θ + 2 * Real.cos θ + Real.sin (2 * θ) + 2 * Real.cos (2 * θ))) =
        -15 * Real.pi / 2 ∧
      algebraicArea (curveOfSupportFun
        (fun θ ↦ Real.sin θ + 2 * Real.cos θ + Real.sin (2 * θ) + 2 * Real.cos (2 * θ))) < 0 := by
  obtain ⟨hc, hL, hA⟩ := degreeTwoSupportFun_invariants 0 2 1 2 1
    (p := fun θ ↦ Real.sin θ + 2 * Real.cos θ + Real.sin (2 * θ) + 2 * Real.cos (2 * θ))
    (fun θ ↦ by ring)
  have hA' : algebraicArea (curveOfSupportFun
      (fun θ ↦ Real.sin θ + 2 * Real.cos θ + Real.sin (2 * θ) + 2 * Real.cos (2 * θ))) =
      -15 * Real.pi / 2 := by rw [hA]; ring
  exact ⟨hc, by rw [hL]; ring, hA', by rw [hA']; linarith [Real.pi_pos]⟩

/-! ### 2. Smooth `C^∞` convergence and Legendre flow definitions -/

/-- Smooth `C^∞` convergence on `ℝ` as `t → +∞`: every spatial derivative `iteratedDeriv k (g t)`
converges uniformly on `ℝ` to `iteratedDeriv k gInf` along `Filter.atTop`. -/
def TendstoInCInfty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → E) (gInf : ℝ → E) : Prop :=
  ∀ k : ℕ, TendstoUniformly (fun t θ ↦ iteratedDeriv k (g t) θ) (iteratedDeriv k gInf) atTop

theorem tendstoInCInfty_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → ℝ → E) (gInf : ℝ → E) :
    TendstoInCInfty g gInf ↔
      ∀ k : ℕ, TendstoUniformly (fun t θ ↦ iteratedDeriv k (g t) θ) (iteratedDeriv k gInf) atTop :=
  Iff.rfl

@[simp, grind =] theorem tendstoInCInfty_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {gInf : ℝ → E} :
    TendstoInCInfty g gInf ↔
      ∀ k : ℕ, TendstoUniformly (fun t θ ↦ iteratedDeriv k (g t) θ) (iteratedDeriv k gInf) atTop :=
  Iff.rfl

/-- Norm-bound characterization of `TendstoInCInfty`. -/
theorem tendstoInCInfty_iff_forall_norm_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {gInf : ℝ → E} :
    TendstoInCInfty g gInf ↔ ∀ (k : ℕ), ∀ ε > 0, ∀ᶠ t in atTop, ∀ θ : ℝ,
      ‖iteratedDeriv k (g t) θ - iteratedDeriv k gInf θ‖ < ε := by
  rw [tendstoInCInfty_def]
  refine forall_congr' fun k ↦ ?_
  rw [Metric.tendstoUniformly_iff]
  simp_rw [dist_comm (iteratedDeriv k gInf _), dist_eq_norm]

/-- Sufficient criterion for `TendstoInCInfty` from time-decaying uniform bounds on every
spatial derivative. -/
theorem tendstoInCInfty_of_norm_iteratedDeriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → ℝ → E} {gInf : ℝ → E}
    (hB : ∀ k : ℕ, ∃ B : ℝ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, ∀ θ : ℝ, ‖iteratedDeriv k (g t) θ - iteratedDeriv k gInf θ‖ ≤ B t) :
    TendstoInCInfty g gInf := by
  rw [tendstoInCInfty_iff_forall_norm_lt]
  intro k ε hε
  obtain ⟨B, hBtend, hBle⟩ := hB k
  filter_upwards [hBle, hBtend.eventually (gt_mem_nhds hε)] with t ht hBt θ
  exact (ht θ).trans_lt hBt

/-- Zeroth-order uniform convergence extracted from `TendstoInCInfty`. -/
theorem TendstoInCInfty.tendstoUniformly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {gInf : ℝ → E} (hg : TendstoInCInfty g gInf) :
    TendstoUniformly g gInf atTop := by
  simpa only [iteratedDeriv_zero] using hg 0

/-- Pointwise convergence at any angle `θ` extracted from `TendstoInCInfty`. -/
theorem TendstoInCInfty.tendsto_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {gInf : ℝ → E} (hg : TendstoInCInfty g gInf) (θ : ℝ) :
    Tendsto (fun t ↦ g t θ) atTop (𝓝 (gInf θ)) :=
  hg.tendstoUniformly.tendsto_at θ

/-- Spatial differentiation preserves `TendstoInCInfty`. -/
theorem TendstoInCInfty.deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {gInf : ℝ → E} (hg : TendstoInCInfty g gInf) :
    TendstoInCInfty (fun t ↦ _root_.deriv (g t)) (_root_.deriv gInf) := fun k ↦ by
  simpa only [iteratedDeriv_succ'] using hg (k + 1)

/-- Iterated spatial differentiation preserves `TendstoInCInfty`. -/
theorem TendstoInCInfty.iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {gInf : ℝ → E} (hg : TendstoInCInfty g gInf) (m : ℕ) :
    TendstoInCInfty (fun t ↦ _root_.iteratedDeriv m (g t)) (_root_.iteratedDeriv m gInf) := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ m ih => simpa only [iteratedDeriv_succ] using ih.deriv

/-- Negation preserves `TendstoInCInfty`. -/
theorem TendstoInCInfty.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {gInf : ℝ → E} (hg : TendstoInCInfty g gInf) :
    TendstoInCInfty (fun t θ ↦ -g t θ) (fun θ ↦ -gInf θ) := by
  rw [tendstoInCInfty_iff_forall_norm_lt] at hg ⊢
  intro k ε hε
  filter_upwards [hg k ε hε] with t ht θ
  have h1 : _root_.iteratedDeriv k (fun u ↦ -g t u) θ = -_root_.iteratedDeriv k (g t) θ :=
    iteratedDeriv_neg k (g t) θ
  have h2 : _root_.iteratedDeriv k (fun u ↦ -gInf u) θ = -_root_.iteratedDeriv k gInf θ :=
    iteratedDeriv_neg k gInf θ
  rw [h1, h2, show -_root_.iteratedDeriv k (g t) θ - -_root_.iteratedDeriv k gInf θ =
    -(_root_.iteratedDeriv k (g t) θ - _root_.iteratedDeriv k gInf θ) by abel, norm_neg]
  exact ht θ

/-- Real scalar multiplication preserves `TendstoInCInfty`. -/
theorem TendstoInCInfty.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ → E} {gInf : ℝ → E} (hg : TendstoInCInfty g gInf) (c : ℝ) :
    TendstoInCInfty (fun t θ ↦ c • g t θ) (fun θ ↦ c • gInf θ) := by
  rw [tendstoInCInfty_iff_forall_norm_lt] at hg ⊢
  intro k ε hε
  by_cases hc : c = 0
  · subst hc; exact Eventually.of_forall fun t θ ↦ by simp [hε]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    filter_upwards [hg k (ε / |c|) (div_pos hε hc_pos)] with t ht θ
    have h1 : _root_.iteratedDeriv k (c • g t) θ = c • _root_.iteratedDeriv k (g t) θ :=
      iteratedDeriv_const_smul_field c (g t)
    have h2 : _root_.iteratedDeriv k (c • gInf) θ = c • _root_.iteratedDeriv k gInf θ :=
      iteratedDeriv_const_smul_field c gInf
    change ‖_root_.iteratedDeriv k (c • g t) θ - _root_.iteratedDeriv k (c • gInf) θ‖ < ε
    rw [h1, h2, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (lt_div_iff₀' hc_pos).mp (ht θ)

/-- Addition of smooth families preserves `TendstoInCInfty`. -/
theorem TendstoInCInfty.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : ℝ → ℝ → E} {g₁Inf g₂Inf : ℝ → E}
    (hg₁ : TendstoInCInfty g₁ g₁Inf) (hg₂ : TendstoInCInfty g₂ g₂Inf)
    (hs₁ : ∀ᶠ t in atTop, ContDiff ℝ ∞ (g₁ t)) (hs₁Inf : ContDiff ℝ ∞ g₁Inf)
    (hs₂ : ∀ᶠ t in atTop, ContDiff ℝ ∞ (g₂ t)) (hs₂Inf : ContDiff ℝ ∞ g₂Inf) :
    TendstoInCInfty (fun t θ ↦ g₁ t θ + g₂ t θ) (fun θ ↦ g₁Inf θ + g₂Inf θ) := by
  rw [tendstoInCInfty_iff_forall_norm_lt] at hg₁ hg₂ ⊢
  intro k ε hε
  filter_upwards [hg₁ k (ε / 2) (half_pos hε), hg₂ k (ε / 2) (half_pos hε), hs₁, hs₂] with
    t ht₁ ht₂ h1t h2t θ
  have ha₁ : _root_.iteratedDeriv k (g₁ t + g₂ t) θ =
      _root_.iteratedDeriv k (g₁ t) θ + _root_.iteratedDeriv k (g₂ t) θ :=
    iteratedDeriv_add (h1t.contDiffAt.of_le (by simp)) (h2t.contDiffAt.of_le (by simp))
  have ha₂ : _root_.iteratedDeriv k (g₁Inf + g₂Inf) θ =
      _root_.iteratedDeriv k g₁Inf θ + _root_.iteratedDeriv k g₂Inf θ :=
    iteratedDeriv_add (hs₁Inf.contDiffAt.of_le (by simp)) (hs₂Inf.contDiffAt.of_le (by simp))
  change ‖_root_.iteratedDeriv k (g₁ t + g₂ t) θ -
    _root_.iteratedDeriv k (g₁Inf + g₂Inf) θ‖ < ε
  rw [ha₁, ha₂, add_sub_add_comm]
  exact (norm_add_le _ _).trans_lt (by linarith [ht₁ θ, ht₂ θ])

/-- Subtraction of smooth families preserves `TendstoInCInfty`. -/
theorem TendstoInCInfty.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : ℝ → ℝ → E} {g₁Inf g₂Inf : ℝ → E}
    (hg₁ : TendstoInCInfty g₁ g₁Inf) (hg₂ : TendstoInCInfty g₂ g₂Inf)
    (hs₁ : ∀ᶠ t in atTop, ContDiff ℝ ∞ (g₁ t)) (hs₁Inf : ContDiff ℝ ∞ g₁Inf)
    (hs₂ : ∀ᶠ t in atTop, ContDiff ℝ ∞ (g₂ t)) (hs₂Inf : ContDiff ℝ ∞ g₂Inf) :
    TendstoInCInfty (fun t θ ↦ g₁ t θ - g₂ t θ) (fun θ ↦ g₁Inf θ - g₂Inf θ) := by
  simpa only [sub_eq_add_neg] using
    hg₁.add hg₂.neg hs₁ hs₁Inf (hs₂.mono fun _ ht ↦ ht.neg) hs₂Inf.neg

/-- General coupled Legendre curve flow on `[0, +∞)` preserving the Legendrian condition. -/
def IsGeneralLegendreFlow (γ₀ ν₀ : ℝ → ℝ²) (f : ℝ → ℝ → ℝ) (γ ν : ℝ → ℝ → ℝ²) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.Ici 0 ×ˢ Set.univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry ν) (Set.Ici 0 ×ˢ Set.univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) ∧
  γ 0 = γ₀ ∧ ν 0 = ν₀ ∧
  (∀ t ≥ 0, Function.Periodic (γ t) (2 * Real.pi) ∧
    Function.Periodic (ν t) (2 * Real.pi) ∧
    Function.Periodic (f t) (2 * Real.pi) ∧
    IsLegendreCurveOn (γ t) (ν t) Set.univ) ∧
  (∀ t ≥ 0, ∀ θ : ℝ,
    HasDerivWithinAt (fun s ↦ γ s θ)
      (((legendreCurvatureL (ν t) θ * deriv (f t) θ) /
          (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta (γ t) (ν t) θ ^ 2)) •
            legendreMovingNormal (ν t) θ +
        f t θ • ν t θ)
      (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ ν s θ)
      (-((legendreCurvatureBeta (γ t) (ν t) θ * deriv (f t) θ) /
          (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta (γ t) (ν t) θ ^ 2)) •
            legendreMovingNormal (ν t) θ)
      (Set.Ici 0) t)

theorem isGeneralLegendreFlow_def (γ₀ ν₀ : ℝ → ℝ²) (f : ℝ → ℝ → ℝ) (γ ν : ℝ → ℝ → ℝ²) :
    IsGeneralLegendreFlow γ₀ ν₀ f γ ν ↔
      ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ν) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) ∧
      γ 0 = γ₀ ∧ ν 0 = ν₀ ∧
      (∀ t ≥ 0, Function.Periodic (γ t) (2 * Real.pi) ∧
        Function.Periodic (ν t) (2 * Real.pi) ∧
        Function.Periodic (f t) (2 * Real.pi) ∧
        IsLegendreCurveOn (γ t) (ν t) Set.univ) ∧
      (∀ t ≥ 0, ∀ θ : ℝ,
        HasDerivWithinAt (fun s ↦ γ s θ)
          (((legendreCurvatureL (ν t) θ * deriv (f t) θ) /
              (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta (γ t) (ν t) θ ^ 2)) •
                legendreMovingNormal (ν t) θ +
            f t θ • ν t θ)
          (Set.Ici 0) t ∧
        HasDerivWithinAt (fun s ↦ ν s θ)
          (-((legendreCurvatureBeta (γ t) (ν t) θ * deriv (f t) θ) /
              (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta (γ t) (ν t) θ ^ 2)) •
                legendreMovingNormal (ν t) θ)
          (Set.Ici 0) t) := Iff.rfl

@[simp, grind =] theorem isGeneralLegendreFlow_iff {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} :
    IsGeneralLegendreFlow γ₀ ν₀ f γ ν ↔
      ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ν) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) ∧
      γ 0 = γ₀ ∧ ν 0 = ν₀ ∧
      (∀ t ≥ 0, Function.Periodic (γ t) (2 * Real.pi) ∧
        Function.Periodic (ν t) (2 * Real.pi) ∧
        Function.Periodic (f t) (2 * Real.pi) ∧
        IsLegendreCurveOn (γ t) (ν t) Set.univ) ∧
      (∀ t ≥ 0, ∀ θ : ℝ,
        HasDerivWithinAt (fun s ↦ γ s θ)
          (((legendreCurvatureL (ν t) θ * deriv (f t) θ) /
              (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta (γ t) (ν t) θ ^ 2)) •
                legendreMovingNormal (ν t) θ +
            f t θ • ν t θ)
          (Set.Ici 0) t ∧
        HasDerivWithinAt (fun s ↦ ν s θ)
          (-((legendreCurvatureBeta (γ t) (ν t) θ * deriv (f t) θ) /
              (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta (γ t) (ν t) θ ^ 2)) •
                legendreMovingNormal (ν t) θ)
          (Set.Ici 0) t) := Iff.rfl

/-- Gauge-fixed Legendre curve flow on `[0, +∞)` obtained by tangential modification fixing `ν`. -/
def IsGaugeFixedLegendreFlow (γ₀ ν₀ : ℝ → ℝ²) (f : ℝ → ℝ → ℝ) (γ ν : ℝ → ℝ → ℝ²) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.Ici 0 ×ˢ Set.univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry ν) (Set.Ici 0 ×ˢ Set.univ) ∧
  ContDiffOn ℝ ∞ (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) ∧
  γ 0 = γ₀ ∧ ν 0 = ν₀ ∧
  (∀ t ≥ 0, Function.Periodic (γ t) (2 * Real.pi) ∧
    Function.Periodic (ν t) (2 * Real.pi) ∧
    Function.Periodic (f t) (2 * Real.pi) ∧
    IsLegendreCurveOn (γ t) (ν t) Set.univ) ∧
  (∀ t ≥ 0, ∀ θ : ℝ,
    HasDerivWithinAt (fun s ↦ γ s θ)
      ((deriv (f t) θ / legendreCurvatureL (ν t) θ) • legendreMovingNormal (ν t) θ +
        f t θ • ν t θ)
      (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ ν s θ) 0 (Set.Ici 0) t)

theorem isGaugeFixedLegendreFlow_def (γ₀ ν₀ : ℝ → ℝ²) (f : ℝ → ℝ → ℝ) (γ ν : ℝ → ℝ → ℝ²) :
    IsGaugeFixedLegendreFlow γ₀ ν₀ f γ ν ↔
      ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ν) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) ∧
      γ 0 = γ₀ ∧ ν 0 = ν₀ ∧
      (∀ t ≥ 0, Function.Periodic (γ t) (2 * Real.pi) ∧
        Function.Periodic (ν t) (2 * Real.pi) ∧
        Function.Periodic (f t) (2 * Real.pi) ∧
        IsLegendreCurveOn (γ t) (ν t) Set.univ) ∧
      (∀ t ≥ 0, ∀ θ : ℝ,
        HasDerivWithinAt (fun s ↦ γ s θ)
          ((deriv (f t) θ / legendreCurvatureL (ν t) θ) • legendreMovingNormal (ν t) θ +
            f t θ • ν t θ)
          (Set.Ici 0) t ∧
        HasDerivWithinAt (fun s ↦ ν s θ) 0 (Set.Ici 0) t) := Iff.rfl

@[simp, grind =] theorem isGaugeFixedLegendreFlow_iff {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} :
    IsGaugeFixedLegendreFlow γ₀ ν₀ f γ ν ↔
      ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry ν) (Set.Ici 0 ×ˢ Set.univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ) ∧
      γ 0 = γ₀ ∧ ν 0 = ν₀ ∧
      (∀ t ≥ 0, Function.Periodic (γ t) (2 * Real.pi) ∧
        Function.Periodic (ν t) (2 * Real.pi) ∧
        Function.Periodic (f t) (2 * Real.pi) ∧
        IsLegendreCurveOn (γ t) (ν t) Set.univ) ∧
      (∀ t ≥ 0, ∀ θ : ℝ,
        HasDerivWithinAt (fun s ↦ γ s θ)
          ((deriv (f t) θ / legendreCurvatureL (ν t) θ) • legendreMovingNormal (ν t) θ +
            f t θ • ν t θ)
          (Set.Ici 0) t ∧
        HasDerivWithinAt (fun s ↦ ν s θ) 0 (Set.Ici 0) t) := Iff.rfl

/-- Area-preserving nonlocal term `(L(γ, ν))⁻¹ * ∫_0^{2π} β(θ)^2 dθ` in unit-`ℓ` gauge. -/
noncomputable def areaNonlocalTerm (γ ν : ℝ → ℝ²) : ℝ :=
  (algebraicLength γ ν)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ ν θ ^ 2

theorem areaNonlocalTerm_def (γ ν : ℝ → ℝ²) :
    areaNonlocalTerm γ ν =
      (algebraicLength γ ν)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ ν θ ^ 2 := by rfl

/-- Reparametrization-invariant area-preserving nonlocal term
`(L(γ, ν))⁻¹ * ∫_0^{2π} (β(θ)^2 / ℓ(θ)) dθ`. -/
noncomputable def invariantAreaNonlocalTerm (γ ν : ℝ → ℝ²) : ℝ :=
  (algebraicLength γ ν)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ ν θ ^ 2 / legendreCurvatureL ν θ

theorem invariantAreaNonlocalTerm_def (γ ν : ℝ → ℝ²) :
    invariantAreaNonlocalTerm γ ν = (algebraicLength γ ν)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        legendreCurvatureBeta γ ν θ ^ 2 / legendreCurvatureL ν θ := by rfl

@[simp, grind =] theorem invariantAreaNonlocalTerm_unitOuterNormal (γ : ℝ → ℝ²) :
    invariantAreaNonlocalTerm γ unitOuterNormal = areaNonlocalTerm γ unitOuterNormal := by
  simp [invariantAreaNonlocalTerm_def, areaNonlocalTerm_def, legendreCurvatureL_unitOuterNormal]

/-- Length-preserving nonlocal term `L(γ, ν) / (2π)`. -/
noncomputable def lengthNonlocalTerm (γ ν : ℝ → ℝ²) : ℝ :=
  algebraicLength γ ν / (2 * Real.pi)

theorem lengthNonlocalTerm_def (γ ν : ℝ → ℝ²) :
    lengthNonlocalTerm γ ν = algebraicLength γ ν / (2 * Real.pi) := by rfl

@[simp, grind =] theorem areaNonlocalTerm_neg (γ ν : ℝ → ℝ²) :
    areaNonlocalTerm (-γ) ν = -areaNonlocalTerm γ ν := by
  simp [areaNonlocalTerm_def, legendreCurvatureBeta_neg]

@[simp, grind =] theorem invariantAreaNonlocalTerm_neg (γ ν : ℝ → ℝ²) :
    invariantAreaNonlocalTerm (-γ) ν = -invariantAreaNonlocalTerm γ ν := by
  simp [invariantAreaNonlocalTerm_def, legendreCurvatureBeta_neg]

@[simp, grind =] theorem lengthNonlocalTerm_neg (γ ν : ℝ → ℝ²) :
    lengthNonlocalTerm (-γ) ν = -lengthNonlocalTerm γ ν := by
  rw [lengthNonlocalTerm_def, lengthNonlocalTerm_def, algebraicLength_neg, neg_div]

@[simp] theorem areaNonlocalTerm_add_const (γ ν : ℝ → ℝ²) (z₀ : ℝ²) :
    areaNonlocalTerm (fun θ ↦ γ θ + z₀) ν = areaNonlocalTerm γ ν := by
  simp [areaNonlocalTerm_def, legendreCurvatureBeta_add_const]

@[simp] theorem areaNonlocalTerm_sub_const (γ ν : ℝ → ℝ²) (z₀ : ℝ²) :
    areaNonlocalTerm (fun θ ↦ γ θ - z₀) ν = areaNonlocalTerm γ ν := by
  simp [areaNonlocalTerm_def, legendreCurvatureBeta_sub_const]

@[simp] theorem lengthNonlocalTerm_add_const (γ ν : ℝ → ℝ²) (z₀ : ℝ²) :
    lengthNonlocalTerm (fun θ ↦ γ θ + z₀) ν = lengthNonlocalTerm γ ν := by
  simp [lengthNonlocalTerm_def]

@[simp] theorem lengthNonlocalTerm_sub_const (γ ν : ℝ → ℝ²) (z₀ : ℝ²) :
    lengthNonlocalTerm (fun θ ↦ γ θ - z₀) ν = lengthNonlocalTerm γ ν := by
  simp [lengthNonlocalTerm_def]

/-- Unit-normal gauge-fixed flow with speed `f(t, θ) = β(t, θ) - λ(t)` for a smooth nonlocal term
`λ : ℝ → ℝ` on `[0, +∞)`. -/
def IsNonlocalUnitFlow (γ₀ : ℝ → ℝ²) (lam : ℝ → ℝ) (γ ν : ℝ → ℝ → ℝ²) : Prop :=
  ContDiffOn ℝ ∞ lam (Set.Ici 0) ∧
    IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
      (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lam t) γ ν

theorem isNonlocalUnitFlow_def (γ₀ : ℝ → ℝ²) (lam : ℝ → ℝ) (γ ν : ℝ → ℝ → ℝ²) :
    IsNonlocalUnitFlow γ₀ lam γ ν ↔
      ContDiffOn ℝ ∞ lam (Set.Ici 0) ∧
        IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
          (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lam t) γ ν := Iff.rfl

@[simp, grind =] theorem isNonlocalUnitFlow_iff {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} :
    IsNonlocalUnitFlow γ₀ lam γ ν ↔
      ContDiffOn ℝ ∞ lam (Set.Ici 0) ∧
        IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
          (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lam t) γ ν := Iff.rfl

/-- Area-preserving unit-normal gauge-fixed inverse curvature flow on `[0, +∞)`. -/
def IsAreaPreservingUnitFlow (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) : Prop :=
  IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
    (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t)) γ ν

theorem isAreaPreservingUnitFlow_def (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) :
    IsAreaPreservingUnitFlow γ₀ γ ν ↔
      IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
        (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t))
        γ ν := Iff.rfl

@[simp, grind =] theorem isAreaPreservingUnitFlow_iff {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²} :
    IsAreaPreservingUnitFlow γ₀ γ ν ↔
      IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
        (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t))
        γ ν := Iff.rfl

/-- Length-preserving unit-normal gauge-fixed inverse curvature flow on `[0, +∞)`. -/
def IsLengthPreservingUnitFlow (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) : Prop :=
  IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
    (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)) γ ν

theorem isLengthPreservingUnitFlow_def (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) :
    IsLengthPreservingUnitFlow γ₀ γ ν ↔
      IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
        (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t))
        γ ν := Iff.rfl

@[simp, grind =] theorem isLengthPreservingUnitFlow_iff {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²} :
    IsLengthPreservingUnitFlow γ₀ γ ν ↔
      IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
        (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t))
        γ ν := Iff.rfl

/-- Gauge-invariant area-preserving inverse curvature flow on `[0, +∞)` with speed
`β / ℓ - invariantAreaNonlocalTerm`. -/
def IsAreaPreservingModelFlow (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) : Prop :=
  (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
    IsGeneralLegendreFlow γ₀ unitOuterNormal
      (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ / legendreCurvatureL (ν t) θ -
        invariantAreaNonlocalTerm (γ t) (ν t)) γ ν

theorem isAreaPreservingModelFlow_def (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) :
    IsAreaPreservingModelFlow γ₀ γ ν ↔
      (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
        IsGeneralLegendreFlow γ₀ unitOuterNormal
          (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ / legendreCurvatureL (ν t) θ -
            invariantAreaNonlocalTerm (γ t) (ν t)) γ ν := Iff.rfl

@[simp, grind =] theorem isAreaPreservingModelFlow_iff {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²} :
    IsAreaPreservingModelFlow γ₀ γ ν ↔
      (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
        IsGeneralLegendreFlow γ₀ unitOuterNormal
          (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ / legendreCurvatureL (ν t) θ -
            invariantAreaNonlocalTerm (γ t) (ν t)) γ ν := Iff.rfl

/-- Gauge-invariant length-preserving inverse curvature flow on `[0, +∞)` with speed
`β / ℓ - lengthNonlocalTerm`. -/
def IsLengthPreservingModelFlow (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) : Prop :=
  (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
    IsGeneralLegendreFlow γ₀ unitOuterNormal
      (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ / legendreCurvatureL (ν t) θ -
        lengthNonlocalTerm (γ t) (ν t)) γ ν

theorem isLengthPreservingModelFlow_def (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) :
    IsLengthPreservingModelFlow γ₀ γ ν ↔
      (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
        IsGeneralLegendreFlow γ₀ unitOuterNormal
          (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ / legendreCurvatureL (ν t) θ -
            lengthNonlocalTerm (γ t) (ν t)) γ ν := Iff.rfl

@[simp, grind =] theorem isLengthPreservingModelFlow_iff {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²} :
    IsLengthPreservingModelFlow γ₀ γ ν ↔
      (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
        IsGeneralLegendreFlow γ₀ unitOuterNormal
          (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ / legendreCurvatureL (ν t) θ -
            lengthNonlocalTerm (γ t) (ν t)) γ ν := Iff.rfl

/-- Literal unnormalized area-model flow with speed `β - areaNonlocalTerm`. -/
def IsUnnormalizedAreaModelFlow (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) : Prop :=
  (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
    IsGeneralLegendreFlow γ₀ unitOuterNormal
      (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t)) γ ν

theorem isUnnormalizedAreaModelFlow_def (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) :
    IsUnnormalizedAreaModelFlow γ₀ γ ν ↔
      (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
        IsGeneralLegendreFlow γ₀ unitOuterNormal
          (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t))
        γ ν := Iff.rfl

@[simp, grind =] theorem isUnnormalizedAreaModelFlow_iff {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²} :
    IsUnnormalizedAreaModelFlow γ₀ γ ν ↔
      (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
        IsGeneralLegendreFlow γ₀ unitOuterNormal
          (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t))
        γ ν := Iff.rfl

/-- Literal unnormalized length-model flow with speed `β - lengthNonlocalTerm`. -/
def IsUnnormalizedLengthModelFlow (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) : Prop :=
  (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
    IsGeneralLegendreFlow γ₀ unitOuterNormal
      (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t)) γ ν

theorem isUnnormalizedLengthModelFlow_def (γ₀ : ℝ → ℝ²) (γ ν : ℝ → ℝ → ℝ²) :
    IsUnnormalizedLengthModelFlow γ₀ γ ν ↔
      (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
        IsGeneralLegendreFlow γ₀ unitOuterNormal
          (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t))
        γ ν := Iff.rfl

@[simp, grind =] theorem isUnnormalizedLengthModelFlow_iff {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²} :
    IsUnnormalizedLengthModelFlow γ₀ γ ν ↔
      (∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) ∧
        IsGeneralLegendreFlow γ₀ unitOuterNormal
          (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lengthNonlocalTerm (γ t) (ν t))
        γ ν := Iff.rfl

/-! ### 3. Reusable `[0, +∞)` calculus, mixed partials, and parametric integrals -/

/-- Upgrades interior `HasDerivAt` on `(0, +∞)` together with continuity of `g` and `g'` on
`[0, +∞)` to `HasDerivWithinAt` on `[0, +∞)` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_Ici_of_hasDerivAt_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g g' : ℝ → E}
    (hg : ContinuousOn g (Set.Ici 0)) (hg' : ContinuousOn g' (Set.Ici 0))
    (hd : ∀ t > 0, HasDerivAt g (g' t) t) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt g (g' t) (Set.Ici 0) t := by
  rcases ht.eq_or_lt with rfl | hpos
  · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioi 0)
      (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
      ((hg 0 (Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
    refine ((hg' 0 (Set.mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ((hd x hx).deriv).symm
  · exact (hd t hpos).hasDerivWithinAt

/-- Vanishing right-derivative on `[0, +∞)` implies constancy on `[0, +∞)`. -/
theorem eq_on_Ici_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hd : ∀ t ≥ 0, HasDerivWithinAt g 0 (Set.Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 := by
  refine Convex.is_const_of_fderivWithin_eq_zero (convex_Ici 0)
    (fun s hs ↦ (hd s hs).differentiableWithinAt) (fun s hs ↦ ?_) ht (Set.mem_Ici.mpr le_rfl)
  rw [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
  ext; simp

/-- Nonpositive derivative on `[0, +∞)` implies `AntitoneOn` on `[0, +∞)`. -/
theorem antitoneOn_Ici_of_hasDerivWithinAt_nonpos {g g' : ℝ → ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hle : ∀ t ≥ 0, g' t ≤ 0) :
    AntitoneOn g (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs ↦ (hd s hs).continuousWithinAt) ?_ ?_
  · rw [interior_Ici]
    exact fun s hs ↦ ((hd s hs.le).hasDerivAt (Ici_mem_nhds hs)).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs
    rw [((hd s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv]
    exact hle s hs.le

/-- Nonnegative derivative on `[0, +∞)` implies `MonotoneOn` on `[0, +∞)`. -/
theorem monotoneOn_Ici_of_hasDerivWithinAt_nonneg {g g' : ℝ → ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hge : ∀ t ≥ 0, 0 ≤ g' t) :
    MonotoneOn g (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s hs ↦ (hd s hs).continuousWithinAt) ?_ ?_
  · rw [interior_Ici]
    exact fun s hs ↦ ((hd s hs.le).hasDerivAt (Ici_mem_nhds hs)).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs
    rw [((hd s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv]
    exact hge s hs.le

/-- Grönwall exponential decay on `[0, +∞)`: if `E'(t) ≤ -c * E(t)` on `[0, +∞)`, then
`E(t) ≤ E(0) * exp(-c * t)` for all `t ≥ 0`. -/
theorem le_mul_exp_of_hasDerivWithinAt_le {E E' : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t ≥ 0, HasDerivWithinAt E (E' t) (Set.Ici 0) t)
    (hle : ∀ t ≥ 0, E' t ≤ -c * E t) {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ E 0 * Real.exp (-c * t) := by
  have hexp : ∀ s : ℝ, HasDerivWithinAt (fun u ↦ Real.exp (c * u)) (c * Real.exp (c * s))
      (Set.Ici 0) s := fun s ↦
    (((Real.hasDerivAt_exp (c * s)).scomp s ((hasDerivAt_id s).const_mul c)).congr_deriv
      (by ring)).hasDerivWithinAt
  have hanti : AntitoneOn (fun s ↦ E s * Real.exp (c * s)) (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos
      (fun s hs ↦ (hd s hs).mul (hexp s))
      (fun s hs ↦ by nlinarith [hle s hs, Real.exp_pos (c * s)])
  have h0 : E t * Real.exp (c * t) ≤ E 0 := by
    simpa using hanti (Set.mem_Ici.mpr le_rfl) ht ht
  calc E t = (E t * Real.exp (c * t)) * Real.exp (-c * t) := by
        rw [mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ E 0 * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le

/-- Fixed-time slice smoothness: if `uncurry F` is `C^∞` on `[0, +∞) × ℝ`, then `F t` is `C^∞` on
`ℝ` for every `t ≥ 0`. -/
theorem contDiff_slice_of_contDiffOn_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Set.Ici 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 ≤ t) : ContDiff ℝ ∞ (F t) :=
  hF.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨ht, trivial⟩

/-- Fixed-angle slice smoothness: if `uncurry F` is `C^∞` on `[0, +∞) × ℝ`, then `t ↦ F t θ` is
`C^∞` on `[0, +∞)` for every `θ : ℝ`. -/
theorem contDiffOn_time_slice_of_contDiffOn_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Set.Ici 0 ×ˢ Set.univ)) (θ : ℝ) :
    ContDiffOn ℝ ∞ (fun t ↦ F t θ) (Set.Ici 0) :=
  hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ ht ↦ ⟨ht, trivial⟩

/-- Joint `C^∞` smoothness on `[0, +∞) × ℝ` of the spatial derivative `(t, θ) ↦ deriv (F t) θ`. -/
theorem contDiffOn_deriv_of_contDiffOn_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Set.Ici 0 ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t θ ↦ deriv (F t) θ) (Set.Ici 0 ×ˢ Set.univ) := by
  let S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hsmooth : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ fderivWithin ℝ (Function.uncurry F) S p (0, 1)) S :=
    (hF.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const
  refine hsmooth.congr fun ⟨t, θ⟩ hp ↦ ?_
  have hd : HasFDerivWithinAt (Function.uncurry F)
      (fderivWithin ℝ (Function.uncurry F) S (t, θ)) S (t, θ) :=
    ((hF (t, θ) hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hpath : HasDerivAt (fun u : ℝ ↦ (t, u)) (0, 1) θ :=
    ((hasDerivAt_const θ t).hasFDerivAt.prodMk
      (hasDerivAt_id θ).hasFDerivAt).hasDerivAt.congr_deriv (by simp)
  have hslice : HasDerivAt (F t) (fderivWithin ℝ (Function.uncurry F) S (t, θ) (0, 1)) θ :=
    hd.comp_hasDerivAt θ hpath (Eventually.of_forall fun _ ↦ ⟨hp.1, trivial⟩)
  exact hslice.deriv

/-- Joint `C^∞` smoothness on `[0, +∞) × ℝ` of the `k`-th spatial derivative
`(t, θ) ↦ iteratedDeriv k (F t) θ`. -/
theorem contDiffOn_iteratedDeriv_of_contDiffOn_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Set.Ici 0 ×ˢ Set.univ)) (k : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t θ ↦ iteratedDeriv k (F t) θ)
      (Set.Ici 0 ×ˢ Set.univ) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ k ih => simpa only [iteratedDeriv_succ] using contDiffOn_deriv_of_contDiffOn_Ici ih

/-- Clairaut mixed-partial derivative at `t > 0` for `F` smooth on `[0, +∞) × ℝ`. -/
theorem hasDerivAt_deriv_of_contDiffOn_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Set.Ici 0 ×ˢ Set.univ))
    {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    HasDerivAt (fun s ↦ deriv (F s) θ)
      (deriv (fun u ↦ deriv (fun s ↦ F s u) t) θ) t := by
  have hnhds : Set.Ici 0 ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 (t, θ) :=
    Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
      (Set.prod_mono Ioi_subset_Ici_self Subset.rfl)
  have hat : ContDiffAt ℝ ∞ (Function.uncurry F) (t, θ) :=
    (hF (t, θ) ⟨ht.le, trivial⟩).contDiffAt hnhds
  have hdiff : DifferentiableAt ℝ (fun s ↦ deriv (F s) θ) t :=
    (hat.of_le (by simp)).differentiableAt_deriv_snd
  have hcomm : deriv (fun s ↦ deriv (F s) θ) t =
      deriv (fun u ↦ deriv (fun s ↦ F s u) t) θ := by
    simpa [Function.uncurry] using deriv_deriv_comm (g := Function.uncurry F) (hat.of_le (by simp))
  rw [← hcomm]
  exact hdiff.hasDerivAt

/-- Commutation of right time derivative on `[0, +∞)` and spatial derivative `deriv` for `F`
smooth on `[0, +∞) × ℝ`. -/
theorem hasDerivWithinAt_deriv_of_contDiffOn_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F F_t : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Set.Ici 0 ×ˢ Set.univ))
    (hd : ∀ t ≥ 0, ∀ θ : ℝ, HasDerivWithinAt (fun s ↦ F s θ) (F_t t θ) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ deriv (F s) θ) (deriv (F_t t) θ) (Set.Ici 0) t := by
  let S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hFt_eq : ∀ s ≥ 0, ∀ u : ℝ,
      F_t s u = fderivWithin ℝ (Function.uncurry F) S (s, u) (1, 0) := fun s hs u ↦ by
    have hdf : HasFDerivWithinAt (Function.uncurry F)
        (fderivWithin ℝ (Function.uncurry F) S (s, u)) S (s, u) :=
      ((hF (s, u) ⟨hs, trivial⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun τ : ℝ ↦ (τ, u)) (1, 0) (Set.Ici 0) s :=
      ((hasDerivWithinAt_id s (Set.Ici 0)).hasFDerivWithinAt.prodMk
        (hasDerivWithinAt_const s (Set.Ici 0) u).hasFDerivWithinAt).hasDerivWithinAt.congr_deriv
        (by simp)
    have htime : HasDerivWithinAt (fun τ ↦ F τ u)
        (fderivWithin ℝ (Function.uncurry F) S (s, u) (1, 0)) (Set.Ici 0) s :=
      HasFDerivWithinAt.comp_hasDerivWithinAt (l := Function.uncurry F) s hdf hpath
        (fun τ hτ ↦ Set.mem_prod.mpr ⟨hτ, Set.mem_univ u⟩)
    exact UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffOn_Ici 0 s hs) (hd s hs u) htime
  have hFt_smooth : ContDiffOn ℝ ∞ (Function.uncurry F_t) S :=
    ((hF.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const).congr
      fun ⟨s, u⟩ hp ↦ hFt_eq s hp.1 u
  refine hasDerivWithinAt_Ici_of_hasDerivAt_Ioi
    (contDiffOn_time_slice_of_contDiffOn_Ici (contDiffOn_deriv_of_contDiffOn_Ici hF) θ).continuousOn
    (contDiffOn_time_slice_of_contDiffOn_Ici
      (contDiffOn_deriv_of_contDiffOn_Ici hFt_smooth) θ).continuousOn
    (fun s hs ↦ ?_) ht
  have hcomm := hasDerivAt_deriv_of_contDiffOn_Ici hF hs θ
  have heq : (fun u ↦ deriv (fun τ ↦ F τ u) s) = F_t s := funext fun u ↦
    ((hd s hs.le u).hasDerivAt (Ici_mem_nhds hs)).deriv
  rwa [heq] at hcomm

/-- Differentiation under the `[0, 2π]` integral sign on `[0, +∞)` for continuous `H` and `H_t`. -/
theorem hasDerivWithinAt_integral_two_pi_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {H H_t : ℝ → ℝ → E}
    (hH : ContinuousOn (Function.uncurry H) (Set.Ici 0 ×ˢ Set.univ))
    (hHt : ContinuousOn (Function.uncurry H_t) (Set.Ici 0 ×ˢ Set.univ))
    (hd : ∀ t ≥ 0, ∀ θ : ℝ, HasDerivWithinAt (fun s ↦ H s θ) (H_t t θ) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), H s θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), H_t t θ) (Set.Ici 0) t := by
  have hsub : Icc 0 (2 * Real.pi) ×ˢ Icc 0 (t + 1) ⊆ Prod.swap ⁻¹' (Set.Ici 0 ×ˢ Set.univ) :=
    fun ⟨_, s⟩ ⟨_, hs⟩ ↦ ⟨hs.1, trivial⟩
  have h1 : ContinuousOn (Function.uncurry fun θ s ↦ H s θ)
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (t + 1)) :=
    (hH.comp continuous_swap.continuousOn hsub)
  have h2 : ContinuousOn (Function.uncurry fun θ s ↦ H_t s θ)
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (t + 1)) :=
    (hHt.comp continuous_swap.continuousOn hsub)
  have hIcc := intervalIntegral.hasDerivWithinAt_integral_upper_smul_of_continuousOn
    (A := 0) (B := 2 * Real.pi) (t₁ := 0) (t₂ := t + 1) (a := 0) (t₀ := t)
    (s := fun _ ↦ 2 * Real.pi) (s' := 0) h1 h2
    (fun θ _ s hs ↦ (hd s hs.1 θ).mono Icc_subset_Ici_self)
    ⟨le_rfl, Real.two_pi_pos.le⟩ ⟨ht, le_add_of_nonneg_right zero_le_one⟩
    (Eventually.of_forall fun _ ↦ ⟨Real.two_pi_pos.le, le_rfl⟩)
    (hasDerivWithinAt_const t (Icc 0 (t + 1)) (2 * Real.pi))
  rw [zero_smul, zero_add] at hIcc
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rcases ht.eq_or_lt with rfl | hpos
    · exact Icc_mem_nhdsGE_of_mem ⟨le_rfl, by norm_num⟩
    · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hpos (lt_add_one t))
  exact hIcc.mono_of_mem_nhdsWithin hmem

/-- Differentiation under the `[0, 2π]` integral sign on `[0, +∞)` for `H` smooth on
`[0, +∞) × ℝ`. -/
theorem hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {H H_t : ℝ → ℝ → E}
    (hH : ContDiffOn ℝ ∞ (Function.uncurry H) (Set.Ici 0 ×ˢ Set.univ))
    (hd : ∀ t ≥ 0, ∀ θ : ℝ, HasDerivWithinAt (fun s ↦ H s θ) (H_t t θ) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), H s θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), H_t t θ) (Set.Ici 0) t := by
  let S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.univ
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hHt_eq : ∀ s ≥ 0, ∀ u : ℝ,
      H_t s u = fderivWithin ℝ (Function.uncurry H) S (s, u) (1, 0) := fun s hs u ↦ by
    have hdf : HasFDerivWithinAt (Function.uncurry H)
        (fderivWithin ℝ (Function.uncurry H) S (s, u)) S (s, u) :=
      ((hH (s, u) ⟨hs, trivial⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun τ : ℝ ↦ (τ, u)) (1, 0) (Set.Ici 0) s :=
      ((hasDerivWithinAt_id s (Set.Ici 0)).hasFDerivWithinAt.prodMk
        (hasDerivWithinAt_const s (Set.Ici 0) u).hasFDerivWithinAt).hasDerivWithinAt.congr_deriv
        (by simp)
    have htime : HasDerivWithinAt (fun τ ↦ H τ u)
        (fderivWithin ℝ (Function.uncurry H) S (s, u) (1, 0)) (Set.Ici 0) s :=
      HasFDerivWithinAt.comp_hasDerivWithinAt (l := Function.uncurry H) s hdf hpath
        (fun τ hτ ↦ Set.mem_prod.mpr ⟨hτ, Set.mem_univ u⟩)
    exact UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffOn_Ici 0 s hs) (hd s hs u) htime
  have hHt_smooth : ContDiffOn ℝ ∞ (Function.uncurry H_t) S :=
    ((hH.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const).congr
      fun ⟨s, u⟩ hp ↦ hHt_eq s hp.1 u
  exact hasDerivWithinAt_integral_two_pi_of_continuousOn hH.continuousOn hHt_smooth.continuousOn
    hd ht

/-- Joint `C^∞` smoothness of `(t, θ) ↦ legendreCurvatureBeta (γ t) (ν t) θ` on `[0, +∞) × ℝ`. -/
theorem contDiffOn_legendreCurvatureBeta_of_contDiffOn_Ici {γ ν : ℝ → ℝ → ℝ²}
    (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (Set.Ici 0 ×ˢ Set.univ))
    (hν : ContDiffOn ℝ ∞ (Function.uncurry ν) (Set.Ici 0 ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ)
      (Set.Ici 0 ×ˢ Set.univ) := by
  simp only [legendreCurvatureBeta_def, legendreMovingNormal_def]
  exact (contDiffOn_deriv_of_contDiffOn_Ici hγ).inner ℝ (rot90.contDiff.comp_contDiffOn hν)

/-- Joint `C^∞` smoothness of `(t, θ) ↦ legendreCurvatureL (ν t) θ` on `[0, +∞) × ℝ`. -/
theorem contDiffOn_legendreCurvatureL_of_contDiffOn_Ici {ν : ℝ → ℝ → ℝ²}
    (hν : ContDiffOn ℝ ∞ (Function.uncurry ν) (Set.Ici 0 ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t θ ↦ legendreCurvatureL (ν t) θ)
      (Set.Ici 0 ×ˢ Set.univ) := by
  simp only [legendreCurvatureL_def, legendreMovingNormal_def]
  exact (contDiffOn_deriv_of_contDiffOn_Ici hν).inner ℝ (rot90.contDiff.comp_contDiffOn hν)

/-- Any unit-gauge flow with speed `β - λ(t)` automatically has `ContDiffOn ℝ ∞ lam (Set.Ici 0)`
and therefore satisfies `IsNonlocalUnitFlow`. -/
theorem isNonlocalUnitFlow_of_isGaugeFixedLegendreFlow {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsGaugeFixedLegendreFlow γ₀ unitOuterNormal
      (fun t θ ↦ legendreCurvatureBeta (γ t) (ν t) θ - lam t) γ ν) :
    IsNonlocalUnitFlow γ₀ lam γ ν := by
  refine ⟨?_, hflow⟩
  have hβ0 : ContDiffOn ℝ ∞ (fun t ↦ legendreCurvatureBeta (γ t) (ν t) 0) (Set.Ici 0) :=
    contDiffOn_time_slice_of_contDiffOn_Ici
      (contDiffOn_legendreCurvatureBeta_of_contDiffOn_Ici hflow.1 hflow.2.1) 0
  have hf0 : ContDiffOn ℝ ∞ (fun t ↦ legendreCurvatureBeta (γ t) (ν t) 0 - lam t) (Set.Ici 0) :=
    contDiffOn_time_slice_of_contDiffOn_Ici hflow.2.2.1 0
  exact (hβ0.sub hf0).congr fun t _ ↦ by ring

/-- Every `IsAreaPreservingUnitFlow` is an `IsNonlocalUnitFlow` with `lam t = areaNonlocalTerm`. -/
theorem IsAreaPreservingUnitFlow.isNonlocalUnitFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (h : IsAreaPreservingUnitFlow γ₀ γ ν) :
    IsNonlocalUnitFlow γ₀ (fun t ↦ areaNonlocalTerm (γ t) (ν t)) γ ν :=
  isNonlocalUnitFlow_of_isGaugeFixedLegendreFlow h

/-- Every `IsLengthPreservingUnitFlow` is an `IsNonlocalUnitFlow` with
`lam t = lengthNonlocalTerm`. -/
theorem IsLengthPreservingUnitFlow.isNonlocalUnitFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (h : IsLengthPreservingUnitFlow γ₀ γ ν) :
    IsNonlocalUnitFlow γ₀ (fun t ↦ lengthNonlocalTerm (γ t) (ν t)) γ ν :=
  isNonlocalUnitFlow_of_isGaugeFixedLegendreFlow h

/-! ### 4. Frame and support-function evolution equations -/

/-- Every time slice `(γ t, ν t)` of `IsGeneralLegendreFlow` is a smooth Legendre curve on `ℝ`. -/
theorem IsGeneralLegendreFlow.isLegendreCurveOn_univ {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsGeneralLegendreFlow γ₀ ν₀ f γ ν) {t : ℝ} (ht : 0 ≤ t) :
    IsLegendreCurveOn (γ t) (ν t) Set.univ :=
  (hflow.2.2.2.2.2.1 t ht).2.2.2

/-- Every time slice `(γ t, ν t)` of `IsGaugeFixedLegendreFlow` is a smooth Legendre curve. -/
theorem IsGaugeFixedLegendreFlow.isLegendreCurveOn_univ {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsGaugeFixedLegendreFlow γ₀ ν₀ f γ ν) {t : ℝ} (ht : 0 ≤ t) :
    IsLegendreCurveOn (γ t) (ν t) Set.univ :=
  (hflow.2.2.2.2.2.1 t ht).2.2.2

/-- Under `IsGaugeFixedLegendreFlow`, the unit normal vector field `ν t` stays equal to `ν₀` for
all `t ≥ 0`. -/
theorem nu_eq_initial_of_isGaugeFixedLegendreFlow {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsGaugeFixedLegendreFlow γ₀ ν₀ f γ ν) {t : ℝ} (ht : 0 ≤ t) :
    ν t = ν₀ := by
  funext θ
  rw [← hflow.2.2.2.2.1]
  exact eq_on_Ici_of_hasDerivWithinAt_zero (fun s hs ↦ (hflow.2.2.2.2.2.2 s hs θ).2) ht

/-- Evolution of the moving tangent vector field `μ(θ, t)` under `IsGaugeFixedLegendreFlow`:
`∂_t μ = 0` and `μ(·, t) = μ(·, 0)` on `[0, +∞)`. -/
theorem eqn2_10 {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsGaugeFixedLegendreFlow γ₀ ν₀ f γ ν) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ legendreMovingNormal (ν s) θ) 0 (Set.Ici 0) t ∧
      legendreMovingNormal (ν t) = legendreMovingNormal ν₀ :=
  ⟨(hasDerivWithinAt_const t (Set.Ici 0) (legendreMovingNormal ν₀ θ)).congr
      (fun s hs ↦ by rw [nu_eq_initial_of_isGaugeFixedLegendreFlow hflow hs])
      (by rw [nu_eq_initial_of_isGaugeFixedLegendreFlow hflow ht]),
    by rw [nu_eq_initial_of_isGaugeFixedLegendreFlow hflow ht]⟩

/-- Evolution of the first curvature component `ℓ(θ, t)` under `IsGaugeFixedLegendreFlow`:
`∂_t ℓ = 0` and `ℓ(·, t) = ℓ(·, 0)` on `[0, +∞)`. -/
theorem eqn2_11 {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsGaugeFixedLegendreFlow γ₀ ν₀ f γ ν) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ legendreCurvatureL (ν s) θ) 0 (Set.Ici 0) t ∧
      legendreCurvatureL (ν t) = legendreCurvatureL ν₀ :=
  ⟨(hasDerivWithinAt_const t (Set.Ici 0) (legendreCurvatureL ν₀ θ)).congr
      (fun s hs ↦ by rw [nu_eq_initial_of_isGaugeFixedLegendreFlow hflow hs])
      (by rw [nu_eq_initial_of_isGaugeFixedLegendreFlow hflow ht]),
    by rw [nu_eq_initial_of_isGaugeFixedLegendreFlow hflow ht]⟩

/-- Evolution of the second curvature component `β(θ, t)` under `IsGaugeFixedLegendreFlow`:
`∂_t β = (f' / ℓ)' + f * ℓ` on `[0, +∞)` when `ℓ(ν₀) > 0`. -/
theorem eqn2_12 {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsGaugeFixedLegendreFlow γ₀ ν₀ f γ ν) (hℓ : ∀ θ, 0 < legendreCurvatureL ν₀ θ)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ legendreCurvatureBeta (γ s) (ν s) θ)
      (deriv (fun u ↦ deriv (f t) u / legendreCurvatureL (ν t) u) θ +
        f t θ * legendreCurvatureL (ν t) θ)
      (Set.Ici 0) t := by
  have hνt : ν t = ν₀ := nu_eq_initial_of_isGaugeFixedLegendreFlow hflow ht
  have hF0 : IsLegendreCurveOn (γ t) ν₀ Set.univ := hνt ▸ hflow.isLegendreCurveOn_univ ht
  have hν₀_cd : ContDiff ℝ ∞ ν₀ := hF0.contDiff_normal_univ
  have hft : ContDiff ℝ ∞ (f t) := contDiff_slice_of_contDiffOn_Ici hflow.2.2.1 ht
  obtain ⟨hdf, hft'⟩ := contDiff_infty_iff_deriv.mp hft
  obtain ⟨hdν₀, _⟩ := contDiff_infty_iff_deriv.mp hν₀_cd
  let γ_t : ℝ → ℝ → ℝ² := fun s u ↦
    (deriv (f s) u / legendreCurvatureL (ν s) u) • legendreMovingNormal (ν s) u + f s u • ν s u
  have hd_deriv_γ : HasDerivWithinAt (fun s ↦ deriv (γ s) θ) (deriv (γ_t t) θ) (Set.Ici 0) t :=
    hasDerivWithinAt_deriv_of_contDiffOn_Ici hflow.1
      (fun s hs u ↦ (hflow.2.2.2.2.2.2 s hs u).1) ht θ
  have hd_inner : HasDerivWithinAt (fun s ↦ ⟪deriv (γ s) θ, legendreMovingNormal ν₀ θ⟫_ℝ)
      ⟪deriv (γ_t t) θ, legendreMovingNormal ν₀ θ⟫_ℝ (Set.Ici 0) t := by
    simpa only [inner_zero_right, zero_add] using
      hd_deriv_γ.inner ℝ (hasDerivWithinAt_const t (Set.Ici 0) (legendreMovingNormal ν₀ θ))
  let g : ℝ → ℝ := fun u ↦ deriv (f t) u / legendreCurvatureL ν₀ u
  have hg_diff : DifferentiableAt ℝ g θ :=
    ((contDiff_infty_iff_deriv.mp hft').1 θ).div
      ((contDiff_infty_iff_deriv.mp hF0.contDiff_legendreCurvatureL_univ).1 θ) (hℓ θ).ne'
  have hdμ : HasDerivAt (legendreMovingNormal ν₀) (-legendreCurvatureL ν₀ θ • ν₀ θ) θ := by
    rw [← hF0.deriv_movingNormal_univ θ]
    exact ((contDiff_infty_iff_deriv.mp hF0.contDiff_legendreMovingNormal_univ).1 θ).hasDerivAt
  have hdν : HasDerivAt ν₀ (legendreCurvatureL ν₀ θ • legendreMovingNormal ν₀ θ) θ := by
    rw [← hF0.deriv_normal_univ θ]
    exact (hdν₀ θ).hasDerivAt
  have hd_γt : HasDerivAt (γ_t t)
      ((g θ • (-legendreCurvatureL ν₀ θ • ν₀ θ) + deriv g θ • legendreMovingNormal ν₀ θ) +
        (f t θ • (legendreCurvatureL ν₀ θ • legendreMovingNormal ν₀ θ) + deriv (f t) θ • ν₀ θ))
      θ := by
    have hfun : γ_t t = g • legendreMovingNormal ν₀ + f t • ν₀ := funext fun u ↦ by
      simp only [γ_t, g, hνt]; rfl
    rw [hfun]
    exact (hg_diff.hasDerivAt.smul hdμ).add ((hdf θ).hasDerivAt.smul hdν)
  have hval : ⟪deriv (γ_t t) θ, legendreMovingNormal ν₀ θ⟫_ℝ =
      deriv (fun u ↦ deriv (f t) u / legendreCurvatureL (ν t) u) θ +
        f t θ * legendreCurvatureL (ν t) θ := by
    rw [hd_γt.deriv, hνt]
    have hμ_self : ⟪legendreMovingNormal ν₀ θ, legendreMovingNormal ν₀ θ⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_legendreMovingNormal, hF0.norm_normal (Set.mem_univ θ),
        one_pow]
    simp only [g, inner_add_left, real_inner_smul_left, hμ_self, inner_self_legendreMovingNormal]
    ring
  rw [← hval]
  exact hd_inner.congr
    (fun s hs ↦ by
      rw [legendreCurvatureBeta_def, nu_eq_initial_of_isGaugeFixedLegendreFlow hflow hs])
    (by rw [legendreCurvatureBeta_def, hνt])

/-- Under `IsGaugeFixedLegendreFlow γ₀ unitOuterNormal f γ ν`, every time slice `t ≥ 0` satisfies
`ν t = unitOuterNormal` and `IsClosedUnitLegendreCurve (γ t)`. -/
theorem isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow {γ₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsGaugeFixedLegendreFlow γ₀ unitOuterNormal f γ ν)
    {t : ℝ} (ht : 0 ≤ t) :
    ν t = unitOuterNormal ∧ IsClosedUnitLegendreCurve (γ t) := by
  have hνt : ν t = unitOuterNormal := nu_eq_initial_of_isGaugeFixedLegendreFlow hflow ht
  exact ⟨hνt, isClosedUnitLegendreCurve_iff.mpr
    ⟨hνt ▸ (hflow.2.2.2.2.2.1 t ht).2.2.2, (hflow.2.2.2.2.2.1 t ht).1⟩⟩

/-- Evolution of the support function `p(θ, t)` in unit-`ℓ` gauge: `∂_t p = f` on `[0, +∞)`. -/
theorem eqn2_6 {γ₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsGaugeFixedLegendreFlow γ₀ unitOuterNormal f γ ν) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ legendreSupportFun (γ s) θ) (f t θ) (Set.Ici 0) t := by
  have hνt : ν t = unitOuterNormal := nu_eq_initial_of_isGaugeFixedLegendreFlow hflow ht
  have hd := ((hflow.2.2.2.2.2.2 t ht θ).1).inner ℝ
    (hasDerivWithinAt_const t (Set.Ici 0) (unitOuterNormal θ))
  simp only [legendreSupportFun_def]
  refine hd.congr_deriv ?_
  rw [hνt, legendreCurvatureL_unitOuterNormal, legendreMovingNormal_unitOuterNormal,
    inner_zero_right, zero_add, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_unitTangent_unitOuterNormal, inner_unitOuterNormal_unitOuterNormal, sub_self,
    Real.sin_zero, Real.cos_zero]
  ring

/-- Evolution of the algebraic length `L(t)` in unit-`ℓ` gauge: `dL/dt = ∫_0^{2π} f(θ, t) dθ` on
`[0, +∞)`. -/
theorem eqn2_7 {γ₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsGaugeFixedLegendreFlow γ₀ unitOuterNormal f γ ν) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ algebraicLength (γ s) (ν s))
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f t θ) (Set.Ici 0) t := by
  have hp_smooth : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ legendreSupportFun (γ s) θ)
      (Set.Ici 0 ×ˢ Set.univ) := by
    simp only [legendreSupportFun_def]
    exact hflow.1.inner ℝ (contDiff_unitOuterNormal.comp_contDiffOn contDiffOn_snd)
  have hd := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hp_smooth
    (fun s hs θ ↦ eqn2_6 hflow hs θ) ht
  refine hd.congr (fun s hs ↦ ?_) ?_
  · obtain ⟨hνs, hclosed⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hflow hs
    rw [hνs, algebraicLength_eq_integral_supportFun hclosed]
  · obtain ⟨hνt, hclosed⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hflow ht
    rw [hνt, algebraicLength_eq_integral_supportFun hclosed]

/-- Evolution of the algebraic area `A(t)` in unit-`ℓ` gauge:
`dA/dt = ∫_0^{2π} β(θ, t) * f(θ, t) dθ` on `[0, +∞)`. -/
theorem eqn2_8 {γ₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsGaugeFixedLegendreFlow γ₀ unitOuterNormal f γ ν) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ algebraicArea (γ s))
      (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ * f t θ)
      (Set.Ici 0) t := by
  let p : ℝ → ℝ → ℝ := fun s θ ↦ legendreSupportFun (γ s) θ
  have hp_smooth : ContDiffOn ℝ ∞ (Function.uncurry p) (Set.Ici 0 ×ˢ Set.univ) := by
    simp only [p, legendreSupportFun_def]
    exact hflow.1.inner ℝ (contDiff_unitOuterNormal.comp_contDiffOn contDiffOn_snd)
  have hp'_smooth : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ deriv (p s) θ)
      (Set.Ici 0 ×ˢ Set.univ) :=
    contDiffOn_deriv_of_contDiffOn_Ici hp_smooth
  have hH_smooth : ContDiffOn ℝ ∞
      (Function.uncurry fun s θ ↦ p s θ ^ 2 - deriv (p s) θ ^ 2) (Set.Ici 0 ×ˢ Set.univ) :=
    (hp_smooth.pow 2).sub (hp'_smooth.pow 2)
  have hH_deriv : ∀ s ≥ 0, ∀ θ : ℝ,
      HasDerivWithinAt (fun τ ↦ p τ θ ^ 2 - deriv (p τ) θ ^ 2)
        (2 * p s θ * f s θ - 2 * deriv (p s) θ * deriv (f s) θ) (Set.Ici 0) s :=
    fun s hs θ ↦ by
      have hd1 := eqn2_6 hflow hs θ
      have hd2 := hasDerivWithinAt_deriv_of_contDiffOn_Ici hp_smooth
        (fun τ hτ u ↦ eqn2_6 hflow hτ u) hs θ
      exact ((hd1.pow 2).sub (hd2.pow 2)).congr_deriv (by ring)
  have hd_int := (hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hH_smooth hH_deriv ht)
    |>.const_mul (1 / 2 : ℝ)
  obtain ⟨hνt, hclosed⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hflow ht
  have hpt : ContDiff ℝ ∞ (p t) := contDiff_legendreSupportFun hclosed
  have hft : ContDiff ℝ ∞ (f t) := contDiff_slice_of_contDiffOn_Ici hflow.2.2.1 ht
  obtain ⟨_, hpt'⟩ := contDiff_infty_iff_deriv.mp hpt
  obtain ⟨hdpt', hpt''⟩ := contDiff_infty_iff_deriv.mp hpt'
  obtain ⟨hdft, hft'⟩ := contDiff_infty_iff_deriv.mp hft
  have hp_per : Function.Periodic (p t) (2 * Real.pi) := periodic_legendreSupportFun hclosed
  have hf_per : Function.Periodic (f t) (2 * Real.pi) := (hflow.2.2.2.2.2.1 t ht).2.2.1
  have hibp : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (deriv (deriv (p t)) θ * f t θ + deriv (p t) θ * deriv (f t) θ) = 0 := by
    rw [integral_two_pi_eq_sub (fun θ ↦ deriv (p t) θ * f t θ)
      (fun θ ↦ deriv (deriv (p t)) θ * f t θ + deriv (p t) θ * deriv (f t) θ)
      (fun θ ↦ (hdpt' θ).hasDerivAt.mul (hdft θ).hasDerivAt)
      ((hpt''.continuous.mul hft.continuous).add (hpt'.continuous.mul hft'.continuous)),
      show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hp_per.deriv 0, hf_per 0, sub_self]
  have hval : (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (2 * p t θ * f t θ - 2 * deriv (p t) θ * deriv (f t) θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ * f t θ := by
    have h1 : ContDiff ℝ ∞ (fun θ ↦ p t θ * f t θ - deriv (p t) θ * deriv (f t) θ) :=
      (hpt.mul hft).sub (hpt'.mul hft')
    have h2 : ContDiff ℝ ∞ (fun θ ↦ deriv (deriv (p t)) θ * f t θ +
        deriv (p t) θ * deriv (f t) θ) := (hpt''.mul hft).add (hpt'.mul hft')
    rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * p t θ * f t θ - 2 * deriv (p t) θ * deriv (f t) θ)) =
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), (p t θ * f t θ - deriv (p t) θ * deriv (f t) θ) by
      rw [← intervalIntegral.integral_const_mul]; congr 1 with θ; ring]
    have hmul : (1 / 2 : ℝ) * (2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (p t θ * f t θ - deriv (p t) θ * deriv (f t) θ)) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (p t θ * f t θ - deriv (p t) θ * deriv (f t) θ)) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (deriv (deriv (p t)) θ * f t θ + deriv (p t) θ * deriv (f t) θ) := by
      rw [hibp]; ring
    rw [hmul, ← intervalIntegral.integral_add (h1.continuous.intervalIntegrable _ _)
      (h2.continuous.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hνt, legendreCurvatureBeta_eq_supportFun_add_deriv_deriv hclosed θ]
    dsimp only [p]; ring
  rw [← hval]
  exact hd_int.congr
    (fun s hs ↦ by
      dsimp only [p]
      exact algebraicArea_eq_half_integral_sq_sub_deriv_sq
        (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hflow hs).2)
    (by
      dsimp only [p]
      exact algebraicArea_eq_half_integral_sq_sub_deriv_sq hclosed)

/-- Evolution of the curvature quantity `β(θ, t)` in unit-`ℓ` gauge: `∂_t β = f_θθ + f` on
`[0, +∞)`. -/
theorem eqn2_9 {γ₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsGaugeFixedLegendreFlow γ₀ unitOuterNormal f γ ν) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ legendreCurvatureBeta (γ s) (ν s) θ)
      (deriv (deriv (f t)) θ + f t θ) (Set.Ici 0) t := by
  have hd := eqn2_12 hflow (fun u ↦ by simp [legendreCurvatureL_unitOuterNormal]) ht θ
  rwa [nu_eq_initial_of_isGaugeFixedLegendreFlow hflow ht,
    show (fun u ↦ deriv (f t) u / legendreCurvatureL unitOuterNormal u) = deriv (f t) from
      funext fun u ↦ by simp [legendreCurvatureL_unitOuterNormal],
    legendreCurvatureL_unitOuterNormal, mul_one] at hd

/-- Combined evolution equations for `p`, `L`, `A`, and `β` along a unit-`ℓ` gauge-fixed Legendre
curve flow. -/
theorem lem2_1 {γ₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsGaugeFixedLegendreFlow γ₀ unitOuterNormal f γ ν) :
    (∀ t ≥ 0, ∀ θ : ℝ,
      HasDerivWithinAt (fun s ↦ legendreSupportFun (γ s) θ) (f t θ) (Set.Ici 0) t) ∧
    (∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ algebraicLength (γ s) (ν s))
        (∫ θ in (0 : ℝ)..(2 * Real.pi), f t θ) (Set.Ici 0) t) ∧
    (∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ algebraicArea (γ s))
        (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ * f t θ)
        (Set.Ici 0) t) ∧
    (∀ t ≥ 0, ∀ θ : ℝ,
      HasDerivWithinAt (fun s ↦ legendreCurvatureBeta (γ s) (ν s) θ)
        (deriv (deriv (f t)) θ + f t θ) (Set.Ici 0) t) :=
  ⟨fun _ ht θ ↦ eqn2_6 hflow ht θ,
   fun _ ht ↦ eqn2_7 hflow ht,
   fun _ ht ↦ eqn2_8 hflow ht,
   fun _ ht θ ↦ eqn2_9 hflow ht θ⟩

end Papers.arxiv_2404_11872
