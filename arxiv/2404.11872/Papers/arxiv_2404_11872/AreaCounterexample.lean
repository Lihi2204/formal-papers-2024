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
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_11872.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2404_11872.AreaPreserving
import Papers.arxiv_2404_11872.Flows
import Papers.arxiv_2404_11872.TangentialFlow
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Counterexample for Literal Unnormalized Area-Preserving Model Flow (`arXiv:2404.11872`)

Disproof of tangential equivalence between the literal unnormalized area-preserving model flow
(`IsUnnormalizedAreaModelFlow`) and the gauge-fixed unit-`ℓ` flow (`IsAreaPreservingUnitFlow`) on
the explicit smooth closed `ℓ`-convex Legendre curve `p₀(θ) = 5 + (1 / 2) cos(2θ)`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `unnormalizedAreaCounterexampleSupportFun`, `unnormalizedAreaCounterexample_invariants`:
  explicit initial data `p₀(θ) = 5 + (1 / 2) cos(2θ)` with `L₀ = 10π > 0` and `A₀ = (197 / 8)π > 0`.
* `not_tangentiallyEquivalent_unnormalizedAreaModelFlow`: no tangential reparametrization of the
  unit-`ℓ` flow solves the literal unnormalized area-model PDE.
-/

public section

namespace Papers.arxiv_2404_11872

open Geometry MeasureTheory Set Filter intervalIntegral FourierSeries
open scoped ContDiff InnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma integral_two_pi_deriv_eq_zero' {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g θ = 0 := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ (hd θ).hasDerivAt)
    (hc.intervalIntegrable _ _), show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper 0,
    sub_self]

/-! ### 7. Disproof of tangential equivalence for literal unnormalized area-model flow -/

/-- Support function `p₀(θ) = 5 + (1 / 2) cos(2θ)` used to refute tangential equivalence between
`IsUnnormalizedAreaModelFlow` and `IsAreaPreservingUnitFlow`. -/
noncomputable def unnormalizedAreaCounterexampleSupportFun (θ : ℝ) : ℝ :=
  5 + (1 / 2) * Real.cos (2 * θ)

theorem unnormalizedAreaCounterexampleSupportFun_def :
    unnormalizedAreaCounterexampleSupportFun = fun θ ↦ 5 + (1 / 2) * Real.cos (2 * θ) := by rfl

@[simp, grind =] theorem unnormalizedAreaCounterexampleSupportFun_apply (θ : ℝ) :
    unnormalizedAreaCounterexampleSupportFun θ = 5 + (1 / 2) * Real.cos (2 * θ) := by rfl

private lemma counterexample_beta_deriv (θ : ℝ) :
    ContDiff ℝ ∞ unnormalizedAreaCounterexampleSupportFun ∧
    Function.Periodic unnormalizedAreaCounterexampleSupportFun (2 * Real.pi) ∧
    deriv unnormalizedAreaCounterexampleSupportFun θ = -Real.sin (2 * θ) ∧
    legendreCurvatureBeta (curveOfSupportFun unnormalizedAreaCounterexampleSupportFun)
      unitOuterNormal θ = 5 - (3 / 2) * Real.cos (2 * θ) ∧
    deriv (legendreCurvatureBeta (curveOfSupportFun unnormalizedAreaCounterexampleSupportFun)
      unitOuterNormal) θ = 3 * Real.sin (2 * θ) := by
  have hp₀_cd : ContDiff ℝ ∞ unnormalizedAreaCounterexampleSupportFun := by
    rw [unnormalizedAreaCounterexampleSupportFun_def]; fun_prop
  have hp₀_per : Function.Periodic unnormalizedAreaCounterexampleSupportFun (2 * Real.pi) :=
    fun u ↦ by
      simp only [unnormalizedAreaCounterexampleSupportFun_apply,
        show 2 * (u + 2 * Real.pi) = 2 * u + 2 * Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
  have hd1 : deriv unnormalizedAreaCounterexampleSupportFun = fun u ↦ -Real.sin (2 * u) :=
    funext fun u ↦ by
      rw [unnormalizedAreaCounterexampleSupportFun_def]
      exact (((hasDerivAt_const u (5 : ℝ)).add
        (((Real.hasDerivAt_cos (2 * u)).comp u ((hasDerivAt_id u).const_mul (2 : ℝ))).const_mul
          (1 / 2 : ℝ))).congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv unnormalizedAreaCounterexampleSupportFun) =
      fun u ↦ -2 * Real.cos (2 * u) := funext fun u ↦ by
    rw [hd1]
    exact ((((Real.hasDerivAt_sin (2 * u)).comp u
      ((hasDerivAt_id u).const_mul (2 : ℝ))).neg).congr_deriv (by ring)).deriv
  have hβ_fn : legendreCurvatureBeta (curveOfSupportFun unnormalizedAreaCounterexampleSupportFun)
      unitOuterNormal = fun u ↦ 5 - (3 / 2) * Real.cos (2 * u) := funext fun u ↦ by
    rw [legendreCurvatureBeta_curveOfSupportFun hp₀_cd u, hd2,
      unnormalizedAreaCounterexampleSupportFun_apply]
    ring
  have hβ' : deriv (legendreCurvatureBeta
      (curveOfSupportFun unnormalizedAreaCounterexampleSupportFun) unitOuterNormal) θ =
      3 * Real.sin (2 * θ) := by
    rw [hβ_fn]
    exact (((hasDerivAt_const θ (5 : ℝ)).sub
      (((Real.hasDerivAt_cos (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul (2 : ℝ))).const_mul
        (3 / 2 : ℝ))).congr_deriv (by ring)).deriv
  exact ⟨hp₀_cd, hp₀_per, congrFun hd1 θ, congrFun hβ_fn θ, hβ'⟩

/-- Geometric invariants of the counterexample curve for `unnormalizedAreaCounterexampleSupportFun`:
closed unit-`ℓ` Legendre curve with `L₀ = 10π > 0` and `A₀ = 197π / 8 > 0`. -/
theorem unnormalizedAreaCounterexample_invariants :
    let γ₀ := curveOfSupportFun unnormalizedAreaCounterexampleSupportFun
    IsClosedUnitLegendreCurve γ₀ ∧
      algebraicLength γ₀ unitOuterNormal = 10 * Real.pi ∧
      algebraicArea γ₀ = 197 * Real.pi / 8 ∧
      0 < algebraicArea γ₀ ∧
      0 < algebraicLength γ₀ unitOuterNormal := by
  intro γ₀
  obtain ⟨hp₀_cd, hp₀_per, _, _, _⟩ := counterexample_beta_deriv 0
  have hclosed := isClosedUnitLegendreCurve_curveOfSupportFun hp₀_cd hp₀_per
  have hs2 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 0 + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_zero]
  have hs4 : Real.sin (4 * (2 * Real.pi)) = 0 := by
    rw [show 4 * (2 * Real.pi) =
        0 + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi,
      Real.sin_zero]
  have hL : algebraicLength γ₀ unitOuterNormal = 10 * Real.pi := by
    rw [algebraicLength_eq_integral_supportFun hclosed, legendreSupportFun_curveOfSupportFun,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ ↦ 5 * θ + (1 / 4) * Real.sin (2 * θ))
        (fun θ _ ↦ (((hasDerivAt_id θ).const_mul (5 : ℝ)).add
          (((Real.hasDerivAt_sin (2 * θ)).comp θ
            ((hasDerivAt_id θ).const_mul (2 : ℝ))).const_mul (1 / 4 : ℝ))).congr_deriv
          (by simp only [unnormalizedAreaCounterexampleSupportFun_apply]; ring))
        (hp₀_cd.continuous.intervalIntegrable _ _)]
    simp only [mul_zero, Real.sin_zero, hs2]; ring
  have hA : algebraicArea γ₀ = 197 * Real.pi / 8 := by
    rw [algebraicArea_eq_half_integral_sq_sub_deriv_sq hclosed,
      legendreSupportFun_curveOfSupportFun]
    have hpw : ∀ θ, unnormalizedAreaCounterexampleSupportFun θ ^ 2 -
        deriv unnormalizedAreaCounterexampleSupportFun θ ^ 2 =
        (197 / 8) + 5 * Real.cos (2 * θ) + (5 / 8) * Real.cos (4 * θ) := fun θ ↦ by
      have hd1 := (counterexample_beta_deriv θ).2.2.1
      have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
        rw [show 4 * θ = 2 * (2 * θ) by ring]; exact Real.cos_two_mul (2 * θ)
      rw [unnormalizedAreaCounterexampleSupportFun_apply, hd1, hc4]
      linear_combination -(Real.cos_sq_add_sin_sq (2 * θ))
    simp_rw [hpw]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ ↦ (197 / 8) * θ + (5 / 2) * Real.sin (2 * θ) + (5 / 32) * Real.sin (4 * θ))
      (fun θ _ ↦ ((((hasDerivAt_id θ).const_mul (197 / 8 : ℝ)).add
        (((Real.hasDerivAt_sin (2 * θ)).comp θ
          ((hasDerivAt_id θ).const_mul (2 : ℝ))).const_mul (5 / 2 : ℝ))).add
        (((Real.hasDerivAt_sin (4 * θ)).comp θ
          ((hasDerivAt_id θ).const_mul (4 : ℝ))).const_mul (5 / 32 : ℝ))).congr_deriv (by ring))
      ((by fun_prop : Continuous fun θ ↦
        (197 / 8 : ℝ) + 5 * Real.cos (2 * θ) + (5 / 8) * Real.cos (4 * θ)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.sin_zero, hs2, hs4]; ring
  exact ⟨hclosed, hL, hA, by rw [hA]; positivity, by rw [hL]; positivity⟩

private lemma integral_two_pi_comp_equivariant {f φ : ℝ → ℝ} (hf : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hφ : ContDiff ℝ ∞ φ)
    (hφ_eq : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (φ θ) * deriv φ θ =
      ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
  have hcomp := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 2 * Real.pi)
    (fun θ _ ↦ ((contDiff_infty_iff_deriv.mp hφ).1 θ).hasDerivAt)
    (contDiff_infty_iff_deriv.mp hφ).2.continuous.continuousOn hf
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), (f ∘ φ) θ * deriv φ θ = _
  rw [hcomp, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hφ_eq 0,
    hf_per.intervalIntegral_add_eq (φ 0) 0, zero_add]

/-- Disproof of tangential equivalence between the literal unnormalized area-model flow
`IsUnnormalizedAreaModelFlow` and the unit-`ℓ` area-preserving flow `IsAreaPreservingUnitFlow` on
the concrete closed `ℓ`-convex Legendre curve with `p₀(θ) = 5 + (1 / 2) cos(2θ)` (`A₀ > 0`,
`L₀ > 0`). -/
theorem not_tangentiallyEquivalent_unnormalizedAreaModelFlow :
    let p₀ : ℝ → ℝ := fun θ ↦ 5 + (1 / 2) * Real.cos (2 * θ)
    let γ₀ : ℝ → ℝ² := curveOfSupportFun p₀
    ¬ ∃ (γ ν γu νu : ℝ → ℝ → ℝ²) (φ : ℝ → ℝ → ℝ),
      IsUnnormalizedAreaModelFlow γ₀ γ ν ∧
      IsAreaPreservingUnitFlow γ₀ γu νu ∧
      ContDiffOn ℝ ∞ (Function.uncurry φ) (Set.Ici 0 ×ˢ Set.univ) ∧
      (∀ t ≥ 0, ∀ θ, 0 < deriv (φ t) θ) ∧
      (∀ t ≥ 0, ∀ θ, φ t (θ + 2 * Real.pi) = φ t θ + 2 * Real.pi) ∧
      (∀ t ≥ 0, ∀ θ, γ t θ = γu t (φ t θ) ∧ ν t θ = unitOuterNormal (φ t θ)) := by
  change ¬ ∃ (γ ν γu νu : ℝ → ℝ → ℝ²) (φ : ℝ → ℝ → ℝ),
    IsUnnormalizedAreaModelFlow (curveOfSupportFun unnormalizedAreaCounterexampleSupportFun) γ ν ∧
    IsAreaPreservingUnitFlow (curveOfSupportFun unnormalizedAreaCounterexampleSupportFun) γu νu ∧
    ContDiffOn ℝ ∞ (Function.uncurry φ) (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ t ≥ 0, ∀ θ, 0 < deriv (φ t) θ) ∧
    (∀ t ≥ 0, ∀ θ, φ t (θ + 2 * Real.pi) = φ t θ + 2 * Real.pi) ∧
    (∀ t ≥ 0, ∀ θ, γ t θ = γu t (φ t θ) ∧ ν t θ = unitOuterNormal (φ t θ))
  rintro ⟨γ, ν, γu, νu, φ, hunnorm, hunit, hφ_cd, hφ_pos, hφ_eq, hconj⟩
  let γ₀ := curveOfSupportFun unnormalizedAreaCounterexampleSupportFun
  obtain ⟨hℓ_pos, hgen⟩ := isUnnormalizedAreaModelFlow_iff.mp hunnorm
  obtain ⟨hγ_cd, hν_cd, _, hγ0, hν0, _, hgen_ev⟩ := isGeneralLegendreFlow_iff.mp hgen
  have hgu := isAreaPreservingUnitFlow_iff.mp hunit
  have hgu' := isGaugeFixedLegendreFlow_iff.mp hgu
  obtain ⟨hclosed0, hL0_eq, _, hA0_pos, hL0_pos⟩ := unnormalizedAreaCounterexample_invariants
  have hLu_pos := (algebraicLength_pos_and_area_const_of_isAreaPreservingUnitFlow hunit
    hA0_pos hL0_pos.le).1
  have hL_eq_all : ∀ t ≥ 0,
      algebraicLength (γ t) (ν t) = algebraicLength (γu t) unitOuterNormal := by
    intro t ht
    obtain ⟨_, hclosed_u⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hgu ht
    have hφt_cd := contDiff_slice_of_contDiffOn_Ici hφ_cd ht
    rw [show γ t = γu t ∘ φ t from funext fun u ↦ (hconj t ht u).1,
      show ν t = unitOuterNormal ∘ φ t from funext fun u ↦ (hconj t ht u).2]
    exact algebraicLength_comp_eq (hclosed_u.contDiff.of_le (by decide))
      (contDiff_unitOuterNormal (n := ∞)).continuous hclosed_u.periodic periodic_unitOuterNormal
      (hφt_cd.of_le (by decide)) (hφ_eq t ht)
  -- Step 1: Curvature scaling and equality of normal velocities along the reparametrization.
  have hspeed_eq : ∀ t ≥ 0, ∀ θ : ℝ,
      legendreCurvatureBeta (γ t) (ν t) θ - areaNonlocalTerm (γ t) (ν t) =
        legendreCurvatureBeta (γ t) (ν t) θ / legendreCurvatureL (ν t) θ -
          invariantAreaNonlocalTerm (γ t) (ν t) := by
    intro t ht θ
    obtain ⟨hνut, hclosed_u⟩ := isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow hgu ht
    have hφt_cd := contDiff_slice_of_contDiffOn_Ici hφ_cd ht
    have hγt_eq : γ t = γu t ∘ φ t := funext fun u ↦ (hconj t ht u).1
    have hνt_eq : ν t = unitOuterNormal ∘ φ t := funext fun u ↦ (hconj t ht u).2
    have hℓ_eq : ∀ u, legendreCurvatureL (ν t) u = deriv (φ t) u := fun u ↦ by
      rw [hνt_eq, legendreCurvatureL_comp (differentiable_unitOuterNormal (φ t u))
        ((contDiff_infty_iff_deriv.mp hφt_cd).1 u), legendreCurvatureL_unitOuterNormal, mul_one]
    have hβ_eq : ∀ u, legendreCurvatureBeta (γ t) (ν t) u =
        deriv (φ t) u * legendreCurvatureBeta (γu t) unitOuterNormal (φ t u) := fun u ↦ by
      rw [hγt_eq, hνt_eq, legendreCurvatureBeta_comp
        ((contDiff_infty_iff_deriv.mp hclosed_u.contDiff).1 (φ t u))
        ((contDiff_infty_iff_deriv.mp hφt_cd).1 u)]
    have hinv_eq : invariantAreaNonlocalTerm (γ t) (ν t) = areaNonlocalTerm (γu t) (νu t) := by
      rw [invariantAreaNonlocalTerm_def, areaNonlocalTerm_def, hL_eq_all t ht, hνut]
      congr 1
      have hpw : ∀ u, legendreCurvatureBeta (γ t) (ν t) u ^ 2 / legendreCurvatureL (ν t) u =
          legendreCurvatureBeta (γu t) unitOuterNormal (φ t u) ^ 2 * deriv (φ t) u := fun u ↦ by
        rw [hβ_eq u, hℓ_eq u]; field_simp [(hφ_pos t ht u).ne']
      simp_rw [hpw]
      have hf2 : Continuous fun u ↦ legendreCurvatureBeta (γu t) unitOuterNormal u ^ 2 :=
        hclosed_u.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ.continuous.pow 2
      exact integral_two_pi_comp_equivariant hf2
        (fun u ↦ by
          dsimp only; rw [periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hclosed_u u])
        hφt_cd (hφ_eq t ht)
    let S : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.univ
    have hdf : HasFDerivWithinAt (Function.uncurry γu)
        (fderivWithin ℝ (Function.uncurry γu) S (t, φ t θ)) S (t, φ t θ) :=
      ((hgu'.1 (t, φ t θ) ⟨ht, trivial⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hφ_time : DifferentiableWithinAt ℝ (fun s ↦ φ s θ) (Set.Ici 0) t :=
      ((contDiffOn_time_slice_of_contDiffOn_Ici hφ_cd θ) t ht).differentiableWithinAt (by simp)
    let c := derivWithin (fun s ↦ φ s θ) (Set.Ici 0) t
    have hpath : HasDerivWithinAt (fun s : ℝ ↦ (s, φ s θ)) (1, c) (Set.Ici 0) t :=
      ((hasDerivWithinAt_id t (Set.Ici 0)).hasFDerivWithinAt.prodMk
        hφ_time.hasDerivWithinAt.hasFDerivWithinAt).hasDerivWithinAt.congr_deriv
        (by ext <;> simp [c])
    have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt (l := Function.uncurry γu) t hdf hpath
      (fun s hs ↦ Set.mem_prod.mpr ⟨hs, Set.mem_univ _⟩)
    have hL10 : fderivWithin ℝ (Function.uncurry γu) S (t, φ t θ) (1, 0) =
        (deriv (fun u ↦ legendreCurvatureBeta (γu t) (νu t) u -
            areaNonlocalTerm (γu t) (νu t)) (φ t θ) /
          legendreCurvatureL (νu t) (φ t θ)) • legendreMovingNormal (νu t) (φ t θ) +
        (legendreCurvatureBeta (γu t) (νu t) (φ t θ) -
          areaNonlocalTerm (γu t) (νu t)) • νu t (φ t θ) := by
      have hp1 : HasDerivWithinAt (fun s : ℝ ↦ (s, φ t θ)) (1, 0) (Set.Ici 0) t :=
        ((hasDerivWithinAt_id t (Set.Ici 0)).hasFDerivWithinAt.prodMk
          (hasDerivWithinAt_const t (Set.Ici 0) (φ t θ)).hasFDerivWithinAt
          |>.hasDerivWithinAt).congr_deriv (by simp)
      exact UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffOn_Ici 0 t ht)
        (HasFDerivWithinAt.comp_hasDerivWithinAt (l := Function.uncurry γu) t hdf hp1
          (fun s hs ↦ Set.mem_prod.mpr ⟨hs, Set.mem_univ _⟩))
        (hgu'.2.2.2.2.2.2 t ht (φ t θ)).1
    have hL01 : fderivWithin ℝ (Function.uncurry γu) S (t, φ t θ) (0, 1) =
        deriv (γu t) (φ t θ) := by
      have hp2 : HasDerivAt (fun u : ℝ ↦ (t, u)) (0, 1) (φ t θ) :=
        ((hasDerivAt_const (φ t θ) t).hasFDerivAt.prodMk
          (hasDerivAt_id (φ t θ)).hasFDerivAt).hasDerivAt.congr_deriv (by simp)
      exact (hdf.comp_hasDerivAt (φ t θ) hp2
        (Eventually.of_forall fun _ ↦ ⟨ht, trivial⟩)).deriv.symm
    have hdeq := UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffOn_Ici 0 t ht)
      (hgen_ev t ht θ).1
      (hcomp.congr (fun s hs ↦ (hconj s hs θ).1) (hconj t ht θ).1)
    have hlin : fderivWithin ℝ (Function.uncurry γu) S (t, φ t θ) (1, c) =
        fderivWithin ℝ (Function.uncurry γu) S (t, φ t θ) (1, 0) +
          c • fderivWithin ℝ (Function.uncurry γu) S (t, φ t θ) (0, 1) := by
      rw [show ((1 : ℝ), c) = (1, 0) + c • (0, 1) by ext <;> simp, map_add, map_smul]
    have hinner := congrArg (fun v : ℝ² ↦ ⟪v, ν t θ⟫_ℝ) (hdeq.trans hlin)
    rw [hL10, hL01, (hconj t ht θ).2, hνut] at hinner
    have hμ_norm : ⟪legendreMovingNormal (ν t) θ, unitOuterNormal (φ t θ)⟫_ℝ = 0 := by
      rw [← (hconj t ht θ).2, inner_legendreMovingNormal_self]
    have hγu_ortho : ⟪deriv (γu t) (φ t θ), unitOuterNormal (φ t θ)⟫_ℝ = 0 :=
      (isLegendreCurveOn_univ_iff.mp hclosed_u.isLegendreCurveOn_univ).2.2.2 (φ t θ)
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hμ_norm,
      inner_unitOuterNormal_unitOuterNormal, sub_self, Real.cos_zero, inner_add_left,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      legendreMovingNormal_unitOuterNormal, inner_unitTangent_unitOuterNormal, sub_self,
      Real.sin_zero, inner_unitOuterNormal_unitOuterNormal, sub_self, Real.cos_zero,
      hγu_ortho] at hinner
    have hβ_div : legendreCurvatureBeta (γ t) (ν t) θ / legendreCurvatureL (ν t) θ =
        legendreCurvatureBeta (γu t) unitOuterNormal (φ t θ) := by
      rw [hβ_eq θ, hℓ_eq θ, mul_div_cancel_left₀ _ (hφ_pos t ht θ).ne']
    rw [hβ_div, hinv_eq, hνut]; linarith
  -- Step 2: Integrate the discrepancy to get `E(t) = 0` for all `t ≥ 0`.
  let I₁ : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
    legendreCurvatureBeta (γ t) (ν t) θ * (1 - (legendreCurvatureL (ν t) θ)⁻¹)
  let I₂ : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
    legendreCurvatureBeta (γ t) (ν t) θ ^ 2 * (1 - (legendreCurvatureL (ν t) θ)⁻¹)
  let E : ℝ → ℝ := fun t ↦ algebraicLength (γ t) (ν t) * I₁ t - 2 * Real.pi * I₂ t
  have hE_zero : ∀ t ≥ 0, E t = 0 := fun t ht ↦ by
    have hFt := hgen.isLegendreCurveOn_univ ht
    have hβc := hFt.contDiff_legendreCurvatureBeta_univ.continuous
    have hℓc := hFt.contDiff_legendreCurvatureL_univ.continuous
    have hLt_ne : algebraicLength (γ t) (ν t) ≠ 0 := by
      rw [hL_eq_all t ht]; exact (hLu_pos t ht).ne'
    have hI1 : I₁ t = (2 * Real.pi) *
        (areaNonlocalTerm (γ t) (ν t) - invariantAreaNonlocalTerm (γ t) (ν t)) := by
      dsimp only [I₁]
      simp_rw [show ∀ θ, legendreCurvatureBeta (γ t) (ν t) θ *
          (1 - (legendreCurvatureL (ν t) θ)⁻¹) =
          areaNonlocalTerm (γ t) (ν t) - invariantAreaNonlocalTerm (γ t) (ν t) from fun θ ↦ by
        rw [mul_sub, mul_one, ← div_eq_mul_inv]; linarith [hspeed_eq t ht θ]]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hI2 : I₂ t = (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ ^ 2) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          legendreCurvatureBeta (γ t) (ν t) θ ^ 2 / legendreCurvatureL (ν t) θ := by
      dsimp only [I₂]; simp_rw [mul_sub, mul_one, ← div_eq_mul_inv]
      have h1 : Continuous fun θ ↦ legendreCurvatureBeta (γ t) (ν t) θ ^ 2 := hβc.pow 2
      have h2 : Continuous fun θ ↦
          legendreCurvatureBeta (γ t) (ν t) θ ^ 2 / legendreCurvatureL (ν t) θ :=
        h1.div hℓc fun θ ↦ (hℓ_pos t ht θ).ne'
      exact intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)
    dsimp only [E]
    rw [hI1, hI2, areaNonlocalTerm_def, invariantAreaNonlocalTerm_def]
    field_simp [hLt_ne]; ring
  -- Step 3: Differentiate `E(t) = 0` at `t = 0`.
  have hβ_cd := contDiffOn_legendreCurvatureBeta_of_contDiffOn_Ici hγ_cd hν_cd
  have hℓ_inv_cd : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦ 1 - (legendreCurvatureL (ν s) θ)⁻¹)
      (Set.Ici 0 ×ˢ Set.univ) :=
    contDiffOn_const.sub ((contDiffOn_legendreCurvatureL_of_contDiffOn_Ici hν_cd).inv
      fun p hp ↦ (hℓ_pos p.1 hp.1 p.2).ne')
  have hβ0_eq : legendreCurvatureBeta (γ 0) (ν 0) =
      legendreCurvatureBeta γ₀ unitOuterNormal := by rw [hγ0, hν0]
  have hℓ0_eq : ∀ θ, legendreCurvatureL (ν 0) θ = 1 := fun θ ↦ by
    rw [hν0, legendreCurvatureL_unitOuterNormal]
  let g : ℝ → ℝ := fun u ↦ -(legendreCurvatureBeta γ₀ unitOuterNormal u *
      deriv (legendreCurvatureBeta γ₀ unitOuterNormal) u) /
    (1 + legendreCurvatureBeta γ₀ unitOuterNormal u ^ 2)
  have hg_at0 : (fun u ↦ -(legendreCurvatureBeta (γ 0) (ν 0) u *
      deriv (fun w ↦ legendreCurvatureBeta (γ 0) (ν 0) w - areaNonlocalTerm (γ 0) (ν 0)) u) /
      (legendreCurvatureL (ν 0) u ^ 2 + legendreCurvatureBeta (γ 0) (ν 0) u ^ 2)) = g :=
    funext fun u ↦ by
      dsimp only [g]; rw [hβ0_eq, hℓ0_eq u, one_pow, deriv_sub_const]
  have hd_inv : ∀ s ≥ 0, ∀ θ, HasDerivWithinAt (fun τ ↦ 1 - (legendreCurvatureL (ν τ) θ)⁻¹)
      (deriv (fun u ↦ -(legendreCurvatureBeta (γ s) (ν s) u *
          deriv (fun w ↦ legendreCurvatureBeta (γ s) (ν s) w - areaNonlocalTerm (γ s) (ν s)) u) /
          (legendreCurvatureL (ν s) u ^ 2 + legendreCurvatureBeta (γ s) (ν s) u ^ 2)) θ /
        legendreCurvatureL (ν s) θ ^ 2) (Set.Ici 0) s := fun s hs θ ↦
    (((hgen.hasDerivWithinAt_ell hℓ_pos hs θ).inv (hℓ_pos s hs θ).ne').const_sub 1).congr_deriv
      (by ring)
  have hdI1 : HasDerivWithinAt I₁
      (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ₀ unitOuterNormal θ * deriv g θ)
      (Set.Ici 0) 0 := by
    have hcd : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦
        legendreCurvatureBeta (γ s) (ν s) θ * (1 - (legendreCurvatureL (ν s) θ)⁻¹))
        (Set.Ici 0 ×ˢ Set.univ) :=
      hβ_cd.mul hℓ_inv_cd
    refine (hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hcd
      (fun s hs θ ↦ (hgen.hasDerivWithinAt_beta hℓ_pos hs θ).mul (hd_inv s hs θ))
      le_rfl).congr_deriv (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    rw [hg_at0, hβ0_eq, hℓ0_eq θ, inv_one, sub_self, mul_zero, zero_add, one_pow, div_one]
  have hdI2 : HasDerivWithinAt I₂
      (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2 * deriv g θ)
      (Set.Ici 0) 0 := by
    have hcd : ContDiffOn ℝ ∞ (Function.uncurry fun s θ ↦
        legendreCurvatureBeta (γ s) (ν s) θ ^ 2 * (1 - (legendreCurvatureL (ν s) θ)⁻¹))
        (Set.Ici 0 ×ˢ Set.univ) :=
      (hβ_cd.pow 2).mul hℓ_inv_cd
    refine (hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hcd
      (fun s hs θ ↦ ((hgen.hasDerivWithinAt_beta hℓ_pos hs θ).pow 2).mul (hd_inv s hs θ))
      le_rfl).congr_deriv (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    change _ * (1 - (legendreCurvatureL (ν 0) θ)⁻¹) +
      legendreCurvatureBeta (γ 0) (ν 0) θ ^ 2 * _ = _
    rw [hg_at0, hβ0_eq, hℓ0_eq θ, inv_one, sub_self, mul_zero, zero_add, one_pow, div_one]
  have hdE : HasDerivWithinAt E
      (algebraicLength γ₀ unitOuterNormal *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ₀ unitOuterNormal θ * deriv g θ) -
        2 * Real.pi *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2 * deriv g θ))
      (Set.Ici 0) 0 := by
    refine (((hgen.hasDerivWithinAt_algebraicLength hℓ_pos le_rfl).mul hdI1).sub
      (hdI2.const_mul (2 * Real.pi))).congr_deriv ?_
    have hI1_0 : I₁ 0 = 0 := by simp [I₁, hℓ0_eq]
    rw [hI1_0, mul_zero, zero_add, hγ0, hν0]
  have hE'_zero : algebraicLength γ₀ unitOuterNormal *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ₀ unitOuterNormal θ * deriv g θ) -
      2 * Real.pi *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2 * deriv g θ) = 0 :=
    UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffOn_Ici 0 0 le_rfl) hdE
      ((hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr hE_zero (hE_zero 0 le_rfl))
  -- Step 4: Integration by parts produces a strictly positive integral equal to `0`, contradiction.
  have hβ0_cd := hclosed0.isLegendreCurveOn_univ.contDiff_legendreCurvatureBeta_univ
  have hβ0_per := periodic_legendreCurvatureBeta_of_isClosedUnitLegendreCurve hclosed0
  have hβ0'_cd := (contDiff_infty_iff_deriv.mp hβ0_cd).2
  have hg_cd : ContDiff ℝ ∞ g :=
    ((hβ0_cd.mul hβ0'_cd).neg).div (contDiff_const.add (hβ0_cd.pow 2))
      fun u ↦ (by positivity : 0 < 1 + legendreCurvatureBeta γ₀ unitOuterNormal u ^ 2).ne'
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    dsimp only [g, γ₀]; rw [hβ0_per u, hβ0_per.deriv u]
  let h : ℝ → ℝ := fun u ↦
    algebraicLength γ₀ unitOuterNormal * legendreCurvatureBeta γ₀ unitOuterNormal u -
    2 * Real.pi * legendreCurvatureBeta γ₀ unitOuterNormal u ^ 2
  have hh_cd : ContDiff ℝ ∞ h := (contDiff_const.mul hβ0_cd).sub (contDiff_const.mul (hβ0_cd.pow 2))
  have hh_deriv : ∀ u, deriv h u = deriv (legendreCurvatureBeta γ₀ unitOuterNormal) u *
      (algebraicLength γ₀ unitOuterNormal -
        4 * Real.pi * legendreCurvatureBeta γ₀ unitOuterNormal u) :=
    fun u ↦ (((((contDiff_infty_iff_deriv.mp hβ0_cd).1 u).hasDerivAt.const_mul _).sub
      ((((contDiff_infty_iff_deriv.mp hβ0_cd).1 u).hasDerivAt.pow 2).const_mul _)).congr_deriv
      (by ring)).deriv
  have hibp : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun u ↦ h u * g u) θ = 0 :=
    integral_two_pi_deriv_eq_zero' ((hh_cd.mul hg_cd).of_le (by decide))
      fun u ↦ by dsimp only [h, γ₀]; rw [hβ0_per u, hg_per u]
  let F : ℝ → ℝ := fun θ ↦
    (legendreCurvatureBeta γ₀ unitOuterNormal θ *
      deriv (legendreCurvatureBeta γ₀ unitOuterNormal) θ ^ 2 /
      (1 + legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2)) *
    (4 * Real.pi * legendreCurvatureBeta γ₀ unitOuterNormal θ - algebraicLength γ₀ unitOuterNormal)
  have hF_int_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ = 0 := by
    have hcA : Continuous fun θ ↦ deriv h θ * g θ :=
      (contDiff_infty_iff_deriv.mp hh_cd).2.continuous.mul hg_cd.continuous
    have hcB : Continuous fun θ ↦ h θ * deriv g θ :=
      hh_cd.continuous.mul (contDiff_infty_iff_deriv.mp hg_cd).2.continuous
    simp_rw [show ∀ θ, deriv (fun u ↦ h u * g u) θ = deriv h θ * g θ + h θ * deriv g θ from
      fun θ ↦ (((contDiff_infty_iff_deriv.mp hh_cd).1 θ).hasDerivAt.mul
        ((contDiff_infty_iff_deriv.mp hg_cd).1 θ).hasDerivAt).deriv] at hibp
    rw [intervalIntegral.integral_add (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _)]
      at hibp
    have hB_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * deriv g θ = 0 := by
      have hc1 : Continuous fun θ ↦ algebraicLength γ₀ unitOuterNormal *
          (legendreCurvatureBeta γ₀ unitOuterNormal θ * deriv g θ) :=
        continuous_const.mul
          (hβ0_cd.continuous.mul (contDiff_infty_iff_deriv.mp hg_cd).2.continuous)
      have hc2 : Continuous fun θ ↦ (2 * Real.pi) *
          (legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2 * deriv g θ) :=
        continuous_const.mul ((hβ0_cd.continuous.pow 2).mul
          (contDiff_infty_iff_deriv.mp hg_cd).2.continuous)
      simp_rw [show ∀ θ, h θ * deriv g θ =
          algebraicLength γ₀ unitOuterNormal *
            (legendreCurvatureBeta γ₀ unitOuterNormal θ * deriv g θ) -
          (2 * Real.pi) *
            (legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2 * deriv g θ) from fun θ ↦ by
        dsimp only [h]; ring]
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      exact hE'_zero
    have hF_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv h θ * g θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by rw [hh_deriv θ]; dsimp only [F, g]; ring
    linarith
  have hF_cont : Continuous F := by
    have h1 := hβ0_cd.continuous; have h2 := hβ0'_cd.continuous
    exact ((h1.mul (h2.pow 2)).div (continuous_const.add (h1.pow 2))
      fun θ ↦ (by positivity : 0 < 1 + legendreCurvatureBeta γ₀ unitOuterNormal θ ^ 2).ne').mul
      ((continuous_const.mul h1).sub continuous_const)
  have hF_nn : ∀ θ, 0 ≤ F θ := fun θ ↦ by
    obtain ⟨_, _, _, hβθ, _⟩ := counterexample_beta_deriv θ
    have hcos_le := Real.cos_le_one (2 * θ)
    have hβ_pos : 7 / 2 ≤ legendreCurvatureBeta γ₀ unitOuterNormal θ := by
      dsimp only [γ₀]; rw [hβθ]; linarith
    have hfac_pos : 0 < 4 * Real.pi * legendreCurvatureBeta γ₀ unitOuterNormal θ -
        algebraicLength γ₀ unitOuterNormal := by
      dsimp only [γ₀]; rw [hL0_eq]; nlinarith [Real.pi_pos]
    dsimp only [F]
    exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity))
      hfac_pos.le
  have hF_pos : 0 < F (Real.pi / 4) := by
    obtain ⟨_, _, _, hβθ, hβ'θ⟩ := counterexample_beta_deriv (Real.pi / 4)
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2, Real.cos_pi_div_two] at hβθ; rw [h2, Real.sin_pi_div_two] at hβ'θ
    dsimp only [F, γ₀]; rw [hβθ, hβ'θ, hL0_eq]
    exact mul_pos (div_pos (by norm_num) (by norm_num)) (by linarith [Real.pi_pos])
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ :=
    intervalIntegral.integral_pos Real.two_pi_pos hF_cont.continuousOn (fun θ _ ↦ hF_nn θ)
      ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hF_pos⟩
  exact hint_pos.ne' hF_int_zero

end Papers.arxiv_2404_11872
