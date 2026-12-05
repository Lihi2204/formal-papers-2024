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

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2404_11872.Defs
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Tangential Reparametrization and Unit-`ℓ` Gauge Lifting (`arXiv:2404.11872`)

General-gauge evolution equations (`\eqref{yl}`), unit-`ℓ` reparametrization of `2π`-periodic
`ℓ`-convex Legendre curves, and global tangential ODE reparametrization from unit-`ℓ` gauge
`\eqref{jh}` to `\eqref{yl}` via `TauCeti.flowOfLipschitz`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsGeneralLegendreFlow.hasDerivWithinAt_ell`, `IsGeneralLegendreFlow.hasDerivWithinAt_beta`,
  `IsGeneralLegendreFlow.hasDerivWithinAt_algebraicLength`,
  `IsGeneralLegendreFlow.hasDerivWithinAt_algebraicArea`,
  `IsGeneralLegendreFlow.integral_legendreCurvatureL_eq_two_pi`,
  `IsLengthPreservingModelFlow.length_const_and_area_monotone`,
  `IsAreaPreservingModelFlow.area_const_and_length_antitone_of_length_pos`,
  `IsAreaPreservingModelFlow.area_const_and_length_antitone`.
* `exists_reparam_unitEll_of_period_two_pi`, `exists_reparam_unitOuterNormal_of_period_two_pi`,
  `four_pi_mul_algebraicArea_le_sq_algebraicLength_of_unit`,
  `four_pi_mul_algebraicArea_le_sq_algebraicLength`.
* `invFun_smooth_of_deriv_pos_equivariant`, `contDiff_uncurry_deriv`,
  `hasDerivAt_iteratedDeriv_of_contDiff`, `norm_iteratedDeriv_comp_le`,
  `lipschitzWith_one_prod_of_fderiv_le`, `lipschitzWith_one_prod_of_partials_le`,
  `tangentialReparam`, `contDiff_tangentialReparam`, `tangentialReparam_zero`,
  `hasDerivAt_tangentialReparam`, `tangentialReparam_add_two_pi`,
  `deriv_tangentialReparam_eq_exp`, `deriv_tangentialReparam_pos`, `tangentialReparam_surjective`,
  `tangentialVectorField`, `isGeneralLegendreFlow_of_isGaugeFixedLegendreFlow`,
  `isAreaPreservingModelFlow_of_isAreaPreservingUnitFlow`,
  `isLengthPreservingModelFlow_of_isLengthPreservingUnitFlow`,
  `tendstoInCInfty_of_uniform_exp_deriv`.
-/

public section

namespace Papers.arxiv_2404_11872

open Geometry MeasureTheory Set Filter intervalIntegral
open scoped ContDiff InnerProductSpace NNReal Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Periodic integrals, 1D global diffeomorphisms, and Cauchy–Schwarz helpers -/

private lemma integral_two_pi_deriv_eq_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g θ = 0 := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ (hd θ).hasDerivAt)
    (hc.intervalIntegrable _ _), show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper 0,
    sub_self]

private lemma contDiff_infty_of_hasDerivAt {g g' : ℝ → ℝ}
    (hd : ∀ θ, HasDerivAt g (g' θ) θ) (hg' : ContDiff ℝ ∞ g') : ContDiff ℝ ∞ g := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun θ ↦ (hd θ).differentiableAt, ?_⟩
  rwa [show deriv g = g' from funext fun θ ↦ (hd θ).deriv]

private lemma strictMono_and_surjective_of_deriv_pos_equivariant {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ θ, 0 < deriv f θ)
    (heq : ∀ θ, f (θ + 2 * Real.pi) = f θ + 2 * Real.pi) :
    StrictMono f ∧ Function.Surjective f := by
  have hmono : StrictMono f := strictMono_of_deriv_pos (fun θ ↦ hf' θ)
  have hstep : ∀ n : ℕ, f (n * (2 * Real.pi)) = f 0 + n * (2 * Real.pi) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, heq, ih]; ring
  have hstep_neg : ∀ n : ℕ, f (-((n : ℝ) * (2 * Real.pi))) =
      f 0 - (n : ℝ) * (2 * Real.pi) := fun n ↦ by
    have h0 : f (-((n : ℝ) * (2 * Real.pi)) + (n : ℝ) * (2 * Real.pi)) =
        f (-((n : ℝ) * (2 * Real.pi))) + (n : ℝ) * (2 * Real.pi) := by
      clear hmono
      induction n with
      | zero => simp
      | succ n ih =>
        have hprev := heq (-(((n + 1 : ℕ) : ℝ) * (2 * Real.pi)))
        rw [show -(((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
          -((n : ℝ) * (2 * Real.pi)) by push_cast; ring] at hprev
        have h0' : f 0 = f (-((n : ℝ) * (2 * Real.pi))) + (n : ℝ) * (2 * Real.pi) := by
          simpa using ih
        rw [show -(((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = 0 by
          ring, h0', hprev]
        push_cast; ring
    simpa using eq_sub_of_add_eq h0.symm
  have htop : Tendsto f atTop atTop := by
    rw [tendsto_atTop_atTop]; intro C
    obtain ⟨n, hn⟩ := exists_nat_gt ((C - f 0) / (2 * Real.pi))
    refine ⟨n * (2 * Real.pi), fun x hx ↦ ?_⟩
    have h1 : C < f (n * (2 * Real.pi)) := by
      rw [hstep]; linarith [(div_lt_iff₀ Real.two_pi_pos).mp hn]
    exact h1.le.trans (hmono.monotone hx)
  have hbot : Tendsto f atBot atBot := by
    rw [tendsto_atBot_atBot]; intro C
    obtain ⟨n, hn⟩ := exists_nat_gt ((f 0 - C) / (2 * Real.pi))
    refine ⟨-((n : ℝ) * (2 * Real.pi)), fun x hx ↦ ?_⟩
    have h1 : f (-((n : ℝ) * (2 * Real.pi))) < C := by
      rw [hstep_neg, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', ← div_lt_iff₀ Real.two_pi_pos]
      exact hn
    exact (hmono.monotone hx).trans h1.le
  exact ⟨hmono, hf.continuous.surjective htop hbot⟩

/-- Smooth global inverse of an equivariant `C^∞` map `f : ℝ → ℝ` with strictly positive
derivative. -/
theorem invFun_smooth_of_deriv_pos_equivariant {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ θ, 0 < deriv f θ)
    (heq : ∀ θ, f (θ + 2 * Real.pi) = f θ + 2 * Real.pi) :
    let g := Function.invFun f
    ContDiff ℝ ∞ g ∧ (∀ u, f (g u) = u) ∧ (∀ θ, g (f θ) = θ) ∧
      (∀ u, g (u + 2 * Real.pi) = g u + 2 * Real.pi) ∧
      (∀ u, deriv g u = (deriv f (g u))⁻¹ ∧ 0 < deriv g u) := by
  obtain ⟨hmono, hsurj⟩ := strictMono_and_surjective_of_deriv_pos_equivariant hf hf' heq
  let g := Function.invFun f
  have hfg : ∀ u, f (g u) = u := Function.rightInverse_invFun hsurj
  have hgf : ∀ θ, g (f θ) = θ := Function.leftInverse_invFun hmono.injective
  have hg_per : ∀ u, g (u + 2 * Real.pi) = g u + 2 * Real.pi := fun u ↦
    hmono.injective (by rw [hfg, heq, hfg])
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro u₀
    let θ₀ := g u₀; have hθ₀ : f θ₀ = u₀ := hfg u₀; have hd₀ : deriv f θ₀ ≠ 0 := (hf' θ₀).ne'
    let L : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun x ↦ deriv f θ₀ * x, invFun := fun y ↦ y / deriv f θ₀
        left_inv := fun x ↦ by field_simp [hd₀]
        right_inv := fun y ↦ by field_simp [hd₀]
        map_add' := fun x y ↦ mul_add _ _ _
        map_smul' := fun c x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
    have hf_at : ContDiffAt ℝ ∞ f θ₀ := hf.contDiffAt
    have hfd : HasFDerivAt f (L : ℝ →L[ℝ] ℝ) θ₀ :=
      (((contDiff_infty_iff_deriv.mp hf).1 θ₀).hasDerivAt).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun x ↦ by simp [L, smul_eq_mul, mul_comm])
    have hinv_at : ContDiffAt ℝ ∞ (hf_at.localInverse hfd (by simp)) u₀ := by
      simpa only [hθ₀] using hf_at.to_localInverse hfd (by simp)
    refine hinv_at.congr_of_eventuallyEq ?_
    have hev := (hf_at.hasStrictFDerivAt hfd (by simp)).eventually_right_inverse
    rw [hθ₀] at hev
    filter_upwards [hev] with y hy
    exact hmono.injective (by rw [hfg]; exact hy.symm)
  have hg_deriv : ∀ u, deriv g u = (deriv f (g u))⁻¹ ∧ 0 < deriv g u := fun u ↦ by
    have hcomp := ((((contDiff_infty_iff_deriv.mp hf).1 (g u)).hasDerivAt).comp u
      (((contDiff_infty_iff_deriv.mp hg_smooth).1 u).hasDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (hfg y).symm)
    have hval : deriv g u = (deriv f (g u))⁻¹ :=
      eq_inv_of_mul_eq_one_right (hcomp.unique (hasDerivAt_id u))
    exact ⟨hval, by rw [hval]; exact inv_pos.mpr (hf' (g u))⟩
  exact ⟨hg_smooth, hfg, hgf, hg_per, hg_deriv⟩

private lemma integral_two_pi_ell_mul_sq_nonneg_expand {ℓ β : ℝ → ℝ}
    (hℓ_cont : Continuous ℓ) (hβ_cont : Continuous β) (hℓ_pos : ∀ θ, 0 < ℓ θ)
    (hℓ_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), ℓ θ = 2 * Real.pi) :
    let L := ∫ θ in (0 : ℝ)..(2 * Real.pi), β θ
    0 ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ ^ 2 / ℓ θ) - L ^ 2 / (2 * Real.pi) := by
  intro L
  let f₁ : ℝ → ℝ := fun θ ↦ β θ ^ 2 / ℓ θ
  let f₂ : ℝ → ℝ := fun θ ↦ (2 * (L / (2 * Real.pi))) * β θ
  let f₃ : ℝ → ℝ := fun θ ↦ (L / (2 * Real.pi)) ^ 2 * ℓ θ
  have h1 : Continuous f₁ := (hβ_cont.pow 2).div hℓ_cont (fun θ ↦ (hℓ_pos θ).ne')
  have h2 : Continuous f₂ := continuous_const.mul hβ_cont
  have h3 : Continuous f₃ := continuous_const.mul hℓ_cont
  have hid : (∫ θ in (0 : ℝ)..(2 * Real.pi), ℓ θ * (β θ / ℓ θ - L / (2 * Real.pi)) ^ 2) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ ^ 2 / ℓ θ) - L ^ 2 / (2 * Real.pi) := by
    have hpw : ∀ θ, ℓ θ * (β θ / ℓ θ - L / (2 * Real.pi)) ^ 2 = (f₁ θ - f₂ θ) + f₃ θ := fun θ ↦ by
      have hne := (hℓ_pos θ).ne'; dsimp only [f₁, f₂, f₃]; field_simp [hne]; ring
    simp_rw [hpw]
    rw [intervalIntegral.integral_add (f := fun θ ↦ f₁ θ - f₂ θ) (g := f₃)
        ((by fun_prop : Continuous fun θ ↦ f₁ θ - f₂ θ).intervalIntegrable _ _)
        (h3.intervalIntegrable _ _),
      intervalIntegral.integral_sub (f := f₁) (g := f₂)
        (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
    simp only [f₁, f₂, f₃, intervalIntegral.integral_const_mul, hℓ_int]
    change (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ ^ 2 / ℓ θ) -
        2 * (L / (2 * Real.pi)) * L + (L / (2 * Real.pi)) ^ 2 * (2 * Real.pi) = _
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [hpi]; ring
  rw [← hid]
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
    mul_nonneg (hℓ_pos θ).le (sq_nonneg _)

/-- Isoperimetric inequality for closed unit-`ℓ` Legendre curves (`4π A ≤ L²`). -/
theorem four_pi_mul_algebraicArea_le_sq_algebraicLength_of_unit {γ : ℝ → ℝ²}
    (hγ : IsClosedUnitLegendreCurve γ) :
    4 * Real.pi * algebraicArea γ ≤ algebraicLength γ unitOuterNormal ^ 2 := by
  have hle : algebraicArea γ - Real.pi * supportMean (legendreSupportFun γ) ^ 2 ≤ 0 :=
    (hasSum_algebraicArea hγ).nonpos fun k ↦ by
      have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)) (by positivity)
  rw [algebraicLength_eq_two_pi_mul_supportMean hγ]
  nlinarith [Real.pi_pos]

/-! ### 2. Direct evolution equations for `IsGeneralLegendreFlow` (`\eqref{yl}`) -/

private lemma isGeneralLegendreFlow_periodic_coeffs {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsGeneralLegendreFlow γ₀ ν₀ f γ ν)
    (hℓ : ∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) {t : ℝ} (ht : 0 ≤ t) :
    let a : ℝ → ℝ := fun u ↦ (legendreCurvatureL (ν t) u * deriv (f t) u) /
      (legendreCurvatureL (ν t) u ^ 2 + legendreCurvatureBeta (γ t) (ν t) u ^ 2)
    let b : ℝ → ℝ := fun u ↦ -(legendreCurvatureBeta (γ t) (ν t) u * deriv (f t) u) /
      (legendreCurvatureL (ν t) u ^ 2 + legendreCurvatureBeta (γ t) (ν t) u ^ 2)
    ContDiff ℝ ∞ a ∧ Function.Periodic a (2 * Real.pi) ∧
      ContDiff ℝ ∞ b ∧ Function.Periodic b (2 * Real.pi) := by
  obtain ⟨_, _, hf, _, _, hper, _⟩ := isGeneralLegendreFlow_iff.mp hflow
  have hFt := hflow.isLegendreCurveOn_univ ht
  have hft_cd : ContDiff ℝ ∞ (f t) := contDiff_slice_of_contDiffOn_Ici hf ht
  have hpert := hper t ht
  let ℓ := legendreCurvatureL (ν t); let β := legendreCurvatureBeta (γ t) (ν t)
  have hden : ∀ u, ℓ u ^ 2 + β u ^ 2 ≠ 0 := fun u ↦ by
    nlinarith [hℓ t ht u, sq_nonneg (β u)]
  have hβ_per : Function.Periodic (legendreCurvatureBeta (γ t) (ν t)) (2 * Real.pi) :=
    fun u ↦ by
      simp only [legendreCurvatureBeta_def, legendreMovingNormal_def, hpert.1.deriv u, hpert.2.1 u]
  have hℓ_per : Function.Periodic (legendreCurvatureL (ν t)) (2 * Real.pi) := fun u ↦ by
    simp only [legendreCurvatureL_def, legendreMovingNormal_def, hpert.2.1.deriv u, hpert.2.1 u]
  have hden_cd : ContDiff ℝ ∞ (fun u ↦ ℓ u ^ 2 + β u ^ 2) :=
    (hFt.contDiff_legendreCurvatureL_univ.pow 2).add
      (hFt.contDiff_legendreCurvatureBeta_univ.pow 2)
  have hf'_cd := (contDiff_infty_iff_deriv.mp hft_cd).2
  refine ⟨(hFt.contDiff_legendreCurvatureL_univ.mul hf'_cd).div hden_cd hden,
    fun u ↦ by simp only [hℓ_per u, hβ_per u, hpert.2.2.1.deriv u],
    ((hFt.contDiff_legendreCurvatureBeta_univ.mul hf'_cd).neg).div hden_cd hden,
    fun u ↦ by simp only [hℓ_per u, hβ_per u, hpert.2.2.1.deriv u]⟩

private lemma hasDerivWithinAt_ell_beta_aux {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsGeneralLegendreFlow γ₀ ν₀ f γ ν)
    (hℓ : ∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ legendreCurvatureL (ν s) θ)
      (deriv (fun u ↦ -(legendreCurvatureBeta (γ t) (ν t) u * deriv (f t) u) /
        (legendreCurvatureL (ν t) u ^ 2 +
          legendreCurvatureBeta (γ t) (ν t) u ^ 2)) θ) (Set.Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ legendreCurvatureBeta (γ s) (ν s) θ)
      (deriv (fun u ↦ (legendreCurvatureL (ν t) u * deriv (f t) u) /
        (legendreCurvatureL (ν t) u ^ 2 + legendreCurvatureBeta (γ t) (ν t) u ^ 2)) θ +
        legendreCurvatureL (ν t) θ * f t θ) (Set.Ici 0) t := by
  obtain ⟨hγ, hν, hf, _, _, _, hev⟩ := isGeneralLegendreFlow_iff.mp hflow
  have hF : IsLegendreCurveOn (γ t) (ν t) Set.univ := hflow.isLegendreCurveOn_univ ht
  have hνt_cd : ContDiff ℝ ∞ (ν t) := hF.contDiff_normal_univ
  have hft_cd : ContDiff ℝ ∞ (f t) := contDiff_slice_of_contDiffOn_Ici hf ht
  obtain ⟨hdνt, _⟩ := contDiff_infty_iff_deriv.mp hνt_cd
  obtain ⟨hdft, _⟩ := contDiff_infty_iff_deriv.mp hft_cd
  obtain ⟨ha_cd, _, hb_cd, _⟩ := isGeneralLegendreFlow_periodic_coeffs hflow hℓ ht
  let ℓ := legendreCurvatureL (ν t); let μ := legendreMovingNormal (ν t)
  let a : ℝ → ℝ → ℝ := fun s u ↦ (legendreCurvatureL (ν s) u * deriv (f s) u) /
    (legendreCurvatureL (ν s) u ^ 2 + legendreCurvatureBeta (γ s) (ν s) u ^ 2)
  let b : ℝ → ℝ → ℝ := fun s u ↦ -(legendreCurvatureBeta (γ s) (ν s) u * deriv (f s) u) /
    (legendreCurvatureL (ν s) u ^ 2 + legendreCurvatureBeta (γ s) (ν s) u ^ 2)
  let γ_t : ℝ → ℝ → ℝ² := fun s u ↦ a s u • legendreMovingNormal (ν s) u + f s u • ν s u
  let ν_t : ℝ → ℝ → ℝ² := fun s u ↦ b s u • legendreMovingNormal (ν s) u
  have hdμt : HasDerivAt μ (-ℓ θ • ν t θ) θ := by
    rw [← hF.deriv_movingNormal_univ θ]
    exact ((contDiff_infty_iff_deriv.mp hF.contDiff_legendreMovingNormal_univ).1 θ).hasDerivAt
  have hdνt_at : HasDerivAt (ν t) (ℓ θ • μ θ) θ := by
    rw [← hF.deriv_normal_univ θ]; exact (hdνt θ).hasDerivAt
  have hμ_self : ⟪μ θ, μ θ⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_legendreMovingNormal, hF.norm_normal (Set.mem_univ θ),
      one_pow]
  have hd_sμ : HasDerivWithinAt (fun s ↦ legendreMovingNormal (ν s) θ) (rot90 (ν_t t θ))
      (Set.Ici 0) t := by
    simp_rw [legendreMovingNormal_def]
    let hrot := rot90.toContinuousLinearEquiv.toContinuousLinearMap
    convert hrot.hasFDerivAt.comp_hasDerivWithinAt t (hev t ht θ).2 using 1
    · rfl
    · dsimp only [ν_t, b]; rw [neg_div]; rfl
  have hμ_orth : rot90 (ν_t t θ) = -b t θ • ν t θ := by
    simp [ν_t, map_smul, rot90_rot90, smul_neg, neg_smul]
  refine ⟨?_, ?_⟩
  · have hd_dν : HasDerivWithinAt (fun s ↦ deriv (ν s) θ) (deriv (ν_t t) θ) (Set.Ici 0) t :=
      hasDerivWithinAt_deriv_of_contDiffOn_Ici hν (fun s hs u ↦ by
        simpa only [ν_t, b, neg_div] using (hev s hs u).2) ht θ
    have hd_ell : HasDerivWithinAt (fun s ↦ legendreCurvatureL (ν s) θ)
        (⟪deriv (ν t) θ, rot90 (ν_t t θ)⟫_ℝ + ⟪deriv (ν_t t) θ, μ θ⟫_ℝ) (Set.Ici 0) t := by
      simp_rw [legendreCurvatureL_def]; exact hd_dν.inner ℝ hd_sμ
    have hd_νt : HasDerivAt (ν_t t) (b t θ • (-ℓ θ • ν t θ) + deriv (b t) θ • μ θ) θ :=
      ((contDiff_infty_iff_deriv.mp hb_cd).1 θ).hasDerivAt.smul hdμt
    have hval1 : ⟪deriv (ν_t t) θ, μ θ⟫_ℝ = deriv (b t) θ := by
      rw [hd_νt.deriv, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hμ_self, inner_self_legendreMovingNormal]; ring
    have hval2 : ⟪deriv (ν t) θ, rot90 (ν_t t θ)⟫_ℝ = 0 := by
      rw [hF.deriv_normal_univ θ, hμ_orth, real_inner_smul_left, real_inner_smul_right,
        inner_legendreMovingNormal_self, mul_zero, mul_zero]
    rwa [hval1, hval2, zero_add] at hd_ell
  · have hd_dγ : HasDerivWithinAt (fun s ↦ deriv (γ s) θ) (deriv (γ_t t) θ) (Set.Ici 0) t :=
      hasDerivWithinAt_deriv_of_contDiffOn_Ici hγ (fun s hs u ↦ (hev s hs u).1) ht θ
    have hd_beta : HasDerivWithinAt (fun s ↦ legendreCurvatureBeta (γ s) (ν s) θ)
        (⟪deriv (γ t) θ, rot90 (ν_t t θ)⟫_ℝ + ⟪deriv (γ_t t) θ, μ θ⟫_ℝ) (Set.Ici 0) t := by
      simp_rw [legendreCurvatureBeta_def]; exact hd_dγ.inner ℝ hd_sμ
    have hd_γt : HasDerivAt (γ_t t) ((a t θ • (-ℓ θ • ν t θ) + deriv (a t) θ • μ θ) +
        (f t θ • (ℓ θ • μ θ) + deriv (f t) θ • ν t θ)) θ :=
      (((contDiff_infty_iff_deriv.mp ha_cd).1 θ).hasDerivAt.smul hdμt).add
        ((hdft θ).hasDerivAt.smul hdνt_at)
    have hval1 : ⟪deriv (γ_t t) θ, μ θ⟫_ℝ = deriv (a t) θ + ℓ θ * f t θ := by
      rw [hd_γt.deriv, inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hμ_self, inner_self_legendreMovingNormal]; ring
    have hval2 : ⟪deriv (γ t) θ, rot90 (ν_t t θ)⟫_ℝ = 0 := by
      rw [hF.deriv_curve_univ θ, hμ_orth, real_inner_smul_left, real_inner_smul_right,
        inner_legendreMovingNormal_self, mul_zero, mul_zero]
    rwa [hval1, hval2, zero_add] at hd_beta

/-- Evolution of `ℓ` along a general Legendre flow `\eqref{yl}` when `ℓ > 0`. -/
theorem IsGeneralLegendreFlow.hasDerivWithinAt_ell {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsGeneralLegendreFlow γ₀ ν₀ f γ ν)
    (hℓ : ∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ legendreCurvatureL (ν s) θ)
      (deriv (fun u ↦ -(legendreCurvatureBeta (γ t) (ν t) u * deriv (f t) u) /
        (legendreCurvatureL (ν t) u ^ 2 +
          legendreCurvatureBeta (γ t) (ν t) u ^ 2)) θ) (Set.Ici 0) t :=
  (hasDerivWithinAt_ell_beta_aux hflow hℓ ht θ).1

/-- Evolution of `β` along a general Legendre flow `\eqref{yl}` when `ℓ > 0`. -/
theorem IsGeneralLegendreFlow.hasDerivWithinAt_beta {γ₀ ν₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsGeneralLegendreFlow γ₀ ν₀ f γ ν)
    (hℓ : ∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivWithinAt (fun s ↦ legendreCurvatureBeta (γ s) (ν s) θ)
      (deriv (fun u ↦ (legendreCurvatureL (ν t) u * deriv (f t) u) /
        (legendreCurvatureL (ν t) u ^ 2 + legendreCurvatureBeta (γ t) (ν t) u ^ 2)) θ +
        legendreCurvatureL (ν t) θ * f t θ) (Set.Ici 0) t :=
  (hasDerivWithinAt_ell_beta_aux hflow hℓ ht θ).2

/-- Along any general Legendre flow with `ν 0 = unitOuterNormal` and `ℓ > 0`, the total integral
`∫_0^{2π} ℓ(ν t, θ) dθ` remains equal to `2π` for all `t ≥ 0`. -/
theorem IsGeneralLegendreFlow.integral_legendreCurvatureL_eq_two_pi {γ₀ : ℝ → ℝ²} {f : ℝ → ℝ → ℝ}
    {γ ν : ℝ → ℝ → ℝ²} (hflow : IsGeneralLegendreFlow γ₀ unitOuterNormal f γ ν)
    (hℓ : ∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureL (ν t) θ = 2 * Real.pi := by
  obtain ⟨_, hν, _, _, hν0, _, _⟩ := isGeneralLegendreFlow_iff.mp hflow
  have hderiv : ∀ s ≥ 0, HasDerivWithinAt (fun τ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      legendreCurvatureL (ν τ) θ) 0 (Set.Ici 0) s := fun s hs ↦ by
    have hd := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici
      (contDiffOn_legendreCurvatureL_of_contDiffOn_Ici hν)
      (fun τ hτ θ ↦ hflow.hasDerivWithinAt_ell hℓ hτ θ) hs
    obtain ⟨_, _, hb_cd, hb_per⟩ := isGeneralLegendreFlow_periodic_coeffs hflow hℓ hs
    rwa [integral_two_pi_deriv_eq_zero (hb_cd.of_le (by decide)) hb_per] at hd
  rw [eq_on_Ici_of_hasDerivWithinAt_zero hderiv ht, hν0]
  simp [legendreCurvatureL_unitOuterNormal]

/-- Evolution of algebraic length along a general Legendre flow `\eqref{yl}` when `ℓ > 0`. -/
theorem IsGeneralLegendreFlow.hasDerivWithinAt_algebraicLength {γ₀ ν₀ : ℝ → ℝ²}
    {f : ℝ → ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²} (hflow : IsGeneralLegendreFlow γ₀ ν₀ f γ ν)
    (hℓ : ∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ algebraicLength (γ s) (ν s))
      (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureL (ν t) θ * f t θ) (Set.Ici 0) t := by
  obtain ⟨hγ, hν, hf, _, _, _, _⟩ := isGeneralLegendreFlow_iff.mp hflow
  have hd := hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici
    (contDiffOn_legendreCurvatureBeta_of_contDiffOn_Ici hγ hν)
    (fun s hs θ ↦ hflow.hasDerivWithinAt_beta hℓ hs θ) ht
  obtain ⟨ha_cd, ha_per, _, _⟩ := isGeneralLegendreFlow_periodic_coeffs hflow hℓ ht
  have hint0 := integral_two_pi_deriv_eq_zero (ha_cd.of_le (by decide)) ha_per
  have ha'_cont : Continuous (deriv _) := (contDiff_infty_iff_deriv.mp ha_cd).2.continuous
  have hℓf_cont : Continuous (fun θ ↦ legendreCurvatureL (ν t) θ * f t θ) :=
    (hflow.isLegendreCurveOn_univ ht).contDiff_legendreCurvatureL_univ.continuous.mul
      (contDiff_slice_of_contDiffOn_Ici hf ht).continuous
  rw [intervalIntegral.integral_add
    (f := deriv (fun u ↦ (legendreCurvatureL (ν t) u * deriv (f t) u) /
      (legendreCurvatureL (ν t) u ^ 2 + legendreCurvatureBeta (γ t) (ν t) u ^ 2)))
    (g := fun θ ↦ legendreCurvatureL (ν t) θ * f t θ)
    (ha'_cont.intervalIntegrable _ _) (hℓf_cont.intervalIntegrable _ _),
    hint0, zero_add] at hd
  simpa only [algebraicLength_def] using hd

/-- Evolution of algebraic area along a general Legendre flow `\eqref{yl}` when `ℓ > 0`. -/
theorem IsGeneralLegendreFlow.hasDerivWithinAt_algebraicArea {γ₀ ν₀ : ℝ → ℝ²}
    {f : ℝ → ℝ → ℝ} {γ ν : ℝ → ℝ → ℝ²} (hflow : IsGeneralLegendreFlow γ₀ ν₀ f γ ν)
    (hℓ : ∀ t ≥ 0, ∀ θ, 0 < legendreCurvatureL (ν t) θ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ algebraicArea (γ s))
      (∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ * f t θ)
      (Set.Ici 0) t := by
  obtain ⟨hγ, _, hf, _, _, hper, hev⟩ := isGeneralLegendreFlow_iff.mp hflow
  let H : ℝ → ℝ → ℝ := fun s θ ↦ ⟪rot90 (γ s θ), deriv (γ s) θ⟫_ℝ
  let γ_t : ℝ → ℝ → ℝ² := fun s u ↦
    ((legendreCurvatureL (ν s) u * deriv (f s) u) /
        (legendreCurvatureL (ν s) u ^ 2 + legendreCurvatureBeta (γ s) (ν s) u ^ 2)) •
      legendreMovingNormal (ν s) u + f s u • ν s u
  have hd_H : ∀ s ≥ 0, ∀ θ : ℝ, HasDerivWithinAt (fun τ ↦ H τ θ)
      (⟪rot90 (γ_t s θ), deriv (γ s) θ⟫_ℝ +
        ⟪rot90 (γ s θ), deriv (γ_t s) θ⟫_ℝ) (Set.Ici 0) s := fun s hs θ ↦
    (((rot90.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
      s (hev s hs θ).1).inner ℝ (hasDerivWithinAt_deriv_of_contDiffOn_Ici hγ
        (fun τ hτ u ↦ (hev τ hτ u).1) hs θ)).congr_deriv
      (by dsimp only [γ_t, Function.comp_apply]; rw [add_comm]; rfl))
  have hH_cd : ContDiffOn ℝ ∞ (Function.uncurry H) (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    (rot90.contDiff.comp_contDiffOn hγ).inner ℝ (contDiffOn_deriv_of_contDiffOn_Ici hγ)
  have hd_int := (hasDerivWithinAt_integral_two_pi_of_contDiffOn_Ici hH_cd hd_H ht).const_mul
    (1 / 2 : ℝ)
  have hFt := hflow.isLegendreCurveOn_univ ht
  have hγt_cd : ContDiff ℝ ∞ (γ t) := hFt.contDiff_curve_univ
  have hνt_cd : ContDiff ℝ ∞ (ν t) := hFt.contDiff_normal_univ
  have hft_cd : ContDiff ℝ ∞ (f t) := contDiff_slice_of_contDiffOn_Ici hf ht
  obtain ⟨ha_cd, ha_per, _, _⟩ := isGeneralLegendreFlow_periodic_coeffs hflow hℓ ht
  have hγ_t_cd : ContDiff ℝ ∞ (γ_t t) :=
    (ha_cd.smul hFt.contDiff_legendreMovingNormal_univ).add (hft_cd.smul hνt_cd)
  have hpert := hper t ht
  have hγ_t_per : Function.Periodic (γ_t t) (2 * Real.pi) := fun u ↦ by
    have hμ_per : legendreMovingNormal (ν t) (u + 2 * Real.pi) = legendreMovingNormal (ν t) u := by
      simp only [legendreMovingNormal_def, hpert.2.1 u]
    simpa only [γ_t] using congrArg₂ (· + ·)
      (congrArg₂ (· • ·) (ha_per u) hμ_per) (congrArg₂ (· • ·) (hpert.2.2.1 u) (hpert.2.1 u))
  let K : ℝ → ℝ := fun θ ↦ ⟪rot90 (γ t θ), γ_t t θ⟫_ℝ
  let g₁ : ℝ → ℝ := fun θ ↦ ⟪rot90 (γ_t t θ), deriv (γ t) θ⟫_ℝ
  let g₂ : ℝ → ℝ := fun θ ↦ ⟪rot90 (γ t θ), deriv (γ_t t) θ⟫_ℝ
  have hK_deriv : ∀ θ, deriv K θ = -g₁ θ + g₂ θ := fun θ ↦ by
    have hd1 := hasDerivAt_rot90 ((contDiff_infty_iff_deriv.mp hγt_cd).1 θ).hasDerivAt
    have hd2 := ((contDiff_infty_iff_deriv.mp hγ_t_cd).1 θ).hasDerivAt
    rw [(hd1.inner ℝ hd2).deriv, inner_rot90_left (deriv (γ t) θ) (γ_t t θ)]
    dsimp only [g₁, g₂]
    rw [real_inner_comm (deriv (γ t) θ) (rot90 (γ_t t θ))]; ring
  have hterm : ∀ θ, g₁ θ = legendreCurvatureBeta (γ t) (ν t) θ * f t θ := fun θ ↦ by
    have hμ : rot90 (legendreMovingNormal (ν t) θ) = -ν t θ := by
      rw [legendreMovingNormal_def, rot90_rot90]
    have hμ_self : ⟪legendreMovingNormal (ν t) θ, legendreMovingNormal (ν t) θ⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_legendreMovingNormal,
        hFt.norm_normal (Set.mem_univ θ), one_pow]
    rw [show g₁ θ = ⟪rot90 (γ_t t θ), deriv (γ t) θ⟫_ℝ from rfl, hFt.deriv_curve_univ θ]
    simp only [γ_t, map_add, map_smul, hμ, ← legendreMovingNormal_def, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, inner_neg_left,
      inner_self_legendreMovingNormal, hμ_self]
    ring
  have h_ibp : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv K θ = 0 :=
    integral_two_pi_deriv_eq_zero (((rot90.contDiff.comp hγt_cd).inner ℝ hγ_t_cd).of_le (by decide))
      (fun θ ↦ by simp only [K, hpert.1 θ, hγ_t_per θ])
  have hc1 : Continuous g₁ := (rot90.continuous.comp hγ_t_cd.continuous).inner
    (contDiff_infty_iff_deriv.mp hγt_cd).2.continuous
  have hc2 : Continuous g₂ := (rot90.continuous.comp hγt_cd.continuous).inner
    (contDiff_infty_iff_deriv.mp hγ_t_cd).2.continuous
  have heq2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ θ := by
    have h0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv K θ =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), g₂ θ) - ∫ θ in (0 : ℝ)..(2 * Real.pi), g₁ θ := by
      simp_rw [hK_deriv, sub_eq_neg_add]
      rw [intervalIntegral.integral_add (f := fun θ ↦ -g₁ θ) (g := g₂)
        (hc1.neg.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_neg (f := g₁)]
    linarith [h_ibp, h0]
  have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), (g₁ θ + g₂ θ) =
      2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (γ t) (ν t) θ * f t θ := by
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      heq2]
    simp_rw [hterm]; ring
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ⟪rot90 (γ_t t θ), deriv (γ t) θ⟫_ℝ + ⟪rot90 (γ t θ), deriv (γ_t t) θ⟫_ℝ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (g₁ θ + g₂ θ) from rfl, hint_eq] at hd_int
  simpa only [algebraicArea_def, H, one_div, inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)] using
    hd_int

/-- Along `IsLengthPreservingModelFlow`, algebraic length is constant and algebraic area is
monotone nondecreasing on `[0, +∞)`. -/
theorem IsLengthPreservingModelFlow.length_const_and_area_monotone {γ₀ : ℝ → ℝ²}
    {γ ν : ℝ → ℝ → ℝ²} (h : IsLengthPreservingModelFlow γ₀ γ ν) :
    (∀ t ≥ 0, algebraicLength (γ t) (ν t) = algebraicLength γ₀ unitOuterNormal) ∧
      MonotoneOn (fun t ↦ algebraicArea (γ t)) (Set.Ici 0) := by
  obtain ⟨hℓ, hflow⟩ := isLengthPreservingModelFlow_iff.mp h
  obtain ⟨_, _, _, hγ0, hν0, _, _⟩ := isGeneralLegendreFlow_iff.mp hflow
  have hL_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ algebraicLength (γ s) (ν s)) 0
      (Set.Ici 0) t := fun t ht ↦ by
    have hd := hflow.hasDerivWithinAt_algebraicLength hℓ ht
    have hFt := hflow.isLegendreCurveOn_univ ht
    let ℓ := legendreCurvatureL (ν t); let β := legendreCurvatureBeta (γ t) (ν t)
    let lam := lengthNonlocalTerm (γ t) (ν t)
    have hpw : ∀ θ, ℓ θ * (β θ / ℓ θ - lam) = β θ - lam * ℓ θ := fun θ ↦ by
      dsimp only [ℓ]; field_simp [(hℓ t ht θ).ne']
    change HasDerivWithinAt _ (∫ θ in (0 : ℝ)..(2 * Real.pi), ℓ θ * (β θ / ℓ θ - lam)) _ _ at hd
    simp_rw [hpw] at hd
    rw [intervalIntegral.integral_sub (f := β) (g := fun θ ↦ lam * ℓ θ)
      (hFt.contDiff_legendreCurvatureBeta_univ.continuous.intervalIntegrable _ _)
      ((continuous_const.mul hFt.contDiff_legendreCurvatureL_univ.continuous).intervalIntegrable
        _ _),
      intervalIntegral.integral_const_mul, hflow.integral_legendreCurvatureL_eq_two_pi hℓ ht] at hd
    rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ) = algebraicLength (γ t) (ν t) from
        (algebraicLength_def _ _).symm,
      show lam = algebraicLength (γ t) (ν t) / (2 * Real.pi) from lengthNonlocalTerm_def _ _] at hd
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    simpa only [show algebraicLength (γ t) (ν t) -
      algebraicLength (γ t) (ν t) / (2 * Real.pi) * (2 * Real.pi) = 0 by
      field_simp [hpi]; ring] using hd
  have hA_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ algebraicArea (γ s))
      ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          legendreCurvatureBeta (γ t) (ν t) θ ^ 2 / legendreCurvatureL (ν t) θ) -
        algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi)) (Set.Ici 0) t := fun t ht ↦ by
    have hd := hflow.hasDerivWithinAt_algebraicArea hℓ ht
    have hFt := hflow.isLegendreCurveOn_univ ht
    let ℓ := legendreCurvatureL (ν t); let β := legendreCurvatureBeta (γ t) (ν t)
    let lam := lengthNonlocalTerm (γ t) (ν t)
    have hpw : ∀ θ, β θ * (β θ / ℓ θ - lam) = β θ ^ 2 / ℓ θ - lam * β θ := fun _ ↦ by ring
    change HasDerivWithinAt _ (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ * (β θ / ℓ θ - lam)) _ _ at hd
    simp_rw [hpw] at hd
    rw [intervalIntegral.integral_sub (f := fun θ ↦ β θ ^ 2 / ℓ θ) (g := fun θ ↦ lam * β θ)
      (((hFt.contDiff_legendreCurvatureBeta_univ.continuous.pow 2).div
        hFt.contDiff_legendreCurvatureL_univ.continuous
        fun θ ↦ (hℓ t ht θ).ne').intervalIntegrable _ _)
      ((continuous_const.mul hFt.contDiff_legendreCurvatureBeta_univ.continuous).intervalIntegrable
        _ _),
      intervalIntegral.integral_const_mul,
      show (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ) = algebraicLength (γ t) (ν t) from
        (algebraicLength_def _ _).symm,
      show lam = algebraicLength (γ t) (ν t) / (2 * Real.pi) from lengthNonlocalTerm_def _ _] at hd
    simpa only [show ∀ a b : ℝ, a - b / (2 * Real.pi) * b = a - b ^ 2 / (2 * Real.pi) by
      intro a b; ring] using hd
  refine ⟨fun t ht ↦ ?_, monotoneOn_Ici_of_hasDerivWithinAt_nonneg hA_deriv fun t ht ↦ ?_⟩
  · simpa only [hγ0, hν0] using eq_on_Ici_of_hasDerivWithinAt_zero hL_deriv ht
  · have hFt := hflow.isLegendreCurveOn_univ ht
    simpa only [← algebraicLength_def] using integral_two_pi_ell_mul_sq_nonneg_expand
      hFt.contDiff_legendreCurvatureL_univ.continuous
      hFt.contDiff_legendreCurvatureBeta_univ.continuous (hℓ t ht)
      (hflow.integral_legendreCurvatureL_eq_two_pi hℓ ht)

private lemma integral_beta_mul_area_speed_eq_zero {γ ν : ℝ → ℝ²}
    (hF : IsLegendreCurveOn γ ν Set.univ)
    (hℓ : ∀ θ, 0 < legendreCurvatureL ν θ) (hL : algebraicLength γ ν ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta γ ν θ *
      (legendreCurvatureBeta γ ν θ / legendreCurvatureL ν θ - invariantAreaNonlocalTerm γ ν) =
      0 := by
  let ℓ := legendreCurvatureL ν; let β := legendreCurvatureBeta γ ν
  let lam := invariantAreaNonlocalTerm γ ν
  have hpw : ∀ θ, β θ * (β θ / ℓ θ - lam) = β θ ^ 2 / ℓ θ - lam * β θ := fun _ ↦ by ring
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), β θ * (β θ / ℓ θ - lam) = 0
  simp_rw [hpw]
  rw [intervalIntegral.integral_sub (f := fun θ ↦ β θ ^ 2 / ℓ θ) (g := fun θ ↦ lam * β θ)
    (((hF.contDiff_legendreCurvatureBeta_univ.continuous.pow 2).div
      hF.contDiff_legendreCurvatureL_univ.continuous
      fun θ ↦ (hℓ θ).ne').intervalIntegrable _ _)
    ((continuous_const.mul hF.contDiff_legendreCurvatureBeta_univ.continuous).intervalIntegrable
      _ _),
    intervalIntegral.integral_const_mul,
    show (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ) = algebraicLength γ ν from
      (algebraicLength_def _ _).symm,
    show lam = (algebraicLength γ ν)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), β θ ^ 2 / ℓ θ from
      invariantAreaNonlocalTerm_def _ _]
  field_simp [hL]; ring

/-- Along `IsAreaPreservingModelFlow`, when `algebraicLength (γ t) (ν t) > 0` for all `t ≥ 0`,
algebraic area is constant and algebraic length is antitone on `[0, +∞)`. -/
theorem IsAreaPreservingModelFlow.area_const_and_length_antitone_of_length_pos {γ₀ : ℝ → ℝ²}
    {γ ν : ℝ → ℝ → ℝ²} (h : IsAreaPreservingModelFlow γ₀ γ ν)
    (hLpos : ∀ t ≥ 0, 0 < algebraicLength (γ t) (ν t)) :
    (∀ t ≥ 0, algebraicArea (γ t) = algebraicArea γ₀) ∧
      AntitoneOn (fun t ↦ algebraicLength (γ t) (ν t)) (Set.Ici 0) := by
  obtain ⟨hℓ, hflow⟩ := isAreaPreservingModelFlow_iff.mp h
  obtain ⟨_, _, _, hγ0, _, _, _⟩ := isGeneralLegendreFlow_iff.mp hflow
  have hA_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ algebraicArea (γ s)) 0 (Set.Ici 0) t :=
    fun t ht ↦ by
      have hd := hflow.hasDerivWithinAt_algebraicArea hℓ ht
      rwa [integral_beta_mul_area_speed_eq_zero (hflow.isLegendreCurveOn_univ ht) (hℓ t ht)
        (hLpos t ht).ne'] at hd
  have hL_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ algebraicLength (γ s) (ν s))
      (-(2 * Real.pi / algebraicLength (γ t) (ν t)) *
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            legendreCurvatureBeta (γ t) (ν t) θ ^ 2 / legendreCurvatureL (ν t) θ) -
          algebraicLength (γ t) (ν t) ^ 2 / (2 * Real.pi))) (Set.Ici 0) t := fun t ht ↦ by
    have hd := hflow.hasDerivWithinAt_algebraicLength hℓ ht
    have hFt := hflow.isLegendreCurveOn_univ ht
    let ℓ := legendreCurvatureL (ν t); let β := legendreCurvatureBeta (γ t) (ν t)
    let lam := invariantAreaNonlocalTerm (γ t) (ν t)
    have hLne := (hLpos t ht).ne'; have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hpw : ∀ θ, ℓ θ * (β θ / ℓ θ - lam) = β θ - lam * ℓ θ := fun θ ↦ by
      dsimp only [ℓ]; field_simp [(hℓ t ht θ).ne']
    change HasDerivWithinAt _ (∫ θ in (0 : ℝ)..(2 * Real.pi), ℓ θ * (β θ / ℓ θ - lam)) _ _ at hd
    simp_rw [hpw] at hd
    rw [intervalIntegral.integral_sub (f := β) (g := fun θ ↦ lam * ℓ θ)
      (hFt.contDiff_legendreCurvatureBeta_univ.continuous.intervalIntegrable _ _)
      ((continuous_const.mul hFt.contDiff_legendreCurvatureL_univ.continuous).intervalIntegrable
        _ _),
      intervalIntegral.integral_const_mul, hflow.integral_legendreCurvatureL_eq_two_pi hℓ ht,
      show (∫ θ in (0 : ℝ)..(2 * Real.pi), β θ) = algebraicLength (γ t) (ν t) from
        (algebraicLength_def _ _).symm,
      show lam = (algebraicLength (γ t) (ν t))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), β θ ^ 2 / ℓ θ from invariantAreaNonlocalTerm_def _ _]
      at hd
    let I := ∫ θ in (0 : ℝ)..(2 * Real.pi), β θ ^ 2 / ℓ θ
    let L := algebraicLength (γ t) (ν t)
    exact hd.congr_deriv (show L - L⁻¹ * I * (2 * Real.pi) =
      -(2 * Real.pi / L) * (I - L ^ 2 / (2 * Real.pi)) by
        dsimp only [L]; field_simp [hLne, hpi]; ring)
  refine ⟨fun t ht ↦ ?_, antitoneOn_Ici_of_hasDerivWithinAt_nonpos hL_deriv fun t ht ↦ ?_⟩
  · simpa only [hγ0] using eq_on_Ici_of_hasDerivWithinAt_zero hA_deriv ht
  · have hFt := hflow.isLegendreCurveOn_univ ht
    have hcs := integral_two_pi_ell_mul_sq_nonneg_expand
      hFt.contDiff_legendreCurvatureL_univ.continuous
      hFt.contDiff_legendreCurvatureBeta_univ.continuous (hℓ t ht)
      (hflow.integral_legendreCurvatureL_eq_two_pi hℓ ht)
    rw [← algebraicLength_def] at hcs
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg Real.two_pi_pos.le
      (hLpos t ht).le)) hcs

/-! ### 3. Unit-`ℓ` reparametrization (`l-convex-2.tex:175`) and general isoperimetric bound -/

/-- Any `2π`-periodic `ℓ`-convex Legendre curve with `∫_0^{2π} ℓ = 2π` can be smoothly
reparametrized to unit `ℓ ≡ 1` while preserving `algebraicLength` and `algebraicArea`. -/
theorem exists_reparam_unitEll_of_period_two_pi {γ ν : ℝ → ℝ²}
    (hC : IsEllConvexLegendreCurve γ ν) (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hν_per : Function.Periodic ν (2 * Real.pi))
    (hEll : ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureL ν θ = 2 * Real.pi) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi) ∧
      (∀ θ, 0 < deriv φ θ) ∧ IsEllConvexLegendreCurve (γ ∘ φ) (ν ∘ φ) ∧
      (∀ θ, legendreCurvatureL (ν ∘ φ) θ = 1) ∧
      algebraicLength (γ ∘ φ) (ν ∘ φ) = algebraicLength γ ν ∧
      algebraicArea (γ ∘ φ) = algebraicArea γ := by
  obtain ⟨hF, hℓ_pos⟩ := isEllConvexLegendreCurve_iff.mp hC
  have hγ_cd := hF.contDiff_curve_univ
  have hν_cd := hF.contDiff_normal_univ
  have hℓ_cd := hF.contDiff_legendreCurvatureL_univ
  have hℓ_per : Function.Periodic (legendreCurvatureL ν) (2 * Real.pi) := fun θ ↦ by
    simp only [legendreCurvatureL_def, legendreMovingNormal_def, hν_per.deriv θ, hν_per θ]
  let α : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, legendreCurvatureL ν s
  have hα_deriv : ∀ u, HasDerivAt α (legendreCurvatureL ν u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hℓ_cd.continuous.intervalIntegrable _ _)
      (hℓ_cd.continuous.stronglyMeasurableAtFilter _ _) hℓ_cd.continuous.continuousAt
  have hα_eq : ∀ u, α (u + 2 * Real.pi) = α u + 2 * Real.pi := fun u ↦ by
    dsimp only [α]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hℓ_cd.continuous.intervalIntegrable 0 u)
      (hℓ_cd.continuous.intervalIntegrable u (u + 2 * Real.pi)),
      hℓ_per.intervalIntegral_add_eq u 0, zero_add, hEll]
  obtain ⟨hφ_cd, _, _, hφ_per, hφ_deriv⟩ := invFun_smooth_of_deriv_pos_equivariant
    (contDiff_infty_of_hasDerivAt hα_deriv hℓ_cd)
    (fun u ↦ by rw [(hα_deriv u).deriv]; exact hℓ_pos u) hα_eq
  let φ := Function.invFun α
  obtain ⟨hC', hEll'⟩ := hC.legendreCurvatureL_comp_eq_one_of_deriv_eq_inv hφ_cd fun θ ↦ by
    rw [(hφ_deriv θ).1, (hα_deriv (φ θ)).deriv]
  exact ⟨φ, hφ_cd, hφ_per, fun θ ↦ (hφ_deriv θ).2, hC', hEll',
    algebraicLength_comp_eq (hγ_cd.of_le (by decide)) hν_cd.continuous hγ_per hν_per
      (hφ_cd.of_le (by decide)) hφ_per,
    algebraicArea_comp_eq (hγ_cd.of_le (by decide)) hγ_per (hφ_cd.of_le (by decide)) hφ_per⟩

/-- Any `2π`-periodic `ℓ`-convex Legendre curve with `∫_0^{2π} ℓ = 2π` can be smoothly
reparametrized so that `ν ∘ φ = unitOuterNormal`, yielding a `IsClosedUnitLegendreCurve`. -/
theorem exists_reparam_unitOuterNormal_of_period_two_pi {γ ν : ℝ → ℝ²}
    (hC : IsEllConvexLegendreCurve γ ν) (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hν_per : Function.Periodic ν (2 * Real.pi))
    (hEll : ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureL ν θ = 2 * Real.pi) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi) ∧
      (∀ θ, 0 < deriv φ θ) ∧ ν ∘ φ = unitOuterNormal ∧
      IsClosedUnitLegendreCurve (γ ∘ φ) ∧
      algebraicLength (γ ∘ φ) unitOuterNormal = algebraicLength γ ν ∧
      algebraicArea (γ ∘ φ) = algebraicArea γ := by
  obtain ⟨hF, _⟩ := isEllConvexLegendreCurve_iff.mp hC
  have hγ_cd := hF.contDiff_curve_univ
  have hν_cd := hF.contDiff_normal_univ
  obtain ⟨φ₀, hφ₀_cd, hφ₀_per, hφ₀_pos, hC', hEll', _, _⟩ :=
    exists_reparam_unitEll_of_period_two_pi hC hγ_per hν_per hEll
  obtain ⟨hF', _⟩ := isEllConvexLegendreCurve_iff.mp hC'
  have hmem : ν (φ₀ 0) ∈ Metric.sphere (0 : ℝ²) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]; exact hF.norm_normal (Set.mem_univ (φ₀ 0))
  rw [← range_unitOuterNormal] at hmem
  obtain ⟨θ₀, hθ₀⟩ := hmem
  let φ : ℝ → ℝ := fun θ ↦ φ₀ (θ - θ₀)
  have hφ_cd : ContDiff ℝ ∞ φ := hφ₀_cd.comp (contDiff_id.sub contDiff_const)
  have hφ_per : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi := fun θ ↦ by
    simp only [φ, show θ + 2 * Real.pi - θ₀ = (θ - θ₀) + 2 * Real.pi by ring, hφ₀_per]
  have hφ_pos : ∀ θ, 0 < deriv φ θ := fun θ ↦ by
    have hd : HasDerivAt φ (deriv φ₀ (θ - θ₀)) θ :=
      ((((contDiff_infty_iff_deriv.mp hφ₀_cd).1 (θ - θ₀)).hasDerivAt).comp θ
        ((hasDerivAt_id' θ).sub_const θ₀)).congr_deriv (mul_one _)
    rw [hd.deriv]; exact hφ₀_pos (θ - θ₀)
  have hν_eq : ν ∘ φ = unitOuterNormal := by
    let w : ℝ → ℝ² := fun τ ↦ (ν ∘ φ₀) τ - unitOuterNormal (τ + θ₀)
    have hODE : ∀ s, HasDerivAt (fun τ ↦ ‖w τ‖ ^ 2) 0 s := fun s ↦ by
      have hw1 : HasDerivAt (ν ∘ φ₀) (rot90 ((ν ∘ φ₀) s)) s := by
        have hd := ((contDiff_infty_iff_deriv.mp hF'.contDiff_normal_univ).1 s).hasDerivAt
        have h1 := hF'.deriv_normal_univ s
        rw [hEll' s, one_smul, legendreMovingNormal_def] at h1
        rwa [← h1]
      have hw2 : HasDerivAt (fun τ ↦ unitOuterNormal (τ + θ₀))
          (rot90 (unitOuterNormal (s + θ₀))) s := by
        rw [rot90_unitOuterNormal]
        exact ((hasDerivAt_unitOuterNormal (s + θ₀)).scomp s
          ((hasDerivAt_id' s).add_const θ₀)).congr_deriv (one_smul _ _)
      have hw : HasDerivAt w (rot90 (w s)) s := by
        convert hw1.sub hw2 using 1
        simp only [w, map_sub]
      simpa only [real_inner_self_eq_norm_sq, inner_self_rot90, inner_rot90_self,
        add_zero] using hw.inner ℝ hw
    funext θ
    have hzero := is_const_of_deriv_eq_zero (fun τ ↦ (hODE τ).differentiableAt)
      (fun τ ↦ (hODE τ).deriv) (θ - θ₀) 0
    rw [show ‖w 0‖ ^ 2 = 0 by simp [w, hθ₀], sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hzero
    simpa [w, φ, sub_add_cancel] using hzero
  have hcomp := (hF.comp uniqueDiffOn_univ hφ_cd.contDiffOn (Set.mapsTo_univ φ Set.univ)).1
  rw [hν_eq] at hcomp
  have hclosed : IsClosedUnitLegendreCurve (γ ∘ φ) := isClosedUnitLegendreCurve_iff.mpr
    ⟨hcomp, fun θ ↦ by simp only [Function.comp_apply, hφ_per θ, hγ_per (φ θ)]⟩
  exact ⟨φ, hφ_cd, hφ_per, hφ_pos, hν_eq, hclosed,
    hν_eq ▸ algebraicLength_comp_eq (hγ_cd.of_le (by decide)) hν_cd.continuous hγ_per hν_per
      (hφ_cd.of_le (by decide)) hφ_per,
    algebraicArea_comp_eq (hγ_cd.of_le (by decide)) hγ_per (hφ_cd.of_le (by decide)) hφ_per⟩

/-- Isoperimetric inequality `4π A ≤ L²` for any `2π`-periodic `ℓ`-convex Legendre curve with
`∫_0^{2π} ℓ = 2π`. -/
theorem four_pi_mul_algebraicArea_le_sq_algebraicLength {γ ν : ℝ → ℝ²}
    (hC : IsEllConvexLegendreCurve γ ν) (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hν_per : Function.Periodic ν (2 * Real.pi))
    (hEll : ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureL ν θ = 2 * Real.pi) :
    4 * Real.pi * algebraicArea γ ≤ algebraicLength γ ν ^ 2 := by
  obtain ⟨φ, _, _, _, _, hclosed, hL, hA⟩ :=
    exists_reparam_unitOuterNormal_of_period_two_pi hC hγ_per hν_per hEll
  rw [← hL, ← hA]; exact four_pi_mul_algebraicArea_le_sq_algebraicLength_of_unit hclosed

/-- Along `IsAreaPreservingModelFlow` starting from `A₀ > 0` and `L₀ ≥ 0`, algebraic length remains
strictly positive, algebraic area stays constant, and algebraic length is antitone on `[0, +∞)`. -/
theorem IsAreaPreservingModelFlow.area_const_and_length_antitone {γ₀ : ℝ → ℝ²}
    {γ ν : ℝ → ℝ → ℝ²} (h : IsAreaPreservingModelFlow γ₀ γ ν)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal) :
    (∀ t ≥ 0, 0 < algebraicLength (γ t) (ν t)) ∧
      (∀ t ≥ 0, algebraicArea (γ t) = algebraicArea γ₀) ∧
      AntitoneOn (fun t ↦ algebraicLength (γ t) (ν t)) (Set.Ici 0) := by
  obtain ⟨hℓ, hflow⟩ := isAreaPreservingModelFlow_iff.mp h
  obtain ⟨_, _, _, hγ0, hν0, hper, _⟩ := isGeneralLegendreFlow_iff.mp hflow
  let L : ℝ → ℝ := fun t ↦ algebraicLength (γ t) (ν t)
  let A : ℝ → ℝ := fun t ↦ algebraicArea (γ t)
  have hL_cont : ContinuousOn L (Set.Ici 0) :=
    fun t ht ↦ (hflow.hasDerivWithinAt_algebraicLength hℓ ht).continuousWithinAt
  have hA_cont : ContinuousOn A (Set.Ici 0) :=
    fun t ht ↦ (hflow.hasDerivWithinAt_algebraicArea hℓ ht).continuousWithinAt
  have hF0 := hflow.isLegendreCurveOn_univ le_rfl
  have hclosed0 : IsClosedUnitLegendreCurve γ₀ :=
    isClosedUnitLegendreCurve_iff.mpr ⟨hγ0 ▸ hν0 ▸ hF0, hγ0 ▸ (hper 0 le_rfl).1⟩
  have hL0_pos : 0 < L 0 := by
    have hsq : 0 < L 0 ^ 2 := by
      have hiso := four_pi_mul_algebraicArea_le_sq_algebraicLength_of_unit hclosed0
      rw [show L 0 = algebraicLength γ₀ unitOuterNormal by simp [L, hγ0, hν0]]
      linarith [mul_pos (by positivity : 0 < 4 * Real.pi) hA₀]
    rcases lt_or_gt_of_ne (sq_pos_iff.mp hsq) with hlt | hgt
    · exfalso; simp only [L, hγ0, hν0] at hlt; linarith
    · exact hgt
  have hLpos : ∀ t ≥ 0, 0 < L t := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := Set.Ici 0 ∩ L ⁻¹' Set.Iic 0
    let t₁ := sInf S
    have ht₁_nonneg : 0 ≤ t₁ := le_csInf hnot fun _ hs ↦ hs.1
    have ht₁_mem : t₁ ∈ S :=
      (hL_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).csInf_mem hnot
        ⟨0, fun _ hq ↦ hq.1⟩
    have ht₁_pos : 0 < t₁ := ht₁_nonneg.lt_of_ne' fun h0 ↦ by
      have hLt₁ : L t₁ ≤ 0 := ht₁_mem.2; rw [h0] at hLt₁; linarith
    have hL_on : ∀ s ∈ Set.Ico 0 t₁, 0 < L s := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact (csInf_le (⟨0, fun _ hq ↦ hq.1⟩ : BddBelow S) ⟨hs.1, hle⟩).not_gt hs.2
    have hA_deriv_Ioo : ∀ s ∈ interior (Set.Icc 0 t₁), HasDerivAt A 0 s := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hd := hflow.hasDerivWithinAt_algebraicArea hℓ hs.1.le
      rw [integral_beta_mul_area_speed_eq_zero (hflow.isLegendreCurveOn_univ hs.1.le) (hℓ s hs.1.le)
        (hL_on s ⟨hs.1.le, hs.2⟩).ne'] at hd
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
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₁_pos.ne]; exact ⟨ht₁_pos.le, le_rfl⟩
      exact ge_of_tendsto
        ((hL_cont t₁ ht₁_nonneg).mono_left (nhdsWithin_mono _ Ico_subset_Ici_self))
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hL_on s hs).le)
    have hiso := four_pi_mul_algebraicArea_le_sq_algebraicLength
      (isEllConvexLegendreCurve_iff.mpr ⟨hflow.isLegendreCurveOn_univ ht₁_nonneg, hℓ t₁ ht₁_nonneg⟩)
      (hper t₁ ht₁_nonneg).1 (hper t₁ ht₁_nonneg).2.1
      (hflow.integral_legendreCurvatureL_eq_two_pi hℓ ht₁_nonneg)
    rw [show algebraicArea (γ t₁) = A t₁ from rfl, hAt₁,
      show A 0 = algebraicArea γ₀ by simp [A, hγ0],
      show algebraicLength (γ t₁) (ν t₁) = L t₁ from rfl,
      le_antisymm ht₁_mem.2 hLt₁_nonneg] at hiso
    linarith [mul_pos (by positivity : 0 < 4 * Real.pi) hA₀]
  exact ⟨hLpos, h.area_const_and_length_antitone_of_length_pos hLpos⟩

/-! ### 4. Global `\eqref{jh} → \eqref{yl}` tangential ODE solver (`TauCeti.flowOfLipschitz`) -/

/-- Partial derivative `(t, θ) ↦ ∂_θ g(t, θ)` is `C^∞` jointly in `(t, θ)` whenever `g` is `C^∞`. -/
theorem contDiff_uncurry_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → ℝ → G} (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (Function.uncurry fun t θ ↦ deriv (g t) θ) := by
  have hsmooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p (0, 1)) :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine contDiffOn_univ.mp (hsmooth.contDiffOn.congr fun ⟨t, θ⟩ _ ↦ ?_)
  have hd := (hg.differentiable (by decide) (t, θ)).hasFDerivAt
  have hpath : HasDerivAt (fun u : ℝ ↦ (t, u)) (0, 1) θ :=
    ((hasDerivAt_const θ t).hasFDerivAt.prodMk
      (hasDerivAt_id' θ).hasFDerivAt).hasDerivAt.congr_deriv (by simp)
  exact (hd.comp_hasDerivAt θ hpath).deriv

/-- Commutation of time derivative `∂_t` with spatial `iteratedDeriv k` for smooth families. -/
theorem hasDerivAt_iteratedDeriv_of_contDiff {g g_t : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hd : ∀ t θ, HasDerivAt (fun s ↦ g s θ) (g_t t θ) t) (k : ℕ) (t θ : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv k (g s) θ) (iteratedDeriv k (g_t t) θ) t := by
  induction k generalizing t θ with
  | zero => simpa only [iteratedDeriv_zero] using hd t θ
  | succ k ih =>
    have hg_cd : ∀ m, ContDiff ℝ ∞ (Function.uncurry fun s u ↦ iteratedDeriv m (g s) u) := by
      intro m
      induction m with
      | zero => simpa only [iteratedDeriv_zero] using hg
      | succ m ihm => simpa only [iteratedDeriv_succ] using contDiff_uncurry_deriv ihm
    let G : ℝ → ℝ → ℝ := fun s u ↦ iteratedDeriv k (g s) u
    have hG_at : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry G) (t, θ) :=
      (hg_cd k).contDiffAt.of_le (by simp)
    have hcomm := deriv_deriv_comm hG_at
    dsimp only [Function.uncurry] at hcomm
    have hdiff : DifferentiableAt ℝ (fun s ↦ deriv (G s) θ) t :=
      ((hg_cd k).contDiffAt.of_le (by simp)).differentiableAt_deriv_snd
    have hGt_eq : (fun u ↦ deriv (fun s ↦ G s u) t) = iteratedDeriv k (g_t t) :=
      funext fun u ↦ (ih t u).deriv
    simp_rw [iteratedDeriv_succ]
    change HasDerivAt (fun s ↦ deriv (G s) θ) (deriv (iteratedDeriv k (g_t t)) θ) t
    rw [← hGt_eq, ← hcomm]; exact hdiff.hasDerivAt

/-- Faà di Bruno pointwise bound on `‖iteratedDeriv n (g ∘ f) x‖` from bounds on derivatives of
`g` and `f`. -/
theorem norm_iteratedDeriv_comp_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G} {f : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : ℝ) {C M : ℝ} (hM : ∀ i, 1 ≤ i → i ≤ n → |iteratedDeriv i f x| ≤ M)
    (hC : ∀ i ≤ n, ‖iteratedDeriv i g (f x)‖ ≤ C) :
    ‖iteratedDeriv n (g ∘ f) x‖ ≤ (Nat.factorial n : ℝ) * C * (max M 1) ^ n := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine norm_iteratedFDeriv_comp_le hg hf (by simp) x (fun i hi ↦ ?_) (fun i hi1 hin ↦ ?_)
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC i hi
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    calc |iteratedDeriv i f x| ≤ M := hM i hi1 hin
      _ ≤ max M 1 := le_max_left M 1
      _ ≤ (max M 1) ^ i := le_self_pow₀ (le_max_right M 1) (by omega : i ≠ 0)

/-- Lipschitz criterion for `(t, u) ↦ (1, V t u)` from a uniform bound on `fderiv` of `V`. -/
theorem lipschitzWith_one_prod_of_fderiv_le {V : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hV : Differentiable ℝ (Function.uncurry V))
    (hbdd : ∀ p : ℝ × ℝ, ‖fderiv ℝ (Function.uncurry V) p‖ ≤ K) :
    LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)) := by
  have hLipV : LipschitzWith K (Function.uncurry V) :=
    lipschitzWith_of_nnNorm_fderiv_le hV fun p ↦ by exact_mod_cast hbdd p
  intro p q
  rw [Prod.edist_eq, edist_self, max_eq_right zero_le]
  exact hLipV p q

/-- Lipschitz criterion for `(t, u) ↦ (1, V t u)` from uniform bounds on partial derivatives. -/
theorem lipschitzWith_one_prod_of_partials_le {V : ℝ → ℝ → ℝ} {M₁ M₂ : ℝ≥0}
    (hV : Differentiable ℝ (Function.uncurry V))
    (h₁ : ∀ t u, |deriv (fun s ↦ V s u) t| ≤ M₁) (h₂ : ∀ t u, |deriv (V t) u| ≤ M₂) :
    LipschitzWith (M₁ + M₂) (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)) := by
  refine lipschitzWith_one_prod_of_fderiv_le hV fun ⟨t, u⟩ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hd := (hV (t, u)).hasFDerivAt
  have hpath1 : HasDerivAt (fun s : ℝ ↦ (s, u)) (1, 0) t :=
    ((hasDerivAt_id' t).hasFDerivAt.prodMk (hasDerivAt_const t u).hasFDerivAt
      ).hasDerivAt.congr_deriv (by simp)
  have hpath2 : HasDerivAt (fun s : ℝ ↦ (t, s)) (0, 1) u :=
    ((hasDerivAt_const u t).hasFDerivAt.prodMk (hasDerivAt_id' u).hasFDerivAt
      ).hasDerivAt.congr_deriv (by simp)
  have hd1 := hd.comp_hasDerivAt t hpath1
  change HasDerivAt (fun s ↦ V s u) (fderiv ℝ (Function.uncurry V) (t, u) (1, 0)) t at hd1
  have hd2 := hd.comp_hasDerivAt u hpath2
  change HasDerivAt (V t) (fderiv ℝ (Function.uncurry V) (t, u) (0, 1)) u at hd2
  have hv_eq : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv_eq]
  rw [map_add, map_smul, map_smul, ← hd1.deriv, ← hd2.deriv, smul_eq_mul, smul_eq_mul,
    Real.norm_eq_abs]
  have hnv1 : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have hnv2 : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
  calc |v.1 * deriv (fun s ↦ V s u) t + v.2 * deriv (V t) u|
      ≤ |v.1 * deriv (fun s ↦ V s u) t| + |v.2 * deriv (V t) u| := abs_add_le _ _
    _ = |v.1| * |deriv (fun s ↦ V s u) t| + |v.2| * |deriv (V t) u| := by rw [abs_mul, abs_mul]
    _ ≤ ‖v‖ * M₁ + ‖v‖ * M₂ := add_le_add
        (mul_le_mul hnv1 (h₁ t u) (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hnv2 (h₂ t u) (abs_nonneg _) (norm_nonneg _))
    _ = ((M₁ + M₂ : ℝ≥0) : ℝ) * ‖v‖ := by push_cast; ring

/-- Tangential reparametrization `φ(t, θ)` solving `∂_t φ = V(t, φ)` with `φ(0, θ) = θ` via
`TauCeti.flowOfLipschitz`. -/
noncomputable def tangentialReparam (V : ℝ → ℝ → ℝ) {K : ℝ≥0}
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2))) (t θ : ℝ) : ℝ :=
  (TauCeti.flowOfLipschitz (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)) hLip t (0, θ)).2

theorem tangentialReparam_def (V : ℝ → ℝ → ℝ) {K : ℝ≥0}
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2))) :
    tangentialReparam V hLip = fun t θ ↦
      (TauCeti.flowOfLipschitz (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)) hLip t (0, θ)).2 := by
  rfl

@[simp, grind =] theorem tangentialReparam_apply (V : ℝ → ℝ → ℝ) {K : ℝ≥0}
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2))) (t θ : ℝ) :
    tangentialReparam V hLip t θ =
      (TauCeti.flowOfLipschitz (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)) hLip t (0, θ)).2 := by
  rfl

private lemma flow_fst_eq_time (V : ℝ → ℝ → ℝ) {K : ℝ≥0}
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2))) (t θ : ℝ) :
    (TauCeti.flowOfLipschitz (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)) hLip t (0, θ)).1 = t := by
  let g : ℝ → ℝ := fun s ↦
    (TauCeti.flowOfLipschitz (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)) hLip s (0, θ)).1 - s
  have hd : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      (TauCeti.hasDerivAt_flowOfLipschitz hLip (0, θ) s)
    exact (hfst.sub (hasDerivAt_id' s)).congr_deriv (by simp)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  have hg0 : g 0 = 0 := by simp [g]
  linarith [hconst, hg0]

/-- Joint `C^∞` smoothness of `tangentialReparam` on `ℝ × ℝ`. -/
theorem contDiff_tangentialReparam {V : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hV : ContDiff ℝ ∞ (Function.uncurry V))
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2))) :
    ContDiff ℝ ∞ (Function.uncurry (tangentialReparam V hLip)) := by
  rw [contDiff_infty]; intro n
  have hW : ContDiff ℝ (n + 1) (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)) :=
    (contDiff_const.prodMk hV).of_le (by simp)
  have hflow := TauCeti.contDiff_flowOfLipschitz n _ hLip hW
  exact ((contDiff_snd.comp hflow).comp (contDiff_fst.prodMk (contDiff_const.prodMk
    contDiff_snd))).of_le (by exact_mod_cast Nat.le_succ n)

/-- Initial condition `tangentialReparam V hLip 0 θ = θ`. -/
@[grind =] theorem tangentialReparam_zero {V : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2))) (θ : ℝ) :
    tangentialReparam V hLip 0 θ = θ := by
  simp only [tangentialReparam_apply, Flow.map_zero_apply]

/-- Time ODE `∂_t φ(t, θ) = V(t, φ(t, θ))` for `tangentialReparam`. -/
theorem hasDerivAt_tangentialReparam {V : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2))) (t θ : ℝ) :
    HasDerivAt (fun s ↦ tangentialReparam V hLip s θ)
      (V t (tangentialReparam V hLip t θ)) t := by
  have hd := (TauCeti.hasDerivAt_flowOfLipschitz hLip (0, θ) t).snd
  rwa [flow_fst_eq_time V hLip t θ] at hd

/-- Equivariance `φ(t, θ + 2π) = φ(t, θ) + 2π` when `V(t, ·)` is `2π`-periodic. -/
theorem tangentialReparam_add_two_pi {V : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)))
    (hper : ∀ t, Function.Periodic (V t) (2 * Real.pi)) (t θ : ℝ) :
    tangentialReparam V hLip t (θ + 2 * Real.pi) = tangentialReparam V hLip t θ + 2 * Real.pi := by
  let W : ℝ × ℝ → ℝ × ℝ := fun p ↦ (1, V p.1 p.2)
  let η : ℝ → ℝ × ℝ := fun s ↦ TauCeti.flowOfLipschitz W hLip s (0, θ) + (0, 2 * Real.pi)
  have hη : ∀ s, HasDerivAt η (W (η s)) s := fun s ↦ by
    have hd := (TauCeti.hasDerivAt_flowOfLipschitz hLip (0, θ) s).add_const (0, 2 * Real.pi)
    have hfst : (TauCeti.flowOfLipschitz W hLip s (0, θ)).1 = s := flow_fst_eq_time V hLip s θ
    have heq : W (η s) = W (TauCeti.flowOfLipschitz W hLip s (0, θ)) := by
      simp only [W, η, Prod.fst_add, Prod.snd_add, add_zero, hfst]
      rw [hper s]
    rwa [heq]
  have huniq := TauCeti.eq_flowOfLipschitz hLip hη t
  have h0 : η 0 = (0, θ + 2 * Real.pi) := by simp only [η, Flow.map_zero_apply, Prod.mk_add_mk,
    add_zero]
  rw [h0] at huniq
  simpa only [η, tangentialReparam_apply, Prod.snd_add] using (congr_arg Prod.snd huniq).symm

/-- Exact exponential integrating-factor formula
`∂_θ φ(t, θ) = exp (∫_0^t V_u(s, φ(s, θ)) ds)` for `tangentialReparam`. -/
theorem deriv_tangentialReparam_eq_exp {V : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hV : ContDiff ℝ ∞ (Function.uncurry V))
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2))) (t θ : ℝ) :
    deriv (tangentialReparam V hLip t) θ =
      Real.exp (∫ s in (0 : ℝ)..t, deriv (V s) (tangentialReparam V hLip s θ)) := by
  let φ := tangentialReparam V hLip
  have hφ_cd := contDiff_tangentialReparam hV hLip
  let a : ℝ → ℝ := fun s ↦ deriv (V s) (φ s θ)
  have ha_cont : Continuous a := (contDiff_uncurry_deriv hV).continuous.comp
    (continuous_id.prodMk (hφ_cd.continuous.comp (continuous_id.prodMk continuous_const)))
  let E : ℝ → ℝ := fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, a τ)
  have hE_deriv : ∀ s, HasDerivAt E (-a s * E s) s := fun s ↦
    ((intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable 0 s)
      (ha_cont.stronglyMeasurableAtFilter _ _) ha_cont.continuousAt).neg.exp).congr_deriv
      (by simp only [E, Pi.neg_apply]; ring)
  let w : ℝ → ℝ := fun s ↦ deriv (φ s) θ
  have hw_deriv : ∀ s, HasDerivAt w (a s * w s) s := fun s ↦ by
    have h1 := hasDerivAt_iteratedDeriv_of_contDiff hφ_cd (hasDerivAt_tangentialReparam hLip) 1 s θ
    simp only [iteratedDeriv_one] at h1
    have hcomp : deriv (fun u ↦ V s (φ s u)) θ = a s * w s :=
      ((((contDiff_infty_iff_deriv.mp (hV.comp (contDiff_const.prodMk contDiff_id))).1
        (φ s θ)).hasDerivAt).comp θ
        (((contDiff_infty_iff_deriv.mp (hφ_cd.comp (contDiff_const.prodMk contDiff_id))).1
          θ).hasDerivAt)).deriv
    rwa [hcomp] at h1
  have hprod : ∀ s, HasDerivAt (fun τ ↦ w τ * E τ) 0 s := fun s ↦
    ((hw_deriv s).mul (hE_deriv s)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hprod s).differentiableAt)
    (fun s ↦ (hprod s).deriv) t 0
  have h0 : w 0 * E 0 = 1 := by
    have hφ0 : φ 0 = id := funext (tangentialReparam_zero hLip)
    simp [E, w, hφ0]
  rw [h0] at hconst
  calc w t = (w t * E t) * Real.exp (∫ τ in (0 : ℝ)..t, a τ) := by
        simp only [E]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.exp (∫ τ in (0 : ℝ)..t, a τ) := by rw [hconst, one_mul]

/-- Strict positivity `0 < ∂_θ φ(t, θ)` for `tangentialReparam`. -/
theorem deriv_tangentialReparam_pos {V : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hV : ContDiff ℝ ∞ (Function.uncurry V))
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2))) (t θ : ℝ) :
    0 < deriv (tangentialReparam V hLip t) θ := by
  rw [deriv_tangentialReparam_eq_exp hV hLip t θ]; exact Real.exp_pos _

/-- Surjectivity of `tangentialReparam V hLip t` when `V` is `2π`-periodic in `θ`. -/
theorem tangentialReparam_surjective {V : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hV : ContDiff ℝ ∞ (Function.uncurry V))
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)))
    (hper : ∀ t, Function.Periodic (V t) (2 * Real.pi)) (t : ℝ) :
    Function.Surjective (tangentialReparam V hLip t) :=
  (strictMono_and_surjective_of_deriv_pos_equivariant
    (contDiff_tangentialReparam hV hLip |>.comp (contDiff_const.prodMk contDiff_id))
    (deriv_tangentialReparam_pos hV hLip t) (tangentialReparam_add_two_pi hLip hper t)).2

/-- Tangential vector field `V(t, u) = -(βu(t, u) * fu_u(t, u)) / (1 + βu(t, u)²)` used to lift
a unit-`ℓ` flow `\eqref{jh}` to a general-gauge flow `\eqref{yl}`. -/
noncomputable def tangentialVectorField (γu : ℝ → ℝ → ℝ²) (fu : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  -(legendreCurvatureBeta (γu t) unitOuterNormal u * deriv (fu t) u) /
    (1 + legendreCurvatureBeta (γu t) unitOuterNormal u ^ 2)

theorem tangentialVectorField_def (γu : ℝ → ℝ → ℝ²) (fu : ℝ → ℝ → ℝ) :
    tangentialVectorField γu fu = fun t u ↦
      -(legendreCurvatureBeta (γu t) unitOuterNormal u * deriv (fu t) u) /
        (1 + legendreCurvatureBeta (γu t) unitOuterNormal u ^ 2) := by rfl

@[simp, grind =] theorem tangentialVectorField_apply (γu : ℝ → ℝ → ℝ²) (fu : ℝ → ℝ → ℝ)
    (t u : ℝ) :
    tangentialVectorField γu fu t u =
      -(legendreCurvatureBeta (γu t) unitOuterNormal u * deriv (fu t) u) /
        (1 + legendreCurvatureBeta (γu t) unitOuterNormal u ^ 2) := by rfl

private lemma tangentialVectorField_smooth_periodic {γu : ℝ → ℝ → ℝ²} {fu : ℝ → ℝ → ℝ}
    (hγu : ContDiff ℝ ∞ (Function.uncurry γu)) (hfu : ContDiff ℝ ∞ (Function.uncurry fu))
    (hγu_per : ∀ t, Function.Periodic (γu t) (2 * Real.pi))
    (hfu_per : ∀ t, Function.Periodic (fu t) (2 * Real.pi)) :
    ContDiff ℝ ∞ (Function.uncurry (tangentialVectorField γu fu)) ∧
      (∀ t, Function.Periodic (tangentialVectorField γu fu t) (2 * Real.pi)) := by
  have hβ : ContDiff ℝ ∞
      (Function.uncurry fun t u ↦ legendreCurvatureBeta (γu t) unitOuterNormal u) := by
    simp_rw [legendreCurvatureBeta_def, legendreMovingNormal_unitOuterNormal]
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ⟪deriv (γu p.1) p.2, unitTangent p.2⟫_ℝ)
    exact (contDiff_uncurry_deriv hγu).inner ℝ
      ((contDiff_unitTangent (n := ∞)).comp contDiff_snd)
  refine ⟨((hβ.mul (contDiff_uncurry_deriv hfu)).neg).div
    (contDiff_const.add (hβ.pow 2)) (fun _ ↦ by positivity), fun t u ↦ ?_⟩
  have hβ_per : legendreCurvatureBeta (γu t) unitOuterNormal (u + 2 * Real.pi) =
      legendreCurvatureBeta (γu t) unitOuterNormal u := by
    simp only [legendreCurvatureBeta_def, legendreMovingNormal_unitOuterNormal, (hγu_per t).deriv u,
      unitTangent_add_two_pi]
  simp only [tangentialVectorField_apply, hβ_per, (hfu_per t).deriv u]

/-- Lifting a unit-`ℓ` gauge-fixed flow `\eqref{jh}` to a general Legendre flow `\eqref{yl}`
with `ℓ(ν t) = ∂_θ φ(t) > 0` via `tangentialReparam`. -/
theorem isGeneralLegendreFlow_of_isGaugeFixedLegendreFlow {γ₀ : ℝ → ℝ²}
    {fu : ℝ → ℝ → ℝ} {γu νu : ℝ → ℝ → ℝ²}
    (hflow : IsGaugeFixedLegendreFlow γ₀ unitOuterNormal fu γu νu)
    (hγu : ContDiff ℝ ∞ (Function.uncurry γu)) (hfu : ContDiff ℝ ∞ (Function.uncurry fu))
    (hγu_per : ∀ t, Function.Periodic (γu t) (2 * Real.pi))
    (hfu_per : ∀ t, Function.Periodic (fu t) (2 * Real.pi))
    {K : ℝ≥0} (hLip : LipschitzWith K
      (fun p : ℝ × ℝ ↦ ((1 : ℝ), tangentialVectorField γu fu p.1 p.2))) :
    let φ := tangentialReparam (tangentialVectorField γu fu) hLip
    let γ : ℝ → ℝ → ℝ² := fun t θ ↦ γu t (φ t θ)
    let ν : ℝ → ℝ → ℝ² := fun t θ ↦ unitOuterNormal (φ t θ)
    let f : ℝ → ℝ → ℝ := fun t θ ↦ fu t (φ t θ)
    IsGeneralLegendreFlow γ₀ unitOuterNormal f γ ν ∧
      (∀ t ≥ 0, ∀ θ, legendreCurvatureL (ν t) θ = deriv (φ t) θ ∧
        0 < legendreCurvatureL (ν t) θ) ∧
      (∀ t ≥ 0, Set.range (γ t) = Set.range (γu t)) := by
  intro φ γ ν f
  obtain ⟨hV_cd, hV_per⟩ := tangentialVectorField_smooth_periodic hγu hfu hγu_per hfu_per
  have hφ_cd := contDiff_tangentialReparam hV_cd hLip
  have hφ_per := tangentialReparam_add_two_pi hLip hV_per
  have hφ_pos := deriv_tangentialReparam_pos hV_cd hLip
  have hφ_surj := tangentialReparam_surjective hV_cd hLip hV_per
  have hφt_cd : ∀ t, ContDiff ℝ ∞ (φ t) := fun t ↦ hφ_cd.comp (contDiff_const.prodMk contDiff_id)
  have hγut_cd : ∀ t, ContDiff ℝ ∞ (γu t) := fun t ↦ hγu.comp (contDiff_const.prodMk contDiff_id)
  have hfut_cd : ∀ t, ContDiff ℝ ∞ (fu t) := fun t ↦ hfu.comp (contDiff_const.prodMk contDiff_id)
  have hℓ_eq : ∀ t θ, legendreCurvatureL (ν t) θ = deriv (φ t) θ := fun t θ ↦ by
    simpa [ν, Function.comp_def, legendreCurvatureL_unitOuterNormal] using
      legendreCurvatureL_comp (ν := unitOuterNormal) (φ := φ t) (θ := θ)
        (differentiable_unitOuterNormal (φ t θ)) ((contDiff_infty_iff_deriv.mp (hφt_cd t)).1 θ)
  have hβ_eq : ∀ t θ, legendreCurvatureBeta (γ t) (ν t) θ =
      deriv (φ t) θ * legendreCurvatureBeta (γu t) unitOuterNormal (φ t θ) := fun t θ ↦ by
    simpa [γ, ν, Function.comp_def] using
      legendreCurvatureBeta_comp (γ := γu t) (ν := unitOuterNormal) (φ := φ t) (θ := θ)
        ((contDiff_infty_iff_deriv.mp (hγut_cd t)).1 (φ t θ))
        ((contDiff_infty_iff_deriv.mp (hφt_cd t)).1 θ)
  have hf'_eq : ∀ t θ, deriv (f t) θ = deriv (φ t) θ * deriv (fu t) (φ t θ) := fun t θ ↦ by
    rw [show f t = fu t ∘ φ t from rfl,
      ((((contDiff_infty_iff_deriv.mp (hfut_cd t)).1 (φ t θ)).hasDerivAt).comp θ
      (((contDiff_infty_iff_deriv.mp (hφt_cd t)).1 θ).hasDerivAt)).deriv]; ring
  obtain ⟨_, _, _, hγu0, _, hper_flow, hev_flow⟩ := isGaugeFixedLegendreFlow_iff.mp hflow
  have hgen : IsGeneralLegendreFlow γ₀ unitOuterNormal f γ ν := by
    rw [isGeneralLegendreFlow_iff]
    refine ⟨(hγu.comp (contDiff_fst.prodMk hφ_cd)).contDiffOn,
      ((contDiff_unitOuterNormal (n := ∞)).comp hφ_cd).contDiffOn,
      (hfu.comp (contDiff_fst.prodMk hφ_cd)).contDiffOn,
      (funext fun θ ↦ by dsimp only [γ, φ]; rw [tangentialReparam_zero, hγu0]),
      (funext fun θ ↦ by dsimp only [ν, φ]; rw [tangentialReparam_zero]), fun t ht ↦ ?_,
      fun t ht θ ↦ ?_⟩
    · have hνut : νu t = unitOuterNormal := nu_eq_initial_of_isGaugeFixedLegendreFlow hflow ht
      have hLu : IsLegendreCurveOn (γu t) unitOuterNormal Set.univ := hνut ▸ (hper_flow t ht).2.2.2
      exact ⟨fun θ ↦ by dsimp only [γ, φ]; rw [hφ_per t θ, hγu_per t (φ t θ)],
        fun θ ↦ by dsimp only [ν, φ]; rw [hφ_per t θ, unitOuterNormal_add_two_pi],
        fun θ ↦ by dsimp only [f, φ]; rw [hφ_per t θ, hfu_per t (φ t θ)],
        (hLu.comp uniqueDiffOn_univ (hφt_cd t).contDiffOn (Set.mapsTo_univ _ _)).1⟩
    · have hνut : νu t = unitOuterNormal := nu_eq_initial_of_isGaugeFixedLegendreFlow hflow ht
      have hLu : IsLegendreCurveOn (γu t) unitOuterNormal Set.univ := hνut ▸ (hper_flow t ht).2.2.2
      have hφ_ne : deriv (φ t) θ ≠ 0 := (hφ_pos t θ).ne'
      let βu := legendreCurvatureBeta (γu t) unitOuterNormal (φ t θ)
      let fu' := deriv (fu t) (φ t θ)
      have hpos : 0 < 1 + βu ^ 2 := by positivity
      have ha_id : (legendreCurvatureL (ν t) θ * deriv (f t) θ) /
          (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta (γ t) (ν t) θ ^ 2) =
          fu' / (1 + βu ^ 2) := by
        rw [hℓ_eq t θ, hf'_eq t θ, hβ_eq t θ]
        change (deriv (φ t) θ * (deriv (φ t) θ * fu')) /
            (deriv (φ t) θ ^ 2 + (deriv (φ t) θ * βu) ^ 2) = fu' / (1 + βu ^ 2)
        field_simp [hφ_ne, hpos.ne']
      have hb_id : -((legendreCurvatureBeta (γ t) (ν t) θ * deriv (f t) θ) /
          (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta (γ t) (ν t) θ ^ 2)) =
          tangentialVectorField γu fu t (φ t θ) := by
        rw [hℓ_eq t θ, hf'_eq t θ, hβ_eq t θ, tangentialVectorField_apply]
        change -((deriv (φ t) θ * βu * (deriv (φ t) θ * fu')) /
            (deriv (φ t) θ ^ 2 + (deriv (φ t) θ * βu) ^ 2)) = -(βu * fu') / (1 + βu ^ 2)
        field_simp [hφ_ne, hpos.ne']
      have hμ_eq : legendreMovingNormal (ν t) θ = unitTangent (φ t θ) := by
        simp [ν, rot90_unitOuterNormal]
      refine ⟨?_, ?_⟩
      · have hd_γu_full := (hγu.differentiable (by decide) (t, φ t θ)).hasFDerivAt
        have hpath : HasDerivWithinAt (fun s ↦ (s, φ s θ))
            (1, tangentialVectorField γu fu t (φ t θ)) (Set.Ici 0) t :=
          ((hasDerivAt_id' t).hasDerivWithinAt.hasFDerivWithinAt.prodMk
            (hasDerivAt_tangentialReparam hLip t θ).hasDerivWithinAt.hasFDerivWithinAt
            ).hasDerivWithinAt.congr_deriv
            (by simp only [ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.toSpanSingleton_apply, one_smul]; rfl)
        have hd_comp := hd_γu_full.comp_hasDerivWithinAt t hpath
        have htime_deriv : fderiv ℝ (Function.uncurry γu) (t, φ t θ) (1, 0) =
            fu' • unitTangent (φ t θ) + fu t (φ t θ) • unitOuterNormal (φ t θ) := by
          have hpath2 : HasDerivWithinAt (fun s ↦ (s, φ t θ)) (1, 0) (Set.Ici 0) t :=
            ((hasDerivAt_id' t).hasDerivWithinAt.hasFDerivWithinAt.prodMk
              (hasDerivWithinAt_const t (Set.Ici 0) (φ t θ)).hasFDerivWithinAt
              ).hasDerivWithinAt.congr_deriv
              (by simp only [ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.toSpanSingleton_apply, one_smul])
          have h2 := hd_γu_full.comp_hasDerivWithinAt t hpath2
          change HasDerivWithinAt (fun s ↦ γu s (φ t θ))
            (fderiv ℝ (Function.uncurry γu) (t, φ t θ) (1, 0)) (Set.Ici 0) t at h2
          have heq := UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffOn_Ici 0 t ht) h2
            (hev_flow t ht (φ t θ)).1
          rwa [hνut, legendreCurvatureL_unitOuterNormal, div_one,
            legendreMovingNormal_unitOuterNormal] at heq
        have hspace_deriv : fderiv ℝ (Function.uncurry γu) (t, φ t θ) (0, 1) =
            βu • unitTangent (φ t θ) := by
          have hpath3 : HasDerivAt (fun u ↦ (t, u)) (0, 1) (φ t θ) :=
            ((hasDerivAt_const (φ t θ) t).hasFDerivAt.prodMk
              (hasDerivAt_id' (φ t θ)).hasFDerivAt).hasDerivAt.congr_deriv
              (by simp only [ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.toSpanSingleton_apply, one_smul])
          have h2 := hd_γu_full.comp_hasDerivAt (φ t θ) hpath3
          change HasDerivAt (γu t) (fderiv ℝ (Function.uncurry γu) (t, φ t θ) (0, 1))
            (φ t θ) at h2
          rw [← h2.deriv, ← legendreMovingNormal_unitOuterNormal]
          exact hLu.deriv_curve_univ (φ t θ)
        have hvec : ((1 : ℝ), tangentialVectorField γu fu t (φ t θ)) =
            ((1 : ℝ), (0 : ℝ)) + tangentialVectorField γu fu t (φ t θ) • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        have hder_val : fderiv ℝ (Function.uncurry γu) (t, φ t θ)
            ((1 : ℝ), tangentialVectorField γu fu t (φ t θ)) =
            (fu' / (1 + βu ^ 2)) • unitTangent (φ t θ) +
              fu t (φ t θ) • unitOuterNormal (φ t θ) := by
          conv_lhs => rw [hvec]
          rw [map_add, map_smul, htime_deriv, hspace_deriv, tangentialVectorField_apply, smul_smul,
            add_assoc, add_comm (fu t (φ t θ) • unitOuterNormal (φ t θ)), ← add_assoc, ← add_smul]
          congr 1; congr 1
          change fu' + -(βu * fu') / (1 + βu ^ 2) * βu = fu' / (1 + βu ^ 2)
          field_simp [hpos.ne']; ring
        have hcomp' : HasDerivWithinAt (fun s ↦ γ s θ)
            (fderiv ℝ (Function.uncurry γu) (t, φ t θ)
              ((1 : ℝ), tangentialVectorField γu fu t (φ t θ))) (Set.Ici 0) t := by
          convert hd_comp using 1; rfl
        rw [ha_id, hμ_eq]; dsimp only [f, ν]; rw [← hder_val]; exact hcomp'
      · rw [hb_id, hμ_eq]
        have hφ_d : HasDerivWithinAt (fun s ↦ φ s θ)
            (tangentialVectorField γu fu t (φ t θ)) (Set.Ici 0) t :=
          (hasDerivAt_tangentialReparam hLip t θ).hasDerivWithinAt
        convert (hasDerivAt_unitOuterNormal (φ t θ)).scomp_hasDerivWithinAt t hφ_d using 1
        · rfl
  exact ⟨hgen, fun t _ θ ↦ ⟨hℓ_eq t θ, hℓ_eq t θ ▸ hφ_pos t θ⟩,
    fun t _ ↦ (hφ_surj t).range_comp (γu t)⟩

private lemma invariantAreaNonlocalTerm_comp_of_equiv {γu : ℝ → ℝ²} (hγu : ContDiff ℝ ∞ γu)
    (hγu_per : Function.Periodic γu (2 * Real.pi)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ_per : ∀ θ, φ (θ + 2 * Real.pi) = φ θ + 2 * Real.pi) (hφ_pos : ∀ θ, 0 < deriv φ θ) :
    invariantAreaNonlocalTerm (γu ∘ φ) (unitOuterNormal ∘ φ) =
      areaNonlocalTerm γu unitOuterNormal := by
  have hL_eq : algebraicLength (γu ∘ φ) (unitOuterNormal ∘ φ) =
      algebraicLength γu unitOuterNormal :=
    algebraicLength_comp_eq (hγu.of_le (by decide)) (contDiff_unitOuterNormal (n := ∞)).continuous
      hγu_per periodic_unitOuterNormal (hφ.of_le (by decide)) hφ_per
  have hdγu := (contDiff_infty_iff_deriv.mp hγu).1
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).1
  let βu : ℝ → ℝ := fun u ↦ legendreCurvatureBeta γu unitOuterNormal u
  have hβ_cont : Continuous fun u ↦ βu u ^ 2 := by
    simp_rw [βu, legendreCurvatureBeta_def, legendreMovingNormal_unitOuterNormal]
    exact (((contDiff_infty_iff_deriv.mp hγu).2).continuous.inner
      (contDiff_unitTangent (n := ∞)).continuous).pow 2
  have hβ_per : Function.Periodic (fun u ↦ βu u ^ 2) (2 * Real.pi) := fun u ↦ by
    simp only [βu, legendreCurvatureBeta_def, legendreMovingNormal_unitOuterNormal, hγu_per.deriv u,
      unitTangent_add_two_pi]
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      legendreCurvatureBeta (γu ∘ φ) (unitOuterNormal ∘ φ) θ ^ 2 /
        legendreCurvatureL (unitOuterNormal ∘ φ) θ) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), βu u ^ 2 := by
    have hpw : ∀ θ, legendreCurvatureBeta (γu ∘ φ) (unitOuterNormal ∘ φ) θ ^ 2 /
        legendreCurvatureL (unitOuterNormal ∘ φ) θ = βu (φ θ) ^ 2 * deriv φ θ := fun θ ↦ by
      rw [legendreCurvatureBeta_comp (hdγu (φ θ)) (hdφ θ),
        legendreCurvatureL_comp (differentiable_unitOuterNormal (φ θ)) (hdφ θ),
        legendreCurvatureL_unitOuterNormal, mul_one]
      have hne := (hφ_pos θ).ne'; dsimp only [βu]; field_simp [hne]
    simp_rw [hpw]
    change ∫ θ in (0 : ℝ)..(2 * Real.pi), ((fun u ↦ βu u ^ 2) ∘ φ) θ * deriv φ θ = _
    rw [intervalIntegral.integral_comp_mul_deriv (g := fun u ↦ βu u ^ 2)
      (fun θ _ ↦ (hdφ θ).hasDerivAt)
      (contDiff_infty_iff_deriv.mp hφ).2.continuous.continuousOn hβ_cont,
      show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hφ_per 0]
    simpa only [zero_add] using hβ_per.intervalIntegral_add_eq (φ 0) 0
  rw [invariantAreaNonlocalTerm_def, areaNonlocalTerm_def, hL_eq, hint_eq]

/-- Specialization of `isGeneralLegendreFlow_of_isGaugeFixedLegendreFlow` to the area-preserving
model flow `\eqref{jh2} → \eqref{model}`. -/
theorem isAreaPreservingModelFlow_of_isAreaPreservingUnitFlow {γ₀ : ℝ → ℝ²} {γu νu : ℝ → ℝ → ℝ²}
    (hA : IsAreaPreservingUnitFlow γ₀ γu νu) (hγu : ContDiff ℝ ∞ (Function.uncurry γu))
    (hfu : ContDiff ℝ ∞ (Function.uncurry (fun t θ ↦
      legendreCurvatureBeta (γu t) unitOuterNormal θ - areaNonlocalTerm (γu t) unitOuterNormal)))
    (hγu_per : ∀ t, Function.Periodic (γu t) (2 * Real.pi)) {K : ℝ≥0}
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), tangentialVectorField γu
      (fun t θ ↦ legendreCurvatureBeta (γu t) unitOuterNormal θ -
        areaNonlocalTerm (γu t) unitOuterNormal) p.1 p.2))) :
    let fu := fun t θ ↦
      legendreCurvatureBeta (γu t) unitOuterNormal θ - areaNonlocalTerm (γu t) unitOuterNormal
    let φ := tangentialReparam (tangentialVectorField γu fu) hLip
    IsAreaPreservingModelFlow γ₀ (fun t θ ↦ γu t (φ t θ))
      (fun t θ ↦ unitOuterNormal (φ t θ)) := by
  intro fu φ
  have hgf : IsGaugeFixedLegendreFlow γ₀ unitOuterNormal fu γu νu := by
    obtain ⟨h1, h2, _, h4, h5, h6, h7⟩ :=
      isGaugeFixedLegendreFlow_iff.mp (isAreaPreservingUnitFlow_iff.mp hA)
    refine isGaugeFixedLegendreFlow_iff.mpr ⟨h1, h2, hfu.contDiffOn, h4, h5,
      fun t ht ↦ ?_, fun t ht θ ↦ ?_⟩
    · have hνut := nu_eq_initial_of_isGaugeFixedLegendreFlow (isAreaPreservingUnitFlow_iff.mp hA) ht
      exact ⟨(h6 t ht).1, (h6 t ht).2.1,
        fun θ ↦ by simpa only [fu, hνut] using (h6 t ht).2.2.1 θ, (h6 t ht).2.2.2⟩
    · have hνut := nu_eq_initial_of_isGaugeFixedLegendreFlow (isAreaPreservingUnitFlow_iff.mp hA) ht
      have heq_t : fu t = fun u ↦
          legendreCurvatureBeta (γu t) (νu t) u - areaNonlocalTerm (γu t) (νu t) := by
        funext u; simp [fu, hνut]
      simpa only [heq_t] using h7 t ht θ
  have hfu_per : ∀ t, Function.Periodic (fu t) (2 * Real.pi) := fun t θ ↦ by
    simp only [fu, legendreCurvatureBeta_def, legendreMovingNormal_unitOuterNormal,
      (hγu_per t).deriv θ, unitTangent_add_two_pi]
  obtain ⟨hgen, hℓ_pos, _⟩ :=
    isGeneralLegendreFlow_of_isGaugeFixedLegendreFlow hgf hγu hfu hγu_per hfu_per hLip
  rw [isAreaPreservingModelFlow_iff]
  refine ⟨fun t ht θ ↦ (hℓ_pos t ht θ).2, ?_⟩
  obtain ⟨hV_cd, hV_per⟩ := tangentialVectorField_smooth_periodic hγu hfu hγu_per hfu_per
  have hφ_cd := contDiff_tangentialReparam hV_cd hLip
  have hφt_cd : ∀ t, ContDiff ℝ ∞ (φ t) := fun t ↦ hφ_cd.comp (contDiff_const.prodMk contDiff_id)
  have hγut_cd : ∀ t, ContDiff ℝ ∞ (γu t) := fun t ↦ hγu.comp (contDiff_const.prodMk contDiff_id)
  have heq_f : (fun t θ ↦ fu t (φ t θ)) = (fun t θ ↦
      legendreCurvatureBeta (fun u ↦ γu t (φ t u)) (fun u ↦ unitOuterNormal (φ t u)) θ /
        legendreCurvatureL (fun u ↦ unitOuterNormal (φ t u)) θ -
        invariantAreaNonlocalTerm (fun u ↦ γu t (φ t u)) (fun u ↦ unitOuterNormal (φ t u))) := by
    funext t θ
    have hℓ_ne' : deriv (φ t) θ ≠ 0 := (deriv_tangentialReparam_pos hV_cd hLip t θ).ne'
    have hβc : legendreCurvatureBeta (γu t ∘ φ t) (unitOuterNormal ∘ φ t) θ =
        deriv (φ t) θ * legendreCurvatureBeta (γu t) unitOuterNormal (φ t θ) :=
      legendreCurvatureBeta_comp ((contDiff_infty_iff_deriv.mp (hγut_cd t)).1 (φ t θ))
        ((contDiff_infty_iff_deriv.mp (hφt_cd t)).1 θ)
    have hℓc : legendreCurvatureL (unitOuterNormal ∘ φ t) θ = deriv (φ t) θ := by
      simpa [legendreCurvatureL_unitOuterNormal] using
        legendreCurvatureL_comp (differentiable_unitOuterNormal (φ t θ))
          ((contDiff_infty_iff_deriv.mp (hφt_cd t)).1 θ)
    have hinv := invariantAreaNonlocalTerm_comp_of_equiv (hγut_cd t) (hγu_per t) (hφt_cd t)
      (tangentialReparam_add_two_pi hLip hV_per t) (deriv_tangentialReparam_pos hV_cd hLip t)
    change fu t (φ t θ) = legendreCurvatureBeta (γu t ∘ φ t) (unitOuterNormal ∘ φ t) θ /
      legendreCurvatureL (unitOuterNormal ∘ φ t) θ - invariantAreaNonlocalTerm (γu t ∘ φ t)
      (unitOuterNormal ∘ φ t)
    rw [hβc, hℓc, hinv]; simp only [fu]; field_simp [hℓ_ne']
  rwa [← heq_f]

/-- Specialization of `isGeneralLegendreFlow_of_isGaugeFixedLegendreFlow` to the length-preserving
model flow `\eqref{jh1} → \eqref{model}`. -/
theorem isLengthPreservingModelFlow_of_isLengthPreservingUnitFlow {γ₀ : ℝ → ℝ²} {γu νu : ℝ → ℝ → ℝ²}
    (hL : IsLengthPreservingUnitFlow γ₀ γu νu) (hγu : ContDiff ℝ ∞ (Function.uncurry γu))
    (hfu : ContDiff ℝ ∞ (Function.uncurry (fun t θ ↦
      legendreCurvatureBeta (γu t) unitOuterNormal θ - lengthNonlocalTerm (γu t) unitOuterNormal)))
    (hγu_per : ∀ t, Function.Periodic (γu t) (2 * Real.pi)) {K : ℝ≥0}
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), tangentialVectorField γu
      (fun t θ ↦ legendreCurvatureBeta (γu t) unitOuterNormal θ -
        lengthNonlocalTerm (γu t) unitOuterNormal) p.1 p.2))) :
    let fu := fun t θ ↦
      legendreCurvatureBeta (γu t) unitOuterNormal θ - lengthNonlocalTerm (γu t) unitOuterNormal
    let φ := tangentialReparam (tangentialVectorField γu fu) hLip
    IsLengthPreservingModelFlow γ₀ (fun t θ ↦ γu t (φ t θ))
      (fun t θ ↦ unitOuterNormal (φ t θ)) := by
  intro fu φ
  have hgf : IsGaugeFixedLegendreFlow γ₀ unitOuterNormal fu γu νu := by
    obtain ⟨h1, h2, _, h4, h5, h6, h7⟩ :=
      isGaugeFixedLegendreFlow_iff.mp (isLengthPreservingUnitFlow_iff.mp hL)
    refine isGaugeFixedLegendreFlow_iff.mpr ⟨h1, h2, hfu.contDiffOn, h4, h5,
      fun t ht ↦ ?_, fun t ht θ ↦ ?_⟩
    · have hνut := nu_eq_initial_of_isGaugeFixedLegendreFlow
        (isLengthPreservingUnitFlow_iff.mp hL) ht
      exact ⟨(h6 t ht).1, (h6 t ht).2.1,
        fun θ ↦ by simpa only [fu, hνut] using (h6 t ht).2.2.1 θ, (h6 t ht).2.2.2⟩
    · have hνut := nu_eq_initial_of_isGaugeFixedLegendreFlow
        (isLengthPreservingUnitFlow_iff.mp hL) ht
      have heq_t : fu t = fun u ↦
          legendreCurvatureBeta (γu t) (νu t) u - lengthNonlocalTerm (γu t) (νu t) := by
        funext u; simp [fu, hνut]
      simpa only [heq_t] using h7 t ht θ
  have hfu_per : ∀ t, Function.Periodic (fu t) (2 * Real.pi) := fun t θ ↦ by
    simp only [fu, legendreCurvatureBeta_def, legendreMovingNormal_unitOuterNormal,
      (hγu_per t).deriv θ, unitTangent_add_two_pi]
  obtain ⟨hgen, hℓ_pos, _⟩ :=
    isGeneralLegendreFlow_of_isGaugeFixedLegendreFlow hgf hγu hfu hγu_per hfu_per hLip
  rw [isLengthPreservingModelFlow_iff]
  refine ⟨fun t ht θ ↦ (hℓ_pos t ht θ).2, ?_⟩
  obtain ⟨hV_cd, hV_per⟩ := tangentialVectorField_smooth_periodic hγu hfu hγu_per hfu_per
  have hφ_cd := contDiff_tangentialReparam hV_cd hLip
  have hφt_cd : ∀ t, ContDiff ℝ ∞ (φ t) := fun t ↦ hφ_cd.comp (contDiff_const.prodMk contDiff_id)
  have hγut_cd : ∀ t, ContDiff ℝ ∞ (γu t) := fun t ↦ hγu.comp (contDiff_const.prodMk contDiff_id)
  have heq_f : (fun t θ ↦ fu t (φ t θ)) = (fun t θ ↦
      legendreCurvatureBeta (fun u ↦ γu t (φ t u)) (fun u ↦ unitOuterNormal (φ t u)) θ /
        legendreCurvatureL (fun u ↦ unitOuterNormal (φ t u)) θ -
        lengthNonlocalTerm (fun u ↦ γu t (φ t u)) (fun u ↦ unitOuterNormal (φ t u))) := by
    funext t θ
    have hℓ_ne' : deriv (φ t) θ ≠ 0 := (deriv_tangentialReparam_pos hV_cd hLip t θ).ne'
    have hβc : legendreCurvatureBeta (γu t ∘ φ t) (unitOuterNormal ∘ φ t) θ =
        deriv (φ t) θ * legendreCurvatureBeta (γu t) unitOuterNormal (φ t θ) :=
      legendreCurvatureBeta_comp ((contDiff_infty_iff_deriv.mp (hγut_cd t)).1 (φ t θ))
        ((contDiff_infty_iff_deriv.mp (hφt_cd t)).1 θ)
    have hℓc : legendreCurvatureL (unitOuterNormal ∘ φ t) θ = deriv (φ t) θ := by
      simpa [legendreCurvatureL_unitOuterNormal] using
        legendreCurvatureL_comp (differentiable_unitOuterNormal (φ t θ))
          ((contDiff_infty_iff_deriv.mp (hφt_cd t)).1 θ)
    have hL_eq : algebraicLength (γu t ∘ φ t) (unitOuterNormal ∘ φ t) =
        algebraicLength (γu t) unitOuterNormal :=
      algebraicLength_comp_eq ((hγut_cd t).of_le (by decide))
        (contDiff_unitOuterNormal (n := ∞)).continuous (hγu_per t) periodic_unitOuterNormal
        ((hφt_cd t).of_le (by decide)) (tangentialReparam_add_two_pi hLip hV_per t)
    change fu t (φ t θ) = legendreCurvatureBeta (γu t ∘ φ t) (unitOuterNormal ∘ φ t) θ /
      legendreCurvatureL (unitOuterNormal ∘ φ t) θ -
      lengthNonlocalTerm (γu t ∘ φ t) (unitOuterNormal ∘ φ t)
    rw [hβc, hℓc, lengthNonlocalTerm_def, hL_eq]
    simp only [fu, lengthNonlocalTerm_def]; field_simp [hℓ_ne']
  rwa [← heq_f]

/-- Uniform exponential decay of `∂_t ∂_θ^k F(t, 0, θ)` implies `TendstoInCInfty` convergence of
`t ↦ F t 0` to a `C^∞` limit `φInf`. -/
theorem tendstoInCInfty_of_uniform_exp_deriv {F : ℝ → ℕ → ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hF_cd : ∀ t k, ContDiff ℝ ∞ (F t k))
    (hF_space : ∀ t k θ, deriv (F t k) θ = F t (k + 1) θ)
    (hF_time_cd : ∀ k θ, ContDiff ℝ 1 (fun s ↦ F s k θ))
    (hF_dec : ∀ k : ℕ, ∃ D ≥ 0, ∀ t ≥ 0, ∀ θ : ℝ,
      |deriv (fun s ↦ F s k θ) t| ≤ D * Real.exp (-c * t)) :
    ∃ φInf : ℝ → ℝ, ContDiff ℝ ∞ φInf ∧ TendstoInCInfty (fun t ↦ F t 0) φInf := by
  have hlim : ∀ k : ℕ, ∃ g : ℝ → ℝ, ∃ B ≥ 0, ∀ t ≥ 0, ∀ θ : ℝ,
      |F t k θ - g θ| ≤ B * Real.exp (-c * t) := fun k ↦ by
    obtain ⟨D, hD0, hDk⟩ := hF_dec k
    have hdiff_bound : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → ∀ θ : ℝ,
        |F t₂ k θ - F t₁ k θ| ≤ (D / c) * Real.exp (-c * t₁) := fun t₁ t₂ ht₁ ht₁₂ θ ↦ by
      have hFTC := intervalIntegral.integral_deriv_of_contDiffOn_Icc
        ((hF_time_cd k θ).contDiffOn) ht₁₂
      rw [← hFTC]
      have hint_exp : IntervalIntegrable (fun s ↦ D * Real.exp (-c * s)) volume t₁ t₂ :=
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
      calc |∫ s in t₁..t₂, deriv (fun τ ↦ F τ k θ) s|
          ≤ ∫ s in t₁..t₂, D * Real.exp (-c * s) := by
            rw [← Real.norm_eq_abs]
            exact intervalIntegral.norm_integral_le_of_norm_le ht₁₂
              (Eventually.of_forall fun s hs ↦ by
                rw [Real.norm_eq_abs]; exact hDk s (ht₁.trans hs.1.le) θ)
              hint_exp
        _ = (D / c) * (Real.exp (-c * t₁) - Real.exp (-c * t₂)) := by
            have hanti : ∀ s, HasDerivAt (fun τ ↦ -(D / c) * Real.exp (-c * τ))
                (D * Real.exp (-c * s)) s := fun s ↦ by
              have hd := ((Real.hasDerivAt_exp (-c * s)).comp s
                ((hasDerivAt_id s).const_mul (-c))).const_mul (-(D / c))
              refine hd.congr_deriv ?_; field_simp [hc.ne']
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s) hint_exp]
            ring
        _ ≤ (D / c) * Real.exp (-c * t₁) := by
            gcongr; exact sub_le_self _ (Real.exp_pos _).le
    have hex : ∀ θ : ℝ, ∃ L : ℝ, Tendsto (fun n : ℕ ↦ F (n : ℝ) k θ) atTop (𝓝 L) := fun θ ↦ by
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      have htend0 :
          Tendsto (fun n : ℕ ↦ (2 * (D / c)) * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using Tendsto.const_mul (2 * (D / c))
          (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
            (neg_lt_zero.mpr hc)))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend0 ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hNlt : (2 * (D / c)) * Real.exp (-c * (N : ℝ)) < ε := by
        have hdist := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist; exact hdist
      rw [Real.dist_eq]
      calc |F (m : ℝ) k θ - F (n : ℝ) k θ|
          ≤ |F (m : ℝ) k θ - F (N : ℝ) k θ| + |F (n : ℝ) k θ - F (N : ℝ) k θ| := by
            simpa only [abs_sub_comm] using
              abs_sub_le (F (m : ℝ) k θ) (F (N : ℝ) k θ) (F (n : ℝ) k θ)
        _ ≤ 2 * (D / c) * Real.exp (-c * (N : ℝ)) := by
            linarith [hdiff_bound N m (Nat.cast_nonneg N) (Nat.cast_le.mpr hm) θ,
              hdiff_bound N n (Nat.cast_nonneg N) (Nat.cast_le.mpr hn) θ]
        _ < ε := hNlt
    choose g hg using hex
    refine ⟨g, D / c, div_nonneg hD0 hc.le, fun t ht θ ↦ ?_⟩
    have hle : ∀ᶠ n : ℕ in atTop, |F t k θ - F (n : ℝ) k θ| ≤ (D / c) * Real.exp (-c * t) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil t)] with n hn
      rw [abs_sub_comm]; exact hdiff_bound t n ht ((Nat.le_ceil t).trans (Nat.cast_le.mpr hn)) θ
    exact le_of_tendsto ((continuous_const.sub continuous_id).abs.tendsto _ |>.comp (hg θ)) hle
  choose g B hB0 hB_bound using hlim
  have hg_unif : ∀ k : ℕ, TendstoUniformly (fun t θ ↦ F t k θ) (g k) atTop := fun k ↦ by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    have htend0 : Tendsto (fun t : ℝ ↦ B k * Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using Tendsto.const_mul (B k)
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)))
    filter_upwards [eventually_ge_atTop (0 : ℝ), htend0.eventually (Iio_mem_nhds hε)] with
      t ht hBt θ
    rw [Real.dist_eq, abs_sub_comm]; exact (hB_bound k t ht θ).trans_lt hBt
  have hg_deriv : ∀ k θ, HasDerivAt (g k) (g (k + 1) θ) θ := fun k θ ↦
    hasDerivAt_of_tendstoUniformly (hg_unif (k + 1))
      (Eventually.of_forall fun t u ↦ by
        rw [← hF_space t k u]
        exact ((contDiff_infty_iff_deriv.mp (hF_cd t k)).1 u).hasDerivAt)
      (fun u ↦ (hg_unif k).tendsto_at u) θ
  have hg_iter : ∀ k : ℕ, iteratedDeriv k (g 0) = g k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun θ ↦ (hg_deriv k θ).deriv
  have hF_iter : ∀ t k, iteratedDeriv k (F t 0) = F t k := fun t k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ, ih]; exact funext fun θ ↦ hF_space t k θ
  have hg_cd : ∀ (n k : ℕ), ContDiff ℝ n (g k) := fun n ↦ by
    induction n with
    | zero => exact fun k ↦ contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        fun θ ↦ (hg_deriv k θ).continuousAt)
    | succ n ih =>
      intro k; rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun θ ↦ (hg_deriv k θ).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
      rw [show deriv (g k) = g (k + 1) from funext fun θ ↦ (hg_deriv k θ).deriv]
      exact ih (k + 1)
  refine ⟨g 0, contDiff_infty.mpr (fun n ↦ hg_cd n 0), tendstoInCInfty_iff.mpr fun k ↦ ?_⟩
  simpa only [hF_iter, hg_iter] using hg_unif k

end Papers.arxiv_2404_11872
