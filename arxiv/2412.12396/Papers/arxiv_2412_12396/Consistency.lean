module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Golo A. Wimmer, Ben S. Southworth, Koki Sagiyama, Xian-Zhu Tang, "An accurate SUPG-stabilized
continuous Galerkin discretization for anisotropic heat flux in magnetic confinement fusion",
arXiv:2412.12396, https://arxiv.org/abs/2412.12396. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12396.Operators

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Consistency of the SUPG-Stabilized Mixed CG Discretization

This module formalizes the SUPG-modified mixed continuous Galerkin (CG) spatial discretization
of the anisotropic heat flux equation and proves its strong consistency (Proposition 3.1 of
arXiv:2412.12396), together with the consistency of the standard primal and Gunter mixed
formulations, advective SUPG transport energy dissipation, the alternative residual-based SUPG
formulation, total temperature conservation in the absence of Dirichlet boundary constraints,
and a concrete 3D Euclidean ball witness.

## Main declarations

- Integration by parts on Gauss--Green boundary domains:
  `contDiff_gradient`, `fderivDivergence_smul`, `integral_inner_gradient_add_mul_fderivDivergence`,
  `integral_inner_gradient_eq_neg_mul_fderivDivergence_of_boundary_zero`.
- Consistency of standard CG schemes and advective SUPG dissipation:
  `isPrimalCGWeakSol_of_strongSol`, `isMixedGunterWeakSol_of_strongSol`,
  `advectiveSUPG_energy_dissipation`.
- SUPG mixed discretization:
  `IsSUPGMixedTempEq`, `IsSUPGMixedAuxEq`, `IsSUPGMixedSol`.
- Strong consistency and intermediate elimination steps:
  `supgGradPar_sub_boundary_eq`, `supgMassFlux_eq_of_supgMixedAux`,
  `supgGradPar_eq_of_supgMixedAux`, `supgTempResidual_eq`,
  `isSUPGMixedTempEq_of_strongSol`.
- Alternative SUPG form and total temperature conservation:
  `IsAlternativeSUPGMixedSol`, `isConsistent_alternativeSUPGMixed`,
  `integral_dTdt_eq_integral_source_of_one_mem`.
- Concrete 3D non-vacuity witness: `exists_consistent_supg_ball3`.

## Source correspondence

Corresponds to `Anisotropic_CG_SUPG.tex` (arXiv:2412.12396):
- `\label{CG_straight}`: `isPrimalCGWeakSol_of_strongSol`.
- `\label{CG_mixed_Gunter}`: `isMixedGunterWeakSol_of_strongSol`.
- `\label{SUPG_adv}`: `advectiveSUPG_energy_dissipation`.
- `\label{def_cg_SUPG}`, `\label{SUPG_method_zeta}`:
  `IsSUPGMixedTempEq`, `IsSUPGMixedAuxEq`, `IsSUPGMixedSol`.
- `\label{prop_CG_consistent}`, `\label{SUPG_method_T_I}`:
  `supgGradPar_sub_boundary_eq`, `supgMassFlux_eq_of_supgMixedAux`,
  `supgGradPar_eq_of_supgMixedAux`, `supgTempResidual_eq`,
  `isSUPGMixedTempEq_of_strongSol`.
- `\label{CG_mixed_SUPG_simple}`: `IsAlternativeSUPGMixedSol`, `isConsistent_alternativeSUPGMixed`.
- Footnote 2: `integral_dTdt_eq_integral_source_of_one_mem`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2412_12396

/-! ### 1. Product Rule for Divergence and Gauss--Green Integration by Parts -/

section IntegrationByParts

variable {n : ℕ}

/-- If `f : ℝ^n → ℝ` is `C^{m+1}`, then `gradient f : ℝ^n → ℝ^n` is `C^m`. -/
theorem contDiff_gradient {m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (m + 1) f) :
    ContDiff ℝ m (gradient f) := by
  have hfd : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right le_rfl
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp hfd

private lemma continuous_fderivDivergence_of_contDiff
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hV : ContDiff ℝ 1 V) :
    Continuous (fderivDivergence V) := by
  rw [fderivDivergence_def]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((qj.contDiff.comp hV).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma integral_mul_sub_div_eq_source
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S dTdt T : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsStrongAnisotropicHeatSol Ω κDelta κPerp B S dTdt T)
    (γ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x in Ω, γ x * dTdt x - γ x * fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x) =
      ∫ x in Ω, γ x * S x := by
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  have hx_sol := isStrongAnisotropicHeatSol_iff.mp hsol x hx
  calc
    γ x * dTdt x - γ x * fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x =
        γ x * (dTdt x - fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x) := by ring
    _ = γ x * S x := by rw [hx_sol]

/-- Product rule for the coordinate divergence of a scalar multiple `g • V` on `ℝ^n`:
`div(g • V)(x) = ⟪∇g(x), V(x)⟫_ℝ + g(x) * div(V)(x)`. -/
theorem fderivDivergence_smul {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 1 g) (hV : ContDiff ℝ 1 V) (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence (fun y ↦ g y • V y) x =
      ⟪gradient g x, V x⟫_ℝ + g x * fderivDivergence V x := by
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ g y * V y j) x
          (EuclideanSpace.single j 1) =
        gradient g x j * V x j +
          g x * fderiv ℝ (fun y ↦ V y j) x (EuclideanSpace.single j 1) := by
    intro j
    let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hgd : HasFDerivAt g (fderiv ℝ g x) x := (hg.differentiable one_ne_zero x).hasFDerivAt
    have hVd : HasFDerivAt (fun y ↦ V y j) (fderiv ℝ (fun y ↦ V y j) x) x :=
      ((qj.contDiff.comp hV).differentiable one_ne_zero x).hasFDerivAt
    rw [(hgd.fun_mul hVd).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply, PiLp.single_apply, RCLike.inner_apply, conj_trivial, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp only [fderivDivergence_apply, PiLp.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
    ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm (gradient g x _)]

/-- Integration by parts on a bounded $C^1$ Gauss--Green boundary domain `D` for `g ∈ C^1` and
`V ∈ C^1`: `∫_Ω ⟪∇g, V⟫_ℝ + ∫_Ω g * div(V) = ∫_{∂Ω} g * ⟪V, n⟫_ℝ dS`. -/
theorem integral_inner_gradient_add_mul_fderivDivergence
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hbdd : IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 1 g) (hV : ContDiff ℝ 1 V) :
    (∫ x in Ω, ⟪gradient g x, V x⟫_ℝ) + (∫ x in Ω, g x * fderivDivergence V x) =
      ∫ x in frontier Ω, g x * ⟪V x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure := by
  have hgV : ContDiff ℝ 1 (fun y ↦ g y • V y) := hg.smul hV
  obtain ⟨_, _, _, _, _, _, _, hgg⟩ := isGaussGreenBoundaryDomain_iff.mp hD
  obtain ⟨_, _, hdiv⟩ := hgg (fun y ↦ g y • V y) hgV
  have hK : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hcont_grad : Continuous (gradient g) := (contDiff_gradient (m := 0) hg).continuous
  have hint1 : IntegrableOn (fun x ↦ ⟪gradient g x, V x⟫_ℝ) Ω volume :=
    ((hcont_grad.inner hV.continuous).continuousOn.integrableOn_compact hK).mono_set
      subset_closure
  have hint2 : IntegrableOn (fun x ↦ g x * fderivDivergence V x) Ω volume :=
    ((hg.continuous.mul
      (continuous_fderivDivergence_of_contDiff hV)).continuousOn.integrableOn_compact
      hK).mono_set subset_closure
  rw [← integral_add hint1 hint2]
  have hcongr :
      (∫ x in Ω, ⟪gradient g x, V x⟫_ℝ + g x * fderivDivergence V x) =
        ∫ x in Ω, fderivDivergence (fun y ↦ g y • V y) x :=
    integral_congr_ae (ae_of_all _ fun x ↦ (fderivDivergence_smul hg hV x).symm)
  rw [hcongr, hdiv]
  refine setIntegral_congr_fun measurableSet_frontier fun x _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real]

/-- Integration by parts on a bounded $C^1$ Gauss--Green boundary domain `D` when `g` vanishes on
`frontier Ω`: `∫_Ω ⟪∇g, V⟫_ℝ = - ∫_Ω g * div(V)`. -/
theorem integral_inner_gradient_eq_neg_mul_fderivDivergence_of_boundary_zero
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hbdd : IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiff ℝ 1 g) (hV : ContDiff ℝ 1 V)
    (hg0 : ∀ x ∈ frontier Ω, g x = 0) :
    ∫ x in Ω, ⟪gradient g x, V x⟫_ℝ = - ∫ x in Ω, g x * fderivDivergence V x := by
  have hibp := integral_inner_gradient_add_mul_fderivDivergence hD hbdd hg hV
  have hbdy :
      ∫ x in frontier Ω, g x * ⟪V x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure = 0 := by
    have hcongr :
        (∫ x in frontier Ω, g x * ⟪V x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) =
          ∫ _ in frontier Ω, (0 : ℝ) ∂D.boundaryMeasure :=
      setIntegral_congr_fun measurableSet_frontier fun x hx ↦ by simp [hg0 x hx]
    rw [hcongr, integral_zero]
  linarith

end IntegrationByParts

/-! ### 2. Consistency of Standard CG Schemes and Advective SUPG Dissipation -/

section StandardConsistency

variable {n : ℕ}

/-- Strong consistency of the standard primal continuous Galerkin spatial discretization
`IsPrimalCGWeakSol`: every strong solution `T` of the anisotropic heat flux equation satisfies
`\eqref{CG_straight}` for every `C^1` test function `γ ∈ V0` vanishing on `frontier Ω`. -/
theorem isPrimalCGWeakSol_of_strongSol
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ : MeasurableSet Ω) (hbdd : IsBounded Ω)
    {V0 : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)}
    (hV0_diff : ∀ γ ∈ V0, ContDiff ℝ 1 γ)
    (hV0_bdy : ∀ γ ∈ V0, ∀ x ∈ frontier Ω, γ x = 0)
    {κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S dTdt T : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : ContDiff ℝ 1 (anisotropicHeatFlux κDelta κPerp B T))
    (hκDelta : Continuous κDelta) (hκPerp : Continuous κPerp)
    (hunitB : Continuous (unitMagneticField B))
    (hT : ContDiff ℝ 2 T) (hdTdt : Continuous dTdt)
    (hsol : IsStrongAnisotropicHeatSol Ω κDelta κPerp B S dTdt T) :
    IsPrimalCGWeakSol Ω V0 κDelta κPerp B S dTdt T := by
  rw [isPrimalCGWeakSol_iff]
  intro γ hγ
  have hK : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hγ_diff : ContDiff ℝ 1 γ := hV0_diff γ hγ
  have hibp := integral_inner_gradient_eq_neg_mul_fderivDivergence_of_boundary_zero
    hD hbdd hγ_diff hq (hV0_bdy γ hγ)
  have hgradγ : Continuous (gradient γ) := (contDiff_gradient (m := 0) hγ_diff).continuous
  have hgradT : Continuous (gradient T) :=
    (contDiff_gradient (m := 0) (hT.of_le (by norm_num))).continuous
  have hint_par :
      IntegrableOn (fun x ↦ ⟪unitMagneticField B x, gradient γ x⟫_ℝ *
        (κDelta x * ⟪unitMagneticField B x, gradient T x⟫_ℝ)) Ω volume :=
    (((hunitB.inner hgradγ).mul
      (hκDelta.mul (hunitB.inner hgradT))).continuousOn.integrableOn_compact
      hK).mono_set subset_closure
  have hint_perp :
      IntegrableOn (fun x ↦ ⟪gradient γ x, κPerp x • gradient T x⟫_ℝ) Ω volume :=
    ((hgradγ.inner (hκPerp.smul hgradT)).continuousOn.integrableOn_compact hK).mono_set
      subset_closure
  have hflux_inner :
      l2Inner Ω (fun x ↦ ⟪unitMagneticField B x, gradient γ x⟫_ℝ)
          (fun x ↦ κDelta x * ⟪unitMagneticField B x, gradient T x⟫_ℝ) +
        l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient T x) =
      ∫ x in Ω, ⟪gradient γ x, anisotropicHeatFlux κDelta κPerp B T x⟫_ℝ := by
    rw [l2Inner_def, l2VecInner_def, ← integral_add hint_par hint_perp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [anisotropicHeatFlux_apply, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm (gradient γ x) (unitMagneticField B x)]
    ring
  have hint_dTdt : IntegrableOn (fun x ↦ γ x * dTdt x) Ω volume :=
    ((hγ_diff.continuous.mul hdTdt).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hint_div :
      IntegrableOn (fun x ↦ γ x * fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x)
        Ω volume :=
    ((hγ_diff.continuous.mul
      (continuous_fderivDivergence_of_contDiff hq)).continuousOn.integrableOn_compact hK).mono_set
      subset_closure
  rw [add_assoc (l2Inner Ω γ dTdt), hflux_inner, hibp, l2Inner_def, l2Inner_def,
    ← sub_eq_add_neg, ← integral_sub hint_dTdt hint_div]
  exact integral_mul_sub_div_eq_source hΩ hsol γ

/-- Strong consistency of Gunter's mixed CG--DG discretization `IsMixedGunterWeakSol`:
every strong solution `T` with `0 ≤ κDelta` and auxiliary field `ζ = √κ_Δ b · ∇T` satisfies
`\eqref{CG_mixed_Gunter}`. -/
theorem isMixedGunterWeakSol_of_strongSol
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ : MeasurableSet Ω) (hbdd : IsBounded Ω)
    {V0 W : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)}
    (hV0_diff : ∀ γ ∈ V0, ContDiff ℝ 1 γ)
    (hV0_bdy : ∀ γ ∈ V0, ∀ x ∈ frontier Ω, γ x = 0)
    {κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ}
    (hκDelta_nonneg : ∀ x, 0 ≤ κDelta x)
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S dTdt T : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : ContDiff ℝ 1 (anisotropicHeatFlux κDelta κPerp B T))
    (hκDelta : Continuous κDelta) (hκPerp : Continuous κPerp)
    (hunitB : Continuous (unitMagneticField B))
    (hT : ContDiff ℝ 2 T) (hdTdt : Continuous dTdt)
    (hsol : IsStrongAnisotropicHeatSol Ω κDelta κPerp B S dTdt T) :
    IsMixedGunterWeakSol Ω V0 W κDelta κPerp B S dTdt T
      (fun x ↦ Real.sqrt (κDelta x) * ⟪unitMagneticField B x, gradient T x⟫_ℝ) := by
  have hprimal := isPrimalCGWeakSol_of_strongSol hD hΩ hbdd hV0_diff hV0_bdy hq
    hκDelta hκPerp hunitB hT hdTdt hsol
  rw [isMixedGunterWeakSol_iff]
  refine ⟨fun γ hγ ↦ ?_, fun φ _ ↦ ?_⟩
  · have hstep :
        (fun x ↦ Real.sqrt (κDelta x) *
          (Real.sqrt (κDelta x) * ⟪unitMagneticField B x, gradient T x⟫_ℝ)) =
        fun x ↦ κDelta x * ⟪unitMagneticField B x, gradient T x⟫_ℝ := by
      ext x
      rw [← mul_assoc, Real.mul_self_sqrt (hκDelta_nonneg x)]
    rw [hstep]
    exact isPrimalCGWeakSol_iff.mp hprimal γ hγ
  · simp [l2Inner_def]

/-- Streamline-upwind energy dissipation identity for the advective SUPG transport equation
`M^a(γ, ∂_t θ_h + u · ∇θ_h) = 0`: when `θ_h ∈ C^1` vanishes on `frontier Ω` and `div(u) = 0` on
`Ω`, testing with `γ = θ_h` yields
`⟨θ_h, ∂_t θ_h⟩ + ⟨τ u · ∇θ_h, ∂_t θ_h⟩ = - ∫_Ω τ (u · ∇θ_h)^2`. -/
theorem advectiveSUPG_energy_dissipation
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ : MeasurableSet Ω) (hbdd : IsBounded Ω)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ dθdt θh : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (hdivu : ∀ x ∈ Ω, fderivDivergence u x = 0)
    (hτ : Continuous τ) (hdθdt : Continuous dθdt)
    (hθh : ContDiff ℝ 1 θh) (hθh_bdy : ∀ x ∈ frontier Ω, θh x = 0)
    (hweak : supgMassAdv Ω u τ θh (fun x ↦ dθdt x + ⟪u x, gradient θh x⟫_ℝ) = 0) :
    l2Inner Ω θh dθdt + l2Inner Ω (fun x ↦ τ x * ⟪u x, gradient θh x⟫_ℝ) dθdt =
      - ∫ x in Ω, τ x * ⟪u x, gradient θh x⟫_ℝ ^ 2 := by
  have hK : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hgradθ : Continuous (gradient θh) := (contDiff_gradient (m := 0) hθh).continuous
  have hibp := integral_inner_gradient_eq_neg_mul_fderivDivergence_of_boundary_zero
    hD hbdd hθh (hθh.smul hu) hθh_bdy
  have hskew : ∫ x in Ω, θh x * ⟪u x, gradient θh x⟫_ℝ = 0 := by
    have hlhs :
        (∫ x in Ω, ⟪gradient θh x, (θh • u) x⟫_ℝ) =
          ∫ x in Ω, θh x * ⟪u x, gradient θh x⟫_ℝ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        change ⟪gradient θh x, θh x • u x⟫_ℝ = θh x * ⟪u x, gradient θh x⟫_ℝ
        rw [inner_smul_right, real_inner_comm])
    have hrhs :
        (∫ x in Ω, θh x * fderivDivergence (θh • u) x) =
          ∫ x in Ω, θh x * ⟪u x, gradient θh x⟫_ℝ := by
      refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
      change θh x * fderivDivergence (fun y ↦ θh y • u y) x = θh x * ⟪u x, gradient θh x⟫_ℝ
      rw [fderivDivergence_smul hθh hu x, hdivu x hx, mul_zero, add_zero, real_inner_comm]
    rw [hlhs, hrhs] at hibp
    linarith
  have hint1 : IntegrableOn (fun x ↦ θh x * dθdt x) Ω volume :=
    ((hθh.continuous.mul hdθdt).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hint2 : IntegrableOn (fun x ↦ θh x * ⟪u x, gradient θh x⟫_ℝ) Ω volume :=
    ((hθh.continuous.mul (hu.continuous.inner hgradθ)).continuousOn.integrableOn_compact
      hK).mono_set subset_closure
  have hint3 : IntegrableOn (fun x ↦ τ x * ⟪u x, gradient θh x⟫_ℝ * dθdt x) Ω volume :=
    (((hτ.mul (hu.continuous.inner hgradθ)).mul hdθdt).continuousOn.integrableOn_compact
      hK).mono_set subset_closure
  have hint4 : IntegrableOn (fun x ↦ τ x * ⟪u x, gradient θh x⟫_ℝ ^ 2) Ω volume :=
    ((hτ.mul ((hu.continuous.inner hgradθ).pow 2)).continuousOn.integrableOn_compact
      hK).mono_set subset_closure
  have hint12 :
      IntegrableOn (fun x ↦ θh x * dθdt x + θh x * ⟪u x, gradient θh x⟫_ℝ) Ω volume :=
    hint1.add hint2
  have hint34 :
      IntegrableOn (fun x ↦ τ x * ⟪u x, gradient θh x⟫_ℝ * dθdt x +
        τ x * ⟪u x, gradient θh x⟫_ℝ ^ 2) Ω volume :=
    hint3.add hint4
  rw [supgMassAdv_def, l2Inner_def] at hweak
  have hexpand :
      (∫ x in Ω, (θh x + τ x * ⟪u x, gradient θh x⟫_ℝ) * (dθdt x + ⟪u x, gradient θh x⟫_ℝ)) =
        ((∫ x in Ω, θh x * dθdt x) + (∫ x in Ω, θh x * ⟪u x, gradient θh x⟫_ℝ)) +
          ((∫ x in Ω, τ x * ⟪u x, gradient θh x⟫_ℝ * dθdt x) +
            (∫ x in Ω, τ x * ⟪u x, gradient θh x⟫_ℝ ^ 2)) := by
    rw [← integral_add hint1 hint2, ← integral_add hint3 hint4, ← integral_add hint12 hint34]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  rw [hexpand, hskew, add_zero] at hweak
  rw [l2Inner_def, l2Inner_def]
  linarith

end StandardConsistency

/-! ### 3. Definition and Strong Consistency of the SUPG Mixed CG Discretization -/

section SUPGConsistency

variable {n : ℕ}

/-- Temperature equation `\eqref{SUPG_method_T}` of the SUPG-modified mixed CG spatial
discretization:
`M^a(γ, ∂_t T_h) + G^f_∥(γ, ζ_h) + ⟨∇γ, κ_⊥ ∇T_h⟩ - ⟨τ s · ∇γ, ∇ · (κ_⊥ ∇T_h)⟩ = M^a(γ, S)`
for all `γ ∈ V0`. -/
def IsSUPGMixedTempEq (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (V0 : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ))
    (κPerp : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ S dTdt Th ζh : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ γ ∈ V0,
    supgMassAdv Ω s τ γ dTdt + supgGradPar Ω s τ γ ζh +
      l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient Th x) -
      l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ)
        (fderivDivergence (fun y ↦ κPerp y • gradient Th y)) =
    supgMassAdv Ω s τ γ S

/-- Auxiliary directional-gradient equation `\eqref{SUPG_method_zeta}` of the SUPG-modified
mixed CG spatial discretization:
`M^f(η, ζ_h) - G^f_∥(T_h, η) + ∫_{∂Ω} τ η (s · ∇T_h)(n · s) dS = 0` for all `η ∈ V`. -/
def IsSUPGMixedAuxEq (D : GaussGreenBundle n)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ))
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ Th ζh : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ η ∈ V,
    supgMassFlux D.interiorSet s τ η ζh - supgGradPar D.interiorSet s τ Th η +
      ∫ x in frontier D.interiorSet,
        τ x * η x * ⟪s x, gradient Th x⟫_ℝ * ⟪D.outwardNormal x, s x⟫_ℝ ∂D.boundaryMeasure = 0

/-- Full SUPG-modified mixed CG spatial discretization `\eqref{SUPG_method}` pairing the
temperature equation `IsSUPGMixedTempEq` on `V0` and the auxiliary equation `IsSUPGMixedAuxEq`
on `V`. -/
def IsSUPGMixedSol (D : GaussGreenBundle n)
    (V0 V : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ))
    (κPerp : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ S dTdt Th ζh : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsSUPGMixedTempEq D.interiorSet V0 κPerp s τ S dTdt Th ζh ∧
    IsSUPGMixedAuxEq D V s τ Th ζh

/-- Integration-by-parts identity `\eqref{zeta_eq_reformulate}` for `G^f_∥(T, η)` minus the
boundary term `∫_{∂Ω} τ η (s · ∇T)(n · s) dS`:
`G^f_∥(T, η) - ∫_{∂Ω} τ η (s · ∇T)(n · s) dS = ⟨η, s · ∇T - τ ∇ · (s (s · ∇T))⟩`. -/
theorem supgGradPar_sub_boundary_eq
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hbdd : IsBounded Ω)
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ T η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : ContDiff ℝ 1 s) (hτ : ContDiff ℝ 1 τ) (hT : ContDiff ℝ 2 T) (hη : ContDiff ℝ 1 η) :
    supgGradPar Ω s τ T η -
        ∫ x in frontier Ω,
          τ x * η x * ⟪s x, gradient T x⟫_ℝ * ⟪D.outwardNormal x, s x⟫_ℝ ∂D.boundaryMeasure =
      l2Inner Ω η
        (fun x ↦ ⟪s x, gradient T x⟫_ℝ -
          τ x * fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x) := by
  have hK : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hgradT : ContDiff ℝ 1 (gradient T) := contDiff_gradient (m := 1) hT
  have hsgradT : ContDiff ℝ 1 (fun y ↦ ⟪s y, gradient T y⟫_ℝ) := hs.inner (𝕜 := ℝ) hgradT
  have hV : ContDiff ℝ 1 (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) := hsgradT.smul hs
  have hg : ContDiff ℝ 1 (fun y ↦ τ y * η y) := hτ.mul hη
  have hibp := integral_inner_gradient_add_mul_fderivDivergence hD hbdd hg hV
  have h_ibp_lhs1 :
      (∫ x in Ω, ⟪gradient (fun y ↦ τ y * η y) x, ⟪s x, gradient T x⟫_ℝ • s x⟫_ℝ) =
        ∫ x in Ω, ⟪s x, gradient T x⟫_ℝ * ⟪s x, gradient (fun y ↦ τ y * η y) x⟫_ℝ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [inner_smul_right, real_inner_comm (gradient (fun y ↦ τ y * η y) x) (s x)]
  have h_ibp_lhs2 :
      (∫ x in Ω, (τ x * η x) * fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x) =
        ∫ x in Ω, η x * (τ x * fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  have h_ibp_rhs :
      (∫ x in frontier Ω,
        (τ x * η x) * ⟪⟪s x, gradient T x⟫_ℝ • s x, D.outwardNormal x⟫_ℝ ∂D.boundaryMeasure) =
      ∫ x in frontier Ω,
        τ x * η x * ⟪s x, gradient T x⟫_ℝ * ⟪D.outwardNormal x, s x⟫_ℝ ∂D.boundaryMeasure := by
    refine setIntegral_congr_fun measurableSet_frontier fun x _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (s x)]
    ring
  rw [h_ibp_lhs1, h_ibp_lhs2, h_ibp_rhs] at hibp
  have hint_a :
      IntegrableOn (fun x ↦ ⟪s x, gradient T x⟫_ℝ * η x) Ω volume :=
    ((hsgradT.continuous.mul hη.continuous).continuousOn.integrableOn_compact hK).mono_set
      subset_closure
  have hint_b :
      IntegrableOn (fun x ↦ ⟪s x, gradient T x⟫_ℝ * ⟪s x, gradient (fun y ↦ τ y * η y) x⟫_ℝ)
        Ω volume :=
    ((hsgradT.continuous.mul
      (hs.continuous.inner
        (contDiff_gradient (m := 0) hg).continuous)).continuousOn.integrableOn_compact
      hK).mono_set subset_closure
  have hint_c :
      IntegrableOn (fun x ↦ η x * (τ x * fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x))
        Ω volume :=
    ((hη.continuous.mul (hτ.continuous.mul
      (continuous_fderivDivergence_of_contDiff hV))).continuousOn.integrableOn_compact
      hK).mono_set subset_closure
  rw [supgGradPar_def, supgMassFlux_def, l2Inner_def, l2Inner_def]
  have hsplit1 :
      (∫ x in Ω, ⟪s x, gradient T x⟫_ℝ * (η x + ⟪s x, gradient (fun y ↦ τ y * η y) x⟫_ℝ)) =
        (∫ x in Ω, ⟪s x, gradient T x⟫_ℝ * η x) +
          (∫ x in Ω, ⟪s x, gradient T x⟫_ℝ * ⟪s x, gradient (fun y ↦ τ y * η y) x⟫_ℝ) := by
    rw [← integral_add hint_a hint_b]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have hsplit2 :
      (∫ x in Ω, η x * (⟪s x, gradient T x⟫_ℝ -
          τ x * fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x)) =
        (∫ x in Ω, ⟪s x, gradient T x⟫_ℝ * η x) -
          (∫ x in Ω, η x * (τ x * fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x)) := by
    rw [← integral_sub hint_a hint_c]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [hsplit1, hsplit2]
  linarith

/-- Reformulated auxiliary equation `\eqref{zeta_eq_reformulate}` when `ζh` satisfies
`IsSUPGMixedAuxEq`:
`M^f(η, ζ_h) = ⟨η, s · ∇T - τ ∇ · (s (s · ∇T))⟩`. -/
theorem supgMassFlux_eq_of_supgMixedAux
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hbdd : IsBounded Ω)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ T ζh η : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : ContDiff ℝ 1 s) (hτ : ContDiff ℝ 1 τ) (hT : ContDiff ℝ 2 T)
    (hη_diff : ContDiff ℝ 1 η) (hη_mem : η ∈ V)
    (haux : IsSUPGMixedAuxEq D V s τ T ζh) :
    supgMassFlux Ω s τ η ζh =
      l2Inner Ω η
        (fun x ↦ ⟪s x, gradient T x⟫_ℝ -
          τ x * fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x) := by
  have hD_set : D.interiorSet = Ω := (isGaussGreenBoundaryDomain_iff.mp hD).1
  have haux_η := haux η hη_mem
  rw [hD_set] at haux_η
  have hsub := supgGradPar_sub_boundary_eq hD hbdd hs hτ hT hη_diff
  linarith

/-- Auxiliary flux elimination identity (3.14) obtained by testing `IsSUPGMixedAuxEq` with
`η = s · ∇γ`:
`G^f_∥(γ, ζ_h) = ⟨s · ∇γ, s · ∇T - τ ∇ · (s (s · ∇T))⟩`. -/
theorem supgGradPar_eq_of_supgMixedAux
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hbdd : IsBounded Ω)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ T ζh γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : ContDiff ℝ 1 s) (hτ : ContDiff ℝ 1 τ) (hT : ContDiff ℝ 2 T) (hγ : ContDiff ℝ 2 γ)
    (hsγ_mem : (fun x ↦ ⟪s x, gradient γ x⟫_ℝ) ∈ V)
    (haux : IsSUPGMixedAuxEq D V s τ T ζh) :
    supgGradPar Ω s τ γ ζh =
      l2Inner Ω (fun x ↦ ⟪s x, gradient γ x⟫_ℝ)
        (fun x ↦ ⟪s x, gradient T x⟫_ℝ -
          τ x * fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x) := by
  have hη_diff : ContDiff ℝ 1 (fun x ↦ ⟪s x, gradient γ x⟫_ℝ) :=
    hs.inner (𝕜 := ℝ) (contDiff_gradient (m := 1) hγ)
  rw [supgGradPar_def]
  exact supgMassFlux_eq_of_supgMixedAux hD hbdd hs hτ hT hη_diff hsγ_mem haux

/-- Exact SUPG residual decomposition identity `\eqref{SUPG_method_T_I}` / `(3.16)`:
once `G^f_∥(γ, ζ_h)` is eliminated via `supgGradPar_eq_of_supgMixedAux`, the discrete SUPG
temperature residual splits into the standard Galerkin residual plus the strong-form residual
tested against `τ s · ∇γ`. -/
theorem supgTempResidual_eq
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hbdd : IsBounded Ω)
    {κPerp : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ S dTdt T ζh γ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : ContDiff ℝ 1 s) (hτ : ContDiff ℝ 1 τ) (hκPerp : ContDiff ℝ 1 κPerp)
    (hT : ContDiff ℝ 2 T) (hγ : ContDiff ℝ 2 γ)
    (hdTdt : Continuous dTdt) (hS : Continuous S)
    (helim : supgGradPar Ω s τ γ ζh =
      l2Inner Ω (fun x ↦ ⟪s x, gradient γ x⟫_ℝ)
        (fun x ↦ ⟪s x, gradient T x⟫_ℝ -
          τ x * fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x)) :
    (supgMassAdv Ω s τ γ dTdt + supgGradPar Ω s τ γ ζh +
        l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient T x) -
        l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ)
          (fderivDivergence (fun y ↦ κPerp y • gradient T y))) -
      supgMassAdv Ω s τ γ S =
    (l2Inner Ω γ dTdt +
        l2Inner Ω (fun x ↦ ⟪s x, gradient γ x⟫_ℝ) (fun x ↦ ⟪s x, gradient T x⟫_ℝ) +
        l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient T x) -
        l2Inner Ω γ S) +
      l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ)
        (fun x ↦ dTdt x - fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x -
          fderivDivergence (fun y ↦ κPerp y • gradient T y) x - S x) := by
  have hK : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hgradγ : ContDiff ℝ 1 (gradient γ) := contDiff_gradient (m := 1) hγ
  have hgradT : ContDiff ℝ 1 (gradient T) := contDiff_gradient (m := 1) hT
  have hsγ : ContDiff ℝ 1 (fun x ↦ ⟪s x, gradient γ x⟫_ℝ) := hs.inner (𝕜 := ℝ) hgradγ
  have hsT : ContDiff ℝ 1 (fun x ↦ ⟪s x, gradient T x⟫_ℝ) := hs.inner (𝕜 := ℝ) hgradT
  have hdiv_par : Continuous (fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y)) :=
    continuous_fderivDivergence_of_contDiff (hsT.smul hs)
  have hdiv_perp : Continuous (fderivDivergence (fun y ↦ κPerp y • gradient T y)) :=
    continuous_fderivDivergence_of_contDiff (hκPerp.smul hgradT)
  have h_ma_dTdt :
      supgMassAdv Ω s τ γ dTdt =
        l2Inner Ω γ dTdt + l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ) dTdt := by
    have h1 : IntegrableOn (fun x ↦ γ x * dTdt x) Ω volume :=
      ((hγ.continuous.mul hdTdt).continuousOn.integrableOn_compact hK).mono_set subset_closure
    have h2 : IntegrableOn (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ * dTdt x) Ω volume :=
      (((hτ.continuous.mul hsγ.continuous).mul hdTdt).continuousOn.integrableOn_compact
        hK).mono_set subset_closure
    rw [supgMassAdv_def, l2Inner_def, l2Inner_def, l2Inner_def, ← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have h_ma_S :
      supgMassAdv Ω s τ γ S =
        l2Inner Ω γ S + l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ) S := by
    have h1 : IntegrableOn (fun x ↦ γ x * S x) Ω volume :=
      ((hγ.continuous.mul hS).continuousOn.integrableOn_compact hK).mono_set subset_closure
    have h2 : IntegrableOn (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ * S x) Ω volume :=
      (((hτ.continuous.mul hsγ.continuous).mul hS).continuousOn.integrableOn_compact
        hK).mono_set subset_closure
    rw [supgMassAdv_def, l2Inner_def, l2Inner_def, l2Inner_def, ← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have h_gf_split :
      l2Inner Ω (fun x ↦ ⟪s x, gradient γ x⟫_ℝ)
        (fun x ↦ ⟪s x, gradient T x⟫_ℝ -
          τ x * fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x) =
      l2Inner Ω (fun x ↦ ⟪s x, gradient γ x⟫_ℝ) (fun x ↦ ⟪s x, gradient T x⟫_ℝ) -
        l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ)
          (fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y)) := by
    have h1 : IntegrableOn (fun x ↦ ⟪s x, gradient γ x⟫_ℝ * ⟪s x, gradient T x⟫_ℝ) Ω volume :=
      ((hsγ.continuous.mul hsT.continuous).continuousOn.integrableOn_compact hK).mono_set
        subset_closure
    have h2 :
        IntegrableOn (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ *
          fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x) Ω volume :=
      (((hτ.continuous.mul hsγ.continuous).mul hdiv_par).continuousOn.integrableOn_compact
        hK).mono_set subset_closure
    rw [l2Inner_def, l2Inner_def, l2Inner_def, ← integral_sub h1 h2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have h_rhs_strong :
      l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ)
        (fun x ↦ dTdt x - fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x -
          fderivDivergence (fun y ↦ κPerp y • gradient T y) x - S x) =
      l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ) dTdt -
        l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ)
          (fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y)) -
        l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ)
          (fderivDivergence (fun y ↦ κPerp y • gradient T y)) -
        l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ) S := by
    have h1 : IntegrableOn (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ * dTdt x) Ω volume :=
      (((hτ.continuous.mul hsγ.continuous).mul hdTdt).continuousOn.integrableOn_compact
        hK).mono_set subset_closure
    have h2 :
        IntegrableOn (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ *
          fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x) Ω volume :=
      (((hτ.continuous.mul hsγ.continuous).mul hdiv_par).continuousOn.integrableOn_compact
        hK).mono_set subset_closure
    have h3 :
        IntegrableOn (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ *
          fderivDivergence (fun y ↦ κPerp y • gradient T y) x) Ω volume :=
      (((hτ.continuous.mul hsγ.continuous).mul hdiv_perp).continuousOn.integrableOn_compact
        hK).mono_set subset_closure
    have h4 : IntegrableOn (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ * S x) Ω volume :=
      (((hτ.continuous.mul hsγ.continuous).mul hS).continuousOn.integrableOn_compact
        hK).mono_set subset_closure
    have h12 :
        IntegrableOn (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ * dTdt x -
          τ x * ⟪s x, gradient γ x⟫_ℝ *
            fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x) Ω volume :=
      h1.sub h2
    have h123 :
        IntegrableOn (fun x ↦ (τ x * ⟪s x, gradient γ x⟫_ℝ * dTdt x -
          τ x * ⟪s x, gradient γ x⟫_ℝ *
            fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x) -
          τ x * ⟪s x, gradient γ x⟫_ℝ *
            fderivDivergence (fun y ↦ κPerp y • gradient T y) x) Ω volume :=
      h12.sub h3
    rw [l2Inner_def, l2Inner_def, l2Inner_def, l2Inner_def, l2Inner_def,
      ← integral_sub h1 h2, ← integral_sub h12 h3, ← integral_sub h123 h4]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  rw [helim, h_ma_dTdt, h_ma_S, h_gf_split, h_rhs_strong]
  ring

/-- **Proposition 3.1: Strong consistency of the SUPG-modified
mixed CG discretization.** If `T` is a sufficiently regular strong solution of the anisotropic
heat flux equation on a bounded Gauss--Green boundary domain `D` (`0 ≤ κDelta`, `s = √κ_Δ b`)
and `ζh` satisfies the auxiliary equation `IsSUPGMixedAuxEq` on `V`, then `(T, ζh)` satisfies the
SUPG temperature equation `IsSUPGMixedTempEq` for every sufficiently regular test function
`γ ∈ V0` vanishing on `frontier Ω` with `s · ∇γ ∈ V`. -/
theorem isSUPGMixedTempEq_of_strongSol
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ : MeasurableSet Ω) (hbdd : IsBounded Ω)
    {V0 V : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)}
    {κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV0_diff : ∀ γ ∈ V0, ContDiff ℝ 2 γ)
    (hV0_bdy : ∀ γ ∈ V0, ∀ x ∈ frontier Ω, γ x = 0)
    (hV0_grad : ∀ γ ∈ V0, (fun x ↦ ⟪upwindVelocity κDelta B x, gradient γ x⟫_ℝ) ∈ V)
    (hκDelta_nonneg : ∀ x, 0 ≤ κDelta x)
    {τ S dTdt T ζh : EuclideanSpace ℝ (Fin n) → ℝ}
    (hs : ContDiff ℝ 1 (upwindVelocity κDelta B))
    (hτ : ContDiff ℝ 1 τ) (hκPerp : ContDiff ℝ 1 κPerp)
    (hT : ContDiff ℝ 2 T) (hdTdt : Continuous dTdt) (hS : Continuous S)
    (hsol : IsStrongAnisotropicHeatSol Ω κDelta κPerp B S dTdt T)
    (haux : IsSUPGMixedAuxEq D V (upwindVelocity κDelta B) τ T ζh) :
    IsSUPGMixedTempEq Ω V0 κPerp (upwindVelocity κDelta B) τ S dTdt T ζh := by
  let s := upwindVelocity κDelta B
  have hK : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hgradT : ContDiff ℝ 1 (gradient T) := contDiff_gradient (m := 1) hT
  have hsT : ContDiff ℝ 1 (fun x ↦ ⟪s x, gradient T x⟫_ℝ) := hs.inner (𝕜 := ℝ) hgradT
  have hV_par : ContDiff ℝ 1 (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) := hsT.smul hs
  have hV_perp : ContDiff ℝ 1 (fun y ↦ κPerp y • gradient T y) := hκPerp.smul hgradT
  have hflux_eq :
      anisotropicHeatFlux κDelta κPerp B T =
        fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y + κPerp y • gradient T y := by
    ext y
    rw [anisotropicHeatFlux_apply, ← inner_upwindVelocity_smul_self (hκDelta_nonneg y) B]
  have hq : ContDiff ℝ 1 (anisotropicHeatFlux κDelta κPerp B T) := by
    rw [hflux_eq]; exact hV_par.add hV_perp
  have hdiv_flux : ∀ x,
      fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x =
        fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x +
          fderivDivergence (fun y ↦ κPerp y • gradient T y) x := by
    intro x
    rw [hflux_eq]
    simp only [fderivDivergence_apply, PiLp.add_apply]
    have hterm : ∀ j : Fin n,
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
          (⟪s y, gradient T y⟫_ℝ • s y) j + (κPerp y • gradient T y) j) x
            (EuclideanSpace.single j 1) =
          fderiv ℝ (fun y ↦ (⟪s y, gradient T y⟫_ℝ • s y) j) x (EuclideanSpace.single j 1) +
            fderiv ℝ (fun y ↦ (κPerp y • gradient T y) j) x (EuclideanSpace.single j 1) := by
      intro j
      let qj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
      have h1 : DifferentiableAt ℝ (fun y ↦ (⟪s y, gradient T y⟫_ℝ • s y) j) x :=
        (qj.contDiff.comp hV_par).differentiable one_ne_zero x
      have h2 : DifferentiableAt ℝ (fun y ↦ (κPerp y • gradient T y) j) x :=
        (qj.contDiff.comp hV_perp).differentiable one_ne_zero x
      change fderiv ℝ ((fun y ↦ (⟪s y, gradient T y⟫_ℝ • s y) j) +
        (fun y ↦ (κPerp y • gradient T y) j)) x (EuclideanSpace.single j 1) = _
      rw [fderiv_add h1 h2, add_apply]
    simp only [hterm, Finset.sum_add_distrib]
  intro γ hγ
  have hγ_diff2 : ContDiff ℝ 2 γ := hV0_diff γ hγ
  have hγ_diff1 : ContDiff ℝ 1 γ := hγ_diff2.of_le (by norm_num)
  have h_elim := supgGradPar_eq_of_supgMixedAux hD hbdd hs hτ hT hγ_diff2 (hV0_grad γ hγ) haux
  have h_res := supgTempResidual_eq hbdd hs hτ hκPerp hT hγ_diff2 hdTdt hS h_elim
  have hibp := integral_inner_gradient_eq_neg_mul_fderivDivergence_of_boundary_zero
    hD hbdd hγ_diff1 hq (hV0_bdy γ hγ)
  have hgradγ : Continuous (gradient γ) := (contDiff_gradient (m := 0) hγ_diff1).continuous
  have hsγ : Continuous (fun x ↦ ⟪s x, gradient γ x⟫_ℝ) := hs.continuous.inner hgradγ
  have hint_par :
      IntegrableOn (fun x ↦ ⟪s x, gradient γ x⟫_ℝ * ⟪s x, gradient T x⟫_ℝ) Ω volume :=
    ((hsγ.mul hsT.continuous).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hint_perp :
      IntegrableOn (fun x ↦ ⟪gradient γ x, κPerp x • gradient T x⟫_ℝ) Ω volume :=
    ((hgradγ.inner (hκPerp.continuous.smul hgradT.continuous)).continuousOn.integrableOn_compact
      hK).mono_set subset_closure
  have h_weak_lhs :
      l2Inner Ω (fun x ↦ ⟪s x, gradient γ x⟫_ℝ) (fun x ↦ ⟪s x, gradient T x⟫_ℝ) +
        l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient T x) =
      ∫ x in Ω, ⟪gradient γ x, anisotropicHeatFlux κDelta κPerp B T x⟫_ℝ := by
    rw [l2Inner_def, l2VecInner_def, ← integral_add hint_par hint_perp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hflux_eq, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm]
    ring
  have hint_dTdt : IntegrableOn (fun x ↦ γ x * dTdt x) Ω volume :=
    ((hγ_diff1.continuous.mul hdTdt).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hint_div :
      IntegrableOn (fun x ↦ γ x * fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x)
        Ω volume :=
    ((hγ_diff1.continuous.mul
      (continuous_fderivDivergence_of_contDiff hq)).continuousOn.integrableOn_compact hK).mono_set
      subset_closure
  have h_std_zero :
      l2Inner Ω γ dTdt +
        l2Inner Ω (fun x ↦ ⟪s x, gradient γ x⟫_ℝ) (fun x ↦ ⟪s x, gradient T x⟫_ℝ) +
        l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient T x) -
        l2Inner Ω γ S = 0 := by
    rw [add_assoc (l2Inner Ω γ dTdt), h_weak_lhs, hibp, l2Inner_def, l2Inner_def,
      ← sub_eq_add_neg, ← integral_sub hint_dTdt hint_div,
      integral_mul_sub_div_eq_source hΩ hsol γ, sub_self]
  have h_supg_zero :
      l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ)
        (fun x ↦ dTdt x - fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x -
          fderivDivergence (fun y ↦ κPerp y • gradient T y) x - S x) = 0 := by
    rw [l2Inner_def]
    have hcongr :
        (∫ x in Ω, (τ x * ⟪s x, gradient γ x⟫_ℝ) *
          (dTdt x - fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x -
            fderivDivergence (fun y ↦ κPerp y • gradient T y) x - S x)) =
        ∫ _ in Ω, (0 : ℝ) := by
      refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
      have hx_sol := isStrongAnisotropicHeatSol_iff.mp hsol x hx
      rw [hdiv_flux x] at hx_sol
      have h0 :
          dTdt x - fderivDivergence (fun y ↦ ⟪s y, gradient T y⟫_ℝ • s y) x -
            fderivDivergence (fun y ↦ κPerp y • gradient T y) x - S x = 0 := by linarith
      rw [h0, mul_zero]
    rw [hcongr, integral_zero]
  rw [h_std_zero, h_supg_zero, add_zero] at h_res
  exact sub_eq_zero.mp h_res

end SUPGConsistency

/-! ### 4. Alternative SUPG Formulation, Total Temperature Conservation & 3D Witness -/

section RemarksAndWitness

variable {n : ℕ}

/-- Alternative residual-based SUPG mixed formulation `\eqref{CG_mixed_SUPG_simple}` (Remark 3.1):
adds `⟨τ s · ∇γ, T_rhs⟩` directly to the temperature equation and tests `ζ_h - s · ∇T_h` against
`η + τ s · ∇η`. -/
def IsAlternativeSUPGMixedSol (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (V0 V : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ))
    (κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (τ S dTdt Th ζh : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  let s := upwindVelocity κDelta B
  (∀ γ ∈ V0,
    l2Inner Ω γ dTdt +
      l2Inner Ω (fun x ↦ ⟪s x, gradient γ x⟫_ℝ) ζh +
      l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient Th x) =
    l2Inner Ω γ S -
      l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ)
        (fun x ↦ dTdt x - fderivDivergence (anisotropicHeatFlux κDelta κPerp B Th) x - S x)) ∧
  (∀ η ∈ V,
    l2Inner Ω (fun x ↦ η x + τ x * ⟪s x, gradient η x⟫_ℝ)
      (fun x ↦ ζh x - ⟪s x, gradient Th x⟫_ℝ) = 0)

/-- Strong consistency of the alternative SUPG mixed formulation `\eqref{CG_mixed_SUPG_simple}`:
any strong solution `T` of `\eqref{T_eqn_orig}` together with `ζ = s · ∇T` solves
`IsAlternativeSUPGMixedSol`. -/
theorem isConsistent_alternativeSUPGMixed
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain Ω D) (hΩ : MeasurableSet Ω) (hbdd : IsBounded Ω)
    {V0 V : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)}
    (hV0_diff : ∀ γ ∈ V0, ContDiff ℝ 1 γ)
    (hV0_bdy : ∀ γ ∈ V0, ∀ x ∈ frontier Ω, γ x = 0)
    {κDelta κPerp : EuclideanSpace ℝ (Fin n) → ℝ}
    (hκDelta_nonneg : ∀ x, 0 ≤ κDelta x)
    {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ S dTdt T : EuclideanSpace ℝ (Fin n) → ℝ}
    (hq : ContDiff ℝ 1 (anisotropicHeatFlux κDelta κPerp B T))
    (hs : Continuous (upwindVelocity κDelta B))
    (hκPerp : Continuous κPerp)
    (hT : ContDiff ℝ 2 T) (hdTdt : Continuous dTdt)
    (hsol : IsStrongAnisotropicHeatSol Ω κDelta κPerp B S dTdt T) :
    IsAlternativeSUPGMixedSol Ω V0 V κDelta κPerp B τ S dTdt T
      (fun x ↦ ⟪upwindVelocity κDelta B x, gradient T x⟫_ℝ) := by
  let s := upwindVelocity κDelta B
  have hK : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hgradT : Continuous (gradient T) :=
    (contDiff_gradient (m := 0) (hT.of_le (by norm_num))).continuous
  refine ⟨fun γ hγ ↦ ?_, fun η _ ↦ ?_⟩
  · have hγ_diff : ContDiff ℝ 1 γ := hV0_diff γ hγ
    have hgradγ : Continuous (gradient γ) := (contDiff_gradient (m := 0) hγ_diff).continuous
    have hibp := integral_inner_gradient_eq_neg_mul_fderivDivergence_of_boundary_zero
      hD hbdd hγ_diff hq (hV0_bdy γ hγ)
    have hint_par :
        IntegrableOn (fun x ↦ ⟪s x, gradient γ x⟫_ℝ * ⟪s x, gradient T x⟫_ℝ) Ω volume :=
      (((hs.inner hgradγ).mul (hs.inner hgradT)).continuousOn.integrableOn_compact hK).mono_set
        subset_closure
    have hint_perp :
        IntegrableOn (fun x ↦ ⟪gradient γ x, κPerp x • gradient T x⟫_ℝ) Ω volume :=
      ((hgradγ.inner (hκPerp.smul hgradT)).continuousOn.integrableOn_compact hK).mono_set
        subset_closure
    have hflux_inner :
        l2Inner Ω (fun x ↦ ⟪s x, gradient γ x⟫_ℝ) (fun x ↦ ⟪s x, gradient T x⟫_ℝ) +
          l2VecInner Ω (gradient γ) (fun x ↦ κPerp x • gradient T x) =
        ∫ x in Ω, ⟪gradient γ x, anisotropicHeatFlux κDelta κPerp B T x⟫_ℝ := by
      rw [l2Inner_def, l2VecInner_def, ← integral_add hint_par hint_perp]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [anisotropicHeatFlux_apply, inner_add_right, inner_smul_right,
        ← inner_upwindVelocity_smul_self (hκDelta_nonneg x) B, inner_smul_right, real_inner_comm]
      ring
    have hint_dTdt : IntegrableOn (fun x ↦ γ x * dTdt x) Ω volume :=
      ((hγ_diff.continuous.mul hdTdt).continuousOn.integrableOn_compact hK).mono_set subset_closure
    have hint_div :
        IntegrableOn (fun x ↦ γ x * fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x)
          Ω volume :=
      ((hγ_diff.continuous.mul
        (continuous_fderivDivergence_of_contDiff hq)).continuousOn.integrableOn_compact
        hK).mono_set subset_closure
    have h_rhs_zero :
        l2Inner Ω (fun x ↦ τ x * ⟪s x, gradient γ x⟫_ℝ)
          (fun x ↦ dTdt x - fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x - S x) =
        0 := by
      rw [l2Inner_def]
      have hcongr :
          (∫ x in Ω, (τ x * ⟪s x, gradient γ x⟫_ℝ) *
            (dTdt x - fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x - S x)) =
          ∫ _ in Ω, (0 : ℝ) := by
        refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
        have hx_sol := isStrongAnisotropicHeatSol_iff.mp hsol x hx
        have h0 : dTdt x - fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x - S x = 0 := by
          linarith
        rw [h0, mul_zero]
      rw [hcongr, integral_zero]
    rw [h_rhs_zero, sub_zero, add_assoc, hflux_inner, hibp, l2Inner_def, l2Inner_def,
      ← sub_eq_add_neg, ← integral_sub hint_dTdt hint_div]
    exact integral_mul_sub_div_eq_source hΩ hsol γ
  · simp [l2Inner_def]

/-- Total temperature conservation (Footnote 2): when the constant function `1` lies in the test
space `V0` (in the absence of Dirichlet boundary constraints), any solution of the SUPG mixed
temperature equation `IsSUPGMixedTempEq` satisfies `∫_Ω ∂_t T_h = ∫_Ω S`. -/
theorem integral_dTdt_eq_integral_source_of_one_mem
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {V0 : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ)}
    {κPerp : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ S dTdt Th ζh : EuclideanSpace ℝ (Fin n) → ℝ}
    (h1 : (1 : EuclideanSpace ℝ (Fin n) → ℝ) ∈ V0)
    (hT_eq : IsSUPGMixedTempEq Ω V0 κPerp s τ S dTdt Th ζh) :
    (∫ x in Ω, dTdt x) = ∫ x in Ω, S x := by
  have hgrad1 : ∀ x, gradient (1 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
    intro x
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ (Function.const _ (1 : ℝ)) x) = 0
    rw [fderiv_const]
    simp
  have h := hT_eq 1 h1
  simp only [supgMassAdv_def, supgGradPar_def, supgMassFlux_def, l2Inner_def, l2VecInner_def,
    Pi.one_apply, hgrad1, inner_zero_left, inner_zero_right, mul_zero, add_zero, one_mul,
    zero_mul, integral_zero, sub_zero] at h
  exact h

/-- **Intended-domain 3D non-vacuity witness**: on the open Euclidean ball `B(0, 1) ⊂ ℝ^3`
equipped with `MeasureTheory.ballGaussGreenBundle3 0 1`, magnetic field `B(x) = e_0`,
conductivities `κ_∥ = 2`, `κ_⊥ = 1` (`κ_Δ = 1`), constant `τ = 1 / 4`, steady quadratic
temperature `T(x) = x_0^2 + x_1^2`, constant source `S(x) = -6`, auxiliary field
`ζ_h(x) = 2 x_0 - 1`, nontrivial $C^2$ bubble test space `V0 = span{1 - ‖x‖^2}` vanishing on
`∂B(0, 1)`, and nontrivial $C^1$ auxiliary test space `V = span{1, x_0}` containing
`s · ∇V0`, the Gauss--Green domain property, the strong PDE `IsStrongAnisotropicHeatSol`,
and the full SUPG mixed system `IsSUPGMixedSol` all hold simultaneously. -/
theorem exists_consistent_supg_ball3 :
    let D := MeasureTheory.ballGaussGreenBundle3 (0 : EuclideanSpace ℝ (Fin 3)) 1
    let Ω := D.interiorSet
    let κDelta : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let κPerp : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let τ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let S : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ (-6 : ℝ)
    let dTdt : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ (0 : ℝ)
    let T : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
    let ζh : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 2 * x 0 - 1
    let V0 : Submodule ℝ (EuclideanSpace ℝ (Fin 3) → ℝ) :=
      Submodule.span ℝ {fun x ↦ 1 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)}
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3) → ℝ) :=
      Submodule.span ℝ ({fun _ ↦ (1 : ℝ), fun x ↦ x 0} : Set (EuclideanSpace ℝ (Fin 3) → ℝ))
    V0 ≠ ⊥ ∧ V ≠ ⊥ ∧
      IsGaussGreenBoundaryDomain Ω D ∧
      IsStrongAnisotropicHeatSol Ω κDelta κPerp B S dTdt T ∧
      IsSUPGMixedSol D V0 V κPerp (upwindVelocity κDelta B) τ S dTdt T ζh := by
  intro D Ω κDelta κPerp B τ S dTdt T ζh V0 V
  have hΩ_eq : Ω = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ballGaussGreenBundle3_interiorSet _ _
  have hD : IsGaussGreenBoundaryDomain Ω D := by
    rw [hΩ_eq]
    exact MeasureTheory.isGaussGreenBoundaryDomain_ball3 (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one
  have hb : ∀ x, unitMagneticField B x = EuclideanSpace.single 0 1 := by
    intro x
    have hnorm : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
    rw [unitMagneticField_apply]
    change ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖⁻¹ •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = EuclideanSpace.single 0 1
    rw [hnorm, inv_one, one_smul]
  have hs : ∀ x, upwindVelocity κDelta B x = EuclideanSpace.single 0 1 := by
    intro x
    rw [upwindVelocity_apply, hb x]
    simp [κDelta]
  have hgradT : ∀ x, gradient T x =
      (2 * x 0) • EuclideanSpace.single 0 1 + (2 * x 1) • EuclideanSpace.single 1 1 := by
    intro x
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2)
        ((2 * x 0) • p0) x := by
      have h := (p0.hasFDerivAt (x := x)).pow 2
      simpa [p0, pow_one, mul_comm, mul_left_comm, mul_assoc] using h
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 ^ 2)
        ((2 * x 1) • p1) x := by
      have h := (p1.hasFDerivAt (x := x)).pow 2
      simpa [p1, pow_one, mul_comm, mul_left_comm, mul_assoc] using h
    have hfd := (hd0.add hd1).fderiv
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
    ext v
    rw [toDual_gradient]
    change fderiv ℝ ((fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2) +
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 ^ 2)) x v = _
    rw [hfd]
    simp [p0, p1, PiLp.inner_apply, PiLp.single_apply]
  have hsgradT : ∀ x, ⟪upwindVelocity κDelta B x, gradient T x⟫_ℝ = 2 * x 0 := by
    intro x
    rw [hs x, hgradT x]
    simp [PiLp.inner_apply, PiLp.single_apply]
  have hflux : ∀ x, anisotropicHeatFlux κDelta κPerp B T x =
      (4 * x 0) • EuclideanSpace.single 0 1 + (2 * x 1) • EuclideanSpace.single 1 1 := by
    intro x
    rw [anisotropicHeatFlux_apply, hb x, hgradT x]
    ext i
    rcases i with ⟨_ | _ | _ | _, hi⟩
    · simp [κDelta, κPerp, PiLp.inner_apply, PiLp.single_apply]; ring
    · simp [κDelta, κPerp, PiLp.inner_apply, PiLp.single_apply]
    · simp [κDelta, κPerp, PiLp.inner_apply, PiLp.single_apply]
    · omega
  have hdiv_flux : ∀ x, fderivDivergence (anisotropicHeatFlux κDelta κPerp B T) x = 6 := by
    intro x
    have hflux_fn : anisotropicHeatFlux κDelta κPerp B T = fun y ↦
        (4 * y 0) • EuclideanSpace.single 0 1 + (2 * y 1) • EuclideanSpace.single 1 1 :=
      funext hflux
    rw [hflux_fn, fderivDivergence_apply, Fin.sum_univ_three]
    have h0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ((4 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (2 * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0) x
        (EuclideanSpace.single 0 1) = 4 := by
      let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
      have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ((4 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (2 * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0) =
          fun y ↦ 4 * p0 y := by
        ext y; simp [p0]
      rw [heq, (p0.hasFDerivAt.const_mul 4).fderiv]
      simp [p0]
    have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ((4 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (2 * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1) x
        (EuclideanSpace.single 1 1) = 2 := by
      let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
      have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ((4 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (2 * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1) =
          fun y ↦ 2 * p1 y := by
        ext y; simp [p1]
      rw [heq, (p1.hasFDerivAt.const_mul 2).fderiv]
      simp [p1]
    have h2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ((4 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (2 * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2) x
        (EuclideanSpace.single 2 1) = 0 := by
      have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ((4 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (2 * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2) =
          Function.const _ (0 : ℝ) := by
        ext y; simp
      rw [heq, fderiv_const]
      simp
    rw [h0, h1, h2]
    norm_num
  have hsol : IsStrongAnisotropicHeatSol Ω κDelta κPerp B S dTdt T := by
    rw [isStrongAnisotropicHeatSol_iff]
    intro x _
    rw [hdiv_flux x]
    norm_num [dTdt, S]
  have hs_cd : ContDiff ℝ 1 (upwindVelocity κDelta B) := by
    have heq : upwindVelocity κDelta B = fun _ ↦ EuclideanSpace.single 0 1 := funext hs
    rw [heq]; exact contDiff_const
  have hτ_cd : ContDiff ℝ 1 τ := contDiff_const
  have hT_cd : ContDiff ℝ 2 T := by
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
    exact (p0.contDiff.pow 2).add (p1.contDiff.pow 2)
  have hV_cd : ∀ η ∈ V, ContDiff ℝ 1 η := by
    intro η hη
    rw [Submodule.mem_span_pair] at hη
    rcases hη with ⟨a, b, rfl⟩
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    exact (contDiff_const.smul contDiff_const).add (contDiff_const.smul p0.contDiff)
  have haux : IsSUPGMixedAuxEq D V (upwindVelocity κDelta B) τ T ζh := by
    intro η hη
    have hη_cd : ContDiff ℝ 1 η := hV_cd η hη
    have hD_set : D.interiorSet = Ω := rfl
    rw [hD_set]
    have hsub := supgGradPar_sub_boundary_eq hD
      (hΩ_eq ▸ Metric.isBounded_ball) hs_cd hτ_cd hT_cd hη_cd
    have hdiv_sT : ∀ x,
        fderivDivergence (fun y ↦ ⟪upwindVelocity κDelta B y, gradient T y⟫_ℝ •
          upwindVelocity κDelta B y) x = 2 := by
      intro x
      have heq : (fun y ↦ ⟪upwindVelocity κDelta B y, gradient T y⟫_ℝ •
          upwindVelocity κDelta B y) =
          fun y ↦ (2 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
        ext y; rw [hsgradT y, hs y]
      rw [heq, fderivDivergence_apply, Fin.sum_univ_three]
      have hc0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ((2 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) x
          (EuclideanSpace.single 0 1) = 2 := by
        let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
        have hp : (fun y : EuclideanSpace ℝ (Fin 3) ↦
            ((2 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0) =
            fun y ↦ 2 * p0 y := by ext y; simp [p0]
        rw [hp, (p0.hasFDerivAt.const_mul 2).fderiv]; simp [p0]
      have hc1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ((2 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1) x
          (EuclideanSpace.single 1 1) = 0 := by
        have hp : (fun y : EuclideanSpace ℝ (Fin 3) ↦
            ((2 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1) =
            Function.const _ (0 : ℝ) := by ext y; simp
        rw [hp, fderiv_const]; simp
      have hc2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ((2 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2) x
          (EuclideanSpace.single 2 1) = 0 := by
        have hp : (fun y : EuclideanSpace ℝ (Fin 3) ↦
            ((2 * y 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2) =
            Function.const _ (0 : ℝ) := by ext y; simp
        rw [hp, fderiv_const]; simp
      rw [hc0, hc1, hc2]
      norm_num
    have hgrad_τζh : ∀ x,
        gradient (fun y ↦ τ y * ζh y) x = (1 / 2 : ℝ) • EuclideanSpace.single 0 1 := by
      intro x
      let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
      have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 4 : ℝ) * (2 * y 0 - 1))
          ((1 / 2 : ℝ) • p0) x := by
        have h := ((p0.hasFDerivAt.const_mul 2).sub (hasFDerivAt_const (1 : ℝ) x)).const_mul
          (1 / 4 : ℝ)
        exact h.congr_fderiv (by ext v; simp; ring)
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
      ext v
      rw [toDual_gradient]
      change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 4 : ℝ) * (2 * y 0 - 1)) x v = _
      rw [hd.fderiv]
      simp [p0, PiLp.inner_apply, PiLp.single_apply]
    have h_mf_eq :
        supgMassFlux Ω (upwindVelocity κDelta B) τ η ζh =
          l2Inner Ω η (fun x ↦ 2 * x 0 - (1 / 4 : ℝ) * 2) := by
      rw [supgMassFlux_def, l2Inner_def, l2Inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hgrad_τζh x, hs x]
      simp only [ζh, inner_smul_right, PiLp.inner_apply, PiLp.single_apply,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, one_ne_zero]
      ring
    have h_rhs_eq :
        l2Inner Ω η
          (fun x ↦ ⟪upwindVelocity κDelta B x, gradient T x⟫_ℝ -
            τ x * fderivDivergence (fun y ↦ ⟪upwindVelocity κDelta B y, gradient T y⟫_ℝ •
              upwindVelocity κDelta B y) x) =
          l2Inner Ω η (fun x ↦ 2 * x 0 - (1 / 4 : ℝ) * 2) := by
      rw [l2Inner_def, l2Inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hsgradT x, hdiv_sT x]
    rw [h_mf_eq, ← h_rhs_eq, ← hsub]
    ring
  let ψ0 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 1 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
  have hψ0_cd : ContDiff ℝ 2 ψ0 := by
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
    exact contDiff_const.sub (((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).add (p2.contDiff.pow 2))
  have hV0_ne : V0 ≠ ⊥ := by
    intro hbot
    have hmem : ψ0 ∈ V0 := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    norm_num [ψ0] at h0
  have hV_ne : V ≠ ⊥ := by
    intro hbot
    have hmem : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) ∈ V :=
      Submodule.subset_span (Set.mem_insert _ _)
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    norm_num at h0
  have hV0_diff : ∀ γ ∈ V0, ContDiff ℝ 2 γ := by
    intro γ hγ
    rw [Submodule.mem_span_singleton] at hγ
    rcases hγ with ⟨c, rfl⟩
    exact contDiff_const.smul hψ0_cd
  have hV0_bdy : ∀ γ ∈ V0, ∀ x ∈ frontier Ω, γ x = 0 := by
    intro γ hγ x hx
    rw [Submodule.mem_span_singleton] at hγ
    rcases hγ with ⟨c, rfl⟩
    have hx_sph : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [hΩ_eq, frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero] at hx
      exact hx
    rw [mem_sphere_zero_iff_norm] at hx_sph
    have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hx_sph, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    simp [hnorm_sq]
  have hgradψ0 : ∀ x, ⟪upwindVelocity κDelta B x, gradient ψ0 x⟫_ℝ = -2 * x 0 := by
    intro x
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
    let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
    have hd0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0 ^ 2) ((2 * x 0) • p0) x := by
      have h := (p0.hasFDerivAt (x := x)).pow 2
      simpa [p0, pow_one, mul_comm, mul_left_comm, mul_assoc] using h
    have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1 ^ 2) ((2 * x 1) • p1) x := by
      have h := (p1.hasFDerivAt (x := x)).pow 2
      simpa [p1, pow_one, mul_comm, mul_left_comm, mul_assoc] using h
    have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 ^ 2) ((2 * x 2) • p2) x := by
      have h := (p2.hasFDerivAt (x := x)).pow 2
      simpa [p2, pow_one, mul_comm, mul_left_comm, mul_assoc] using h
    have hfd : HasFDerivAt ψ0 (-(((2 * x 0) • p0 + (2 * x 1) • p1) + (2 * x 2) • p2)) x := by
      have hsub := (hasFDerivAt_const (1 : ℝ) x).sub ((hd0.add hd1).add hd2)
      rwa [zero_sub] at hsub
    have hgrad_val : gradient ψ0 x =
        -((2 * x 0) • EuclideanSpace.single 0 1 + (2 * x 1) • EuclideanSpace.single 1 1 +
          (2 * x 2) • EuclideanSpace.single 2 1) := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
      ext v
      rw [toDual_gradient]
      change fderiv ℝ ψ0 x v = _
      rw [hfd.fderiv]
      simp [p0, p1, p2, PiLp.inner_apply, PiLp.single_apply]
    rw [hs x, hgrad_val]
    simp [PiLp.inner_apply, PiLp.single_apply]
  have hV0_grad : ∀ γ ∈ V0, (fun x ↦ ⟪upwindVelocity κDelta B x, gradient γ x⟫_ℝ) ∈ V := by
    intro γ hγ
    rw [Submodule.mem_span_singleton] at hγ
    rcases hγ with ⟨c, rfl⟩
    have hgrad_c : ∀ x, gradient (c • ψ0) x = c • gradient ψ0 x := by
      intro x
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
      rw [toDual_gradient, fderiv_const_smul (hψ0_cd.differentiable (by norm_num) x),
        map_smul, toDual_gradient]
    have heq : (fun x ↦ ⟪upwindVelocity κDelta B x, gradient (c • ψ0) x⟫_ℝ) =
        (-2 * c) • (fun x ↦ x 0) := by
      ext x
      rw [hgrad_c x, inner_smul_right, hgradψ0 x]
      simp [Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.smul_mem V (-2 * c) (Submodule.subset_span (by simp))
  have htemp := isSUPGMixedTempEq_of_strongSol hD (hΩ_eq ▸ Metric.isOpen_ball.measurableSet)
    (hΩ_eq ▸ Metric.isBounded_ball) hV0_diff hV0_bdy hV0_grad (fun _ ↦ zero_le_one) hs_cd hτ_cd
    contDiff_const hT_cd continuous_const continuous_const hsol haux
  exact ⟨hV0_ne, hV_ne, hD, hsol, htemp, haux⟩

end RemarksAndWitness

end Papers.arxiv_2412_12396
