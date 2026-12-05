module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixin Zhang, "Local convergence of
   simultaneous min-max algorithms to differential equilibrium on Riemannian manifold",
   arXiv:2405.13392 (v1), https://arxiv.org/abs/2405.13392v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13392.ChartDSE

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Riemannian Implicit Function Theorem and Local Minimax Ridge

Formalizes Appendix C (`thm:imp`) and the local minimax ridge theorem of Section 2.1 of
`arXiv:2405.13392v1`:

* `riemannianImplicitFunction`: Implicit Function Theorem for a `C¹` parameterized vector field
  `ξ(x, y) ∈ T_y M₂` on a product `M₁ × M₂` of boundaryless finite-dimensional Riemannian
  manifolds (`Appendix C`, `Theorem C.1`).
* `contMDiffOn_gradY`: Local `C¹` regularity of the partial Riemannian gradient `gradY I₂ f` for a
  `C²` function `f : M₁ × M₂ → ℝ`.
* `localStrictMinimax_of_isDSE`, `localMinimax_of_isDSE`, `localMinimax_of_isDNE`: Every
  Differential Stackelberg Equilibrium (and hence every Differential Nash Equilibrium) of a `C²`
  function on `M₁ × M₂` is a local minimax point realized on a unique `C¹` ridge `y = h(x)` over
  a product neighborhood `U₁ × U₂` (`Section 2.1`).

## Source correspondence

* Appendix C (`thm:imp`), Section 2.1 (local minimax characterization and ridge near a DSE).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set
open Optimization.RiemannianNewton Riemannian.Tensor TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2405_13392

/-! ### 1. Riemannian Implicit Function Theorem (`Appendix C`, Theorem C.1) -/

section ImplicitFunction

private lemma isInvertible_neg {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : V →L[ℝ] W} (hL : L.IsInvertible) : (-L).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse (g := -L.inverse)
    (by ext v; simp [hL.self_apply_inverse]) (by ext v; simp [hL.inverse_apply_self])

private lemma isOpen_extChartAt_preimage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x₀ : M)
    {B : Set E} (hB : IsOpen B) :
    IsOpen ((extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' B) :=
  (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) hB

/-- **Implicit Function Theorem on a Product Riemannian Manifold** (`Appendix C`, Theorem C.1):
given a `C¹` parameterized vector field `ξ(x, y) ∈ T_y M₂` on an open subset `E ⊆ M₁ × M₂`
with `ξ(x₀, y₀) = 0` and invertible covariant derivative
`∇_y ξ(x₀, y₀) : T_{y₀} M₂ →L[ℝ] T_{y₀} M₂`,
there exist open neighborhoods `U₁ ×ˢ U₂ ⊆ E` and `W₁ ⊆ U₁` of `(x₀, y₀)` and `x₀` and a unique
`C¹` map `h : M₁ → M₂` solving `ξ(x, h(x)) = 0` on `W₁ ×ˢ U₂`, with tangent map
`D_x h(x₀) = -(∇_y ξ(x₀, y₀))⁻¹ ∘ D_x ξ(x₀, y₀)`. -/
theorem riemannianImplicitFunction
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {ξ : M₁ → (y : M₂) → TangentSpace I₂ y} {E : Set (M₁ × M₂)} {x₀ : M₁} {y₀ : M₂}
    (hE : IsOpen E)
    (hξ : ContMDiffOn (I₁.prod I₂) I₂.tangent 1
      (fun p : M₁ × M₂ ↦ TotalSpace.mk' E₂ p.2 (ξ p.1 p.2)) E)
    (hxy : (x₀, y₀) ∈ E) (hzero : ξ x₀ y₀ = 0)
    (hinv : (leviCivitaConnection I₂ M₂ (ξ x₀) y₀).IsInvertible) :
    ∃ (U₁ : Set M₁) (U₂ : Set M₂) (W₁ : Set M₁) (h : M₁ → M₂),
      IsOpen U₁ ∧ IsOpen U₂ ∧ IsOpen W₁ ∧ x₀ ∈ W₁ ∧ W₁ ⊆ U₁ ∧ U₁ ×ˢ U₂ ⊆ E ∧ y₀ ∈ U₂ ∧
        h x₀ = y₀ ∧ ContMDiffOn I₁ I₂ 1 h W₁ ∧
        (∀ x ∈ W₁, h x ∈ U₂ ∧ ξ x (h x) = 0 ∧ (∀ y ∈ U₂, ξ x y = 0 → y = h x)) ∧
        (∀ δ : TangentSpace I₁ x₀,
          mfderiv I₁ I₂ h x₀ δ =
            -(leviCivitaConnection I₂ M₂ (ξ x₀) y₀).inverse
              (partialDerivX I₁ I₂ ξ x₀ y₀ δ)) := by
  let c₁ := extChartAt I₁ x₀
  let c₂ := extChartAt I₂ y₀
  let u₁₀ : E₁ := c₁ x₀
  let u₂₀ : E₂ := c₂ y₀
  let e₂ := trivializationAt E₂ (TangentSpace I₂) y₀
  have hy₀_base : y₀ ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
  let τ₂ : TangentSpace I₂ y₀ ≃L[ℝ] E₂ := e₂.continuousLinearEquivAt ℝ y₀ hy₀_base
  let ξbar : E₁ × E₂ → E₂ := fun p ↦ (e₂ ⟨c₂.symm p.2, ξ (c₁.symm p.1) (c₂.symm p.2)⟩).2
  have hc₁_inv : c₁.symm u₁₀ = x₀ := c₁.left_inv (mem_extChartAt_source x₀)
  have hc₂_inv : c₂.symm u₂₀ = y₀ := c₂.left_inv (mem_extChartAt_source y₀)
  have hξbar_zero : ξbar (u₁₀, u₂₀) = 0 := by
    dsimp only [ξbar]
    rw [hc₁_inv, hc₂_inv, hzero, e₂.apply_eq_prod_continuousLinearEquivAt ℝ y₀ hy₀_base 0, map_zero]
  let σ_sec : M₁ × M₂ → TotalSpace E₂ (TangentSpace I₂) := fun p ↦ TotalSpace.mk' E₂ p.2 (ξ p.1 p.2)
  have hσ₀ : ContMDiffAt (I₁.prod I₂) I₂.tangent 1 σ_sec (x₀, y₀) :=
    hξ.contMDiffAt (hE.mem_nhds hxy)
  have he₀ : σ_sec (x₀, y₀) ∈ e₂.source := e₂.mem_source.mpr hy₀_base
  have hξ_snd : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ, E₂) 1
      (fun p : M₁ × M₂ ↦ (e₂ ⟨p.2, ξ p.1 p.2⟩).2) (x₀, y₀) :=
    ((e₂.contMDiffAt_iff (IM := I₁.prod I₂) (f := σ_sec) he₀).mp hσ₀).2
  have hξbar_cd : ContDiffAt ℝ 1 ξbar (u₁₀, u₂₀) := by
    have he := hξ_snd.contDiffAt_comp_extChartAt_symm
    rw [extChartAt_prod] at he
    have hcomp : (fun p : M₁ × M₂ ↦ (e₂ ⟨p.2, ξ p.1 p.2⟩).2) ∘
        ((extChartAt I₁ x₀).prod (extChartAt I₂ y₀)).symm = ξbar := rfl
    simpa only [hcomp, PartialEquiv.prod_coe] using he
  have hξbar_diff : DifferentiableAt ℝ ξbar (u₁₀, u₂₀) := hξbar_cd.differentiableAt one_ne_zero
  let D₂ : TangentSpace I₂ y₀ →L[ℝ] TangentSpace I₂ y₀ := leviCivitaConnection I₂ M₂ (ξ x₀) y₀
  let L₂ : E₂ →L[ℝ] E₂ := fderiv ℝ ξbar (u₁₀, u₂₀) ∘L .inr ℝ E₁ E₂
  have hL₂_eq : L₂ = τ₂.toContinuousLinearMap ∘L D₂ ∘L τ₂.symm.toContinuousLinearMap := by
    let g₂ : M₂ → E₂ := fun y ↦ (e₂ ⟨y, ξ x₀ y⟩).2
    have hg₂_diff : MDifferentiableAt I₂ 𝓘(ℝ, E₂) g₂ y₀ :=
      (hξ_snd.comp y₀ (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
    have hξx₀_diff : MDiffAt (T% (ξ x₀)) y₀ :=
      (hσ₀.comp y₀ (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
    have heq_sec : (fun y ↦ e₂.symm y (g₂ y)) =ᶠ[𝓝 y₀] ξ x₀ := by
      filter_upwards [e₂.open_baseSet.mem_nhds hy₀_base] with y hy
      exact e₂.symm_apply_apply_mk hy (ξ x₀ y)
    have hsymm_diff : MDiffAt (T% (fun y ↦ e₂.symm y (g₂ y))) y₀ :=
      hξx₀_diff.congr_of_eventuallyEq (heq_sec.mono fun y hy ↦ by simp only [hy])
    have hcov : IsCovariantDerivativeOn E₂ (leviCivitaConnection I₂ M₂) e₂.baseSet :=
      (leviCivitaConnection I₂ M₂).isCovariantDerivativeOnUniv.mono (Set.subset_univ _)
    have hcongr := (leviCivitaConnection I₂ M₂).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hsymm_diff hξx₀_diff Filter.univ_mem heq_sec
    have hg₂_zero : g₂ y₀ = 0 := by
      dsimp only [g₂]
      rw [hzero, e₂.apply_eq_prod_continuousLinearEquivAt ℝ y₀ hy₀_base 0, map_zero]
    have hτ_symm (w : E₂) : e₂.symm y₀ w = τ₂.symm w := by
      rw [← e₂.symmL_apply (R := ℝ) hy₀_base w,
        ← Bundle.Trivialization.symm_continuousLinearEquivAt_eq' e₂ hy₀_base]
      rfl
    ext u
    have hcov_u := covariantDerivative_symm_comp_apply_symm (Module.finBasis ℝ E₂)
      hcov hy₀_base hg₂_diff u
    rw [hcongr, hg₂_zero, map_zero, zero_apply, add_zero] at hcov_u
    have hmv : mvfderiv I₂ g₂ y₀ (e₂.symm y₀ u) = fderiv ℝ (g₂ ∘ c₂.symm) u₂₀ u := by
      rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
      exact congrArg (fderiv ℝ (g₂ ∘ c₂.symm) u₂₀)
        (by rw [TangentBundle.trivializationAt_symm_apply_self y₀ u])
    have hslice : g₂ ∘ c₂.symm = fun u₂ ↦ ξbar (u₁₀, u₂) := by
      ext u₂; simp only [Function.comp_apply, g₂, ξbar, hc₁_inv]
    have hderiv_inr : HasFDerivAt (fun u₂ ↦ ξbar (u₁₀, u₂)) L₂ u₂₀ :=
      HasFDerivAt.comp u₂₀ hξbar_diff.hasFDerivAt (hasFDerivAt_prodMk_right u₁₀ u₂₀)
    have hcov_τ : τ₂ (D₂ (τ₂.symm u)) = mvfderiv I₂ g₂ y₀ (e₂.symm y₀ u) := by
      have h1 := congrArg τ₂ hcov_u; dsimp only [D₂]
      rw [← hτ_symm u, h1, hτ_symm, τ₂.apply_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hcov_τ, hmv, hslice, hderiv_inr.fderiv]
  have hL₂_inv : L₂.IsInvertible := by
    rw [hL₂_eq]
    exact ContinuousLinearMap.isInvertible_equiv_comp.mpr
      (ContinuousLinearMap.isInvertible_comp_equiv.mpr hinv)
  let L₁ : E₁ →L[ℝ] E₂ := fderiv ℝ ξbar (u₁₀, u₂₀) ∘L .inl ℝ E₁ E₂
  have hL₁_eq : ∀ δ : TangentSpace I₁ x₀,
      L₁ (tangentSpaceCastModel I₁ x₀ δ) = τ₂ (partialDerivX I₁ I₂ ξ x₀ y₀ δ) := fun δ ↦ by
    let g₁ : M₁ → E₂ := fun x ↦ (e₂ ⟨y₀, ξ x y₀⟩).2
    have hg₁_eq : g₁ = fun x ↦ τ₂ (ξ x y₀) := funext fun x ↦
      congrArg Prod.snd (e₂.apply_eq_prod_continuousLinearEquivAt ℝ y₀ hy₀_base (ξ x y₀))
    have hξy₀_diff : MDifferentiableAt I₁ 𝓘(ℝ, TangentSpace I₂ y₀) (fun x ↦ ξ x y₀) x₀ := by
      have hg₁_diff : MDifferentiableAt I₁ 𝓘(ℝ, E₂) g₁ x₀ :=
        (hξ_snd.comp x₀ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt one_ne_zero
      rw [show (fun x ↦ ξ x y₀) = fun x ↦ τ₂.symm (g₁ x) by
        ext x; rw [hg₁_eq, ContinuousLinearEquiv.symm_apply_apply]]
      exact τ₂.symm.toContinuousLinearMap.mdifferentiableAt.comp x₀ hg₁_diff
    have hmv₁ : mvfderiv I₁ g₁ x₀ δ = τ₂ (partialDerivX I₁ I₂ ξ x₀ y₀ δ) := by
      rw [partialDerivX_def, hg₁_eq]
      exact ContinuousLinearMap.mvfderiv_comp_apply τ₂.toContinuousLinearMap hξy₀_diff δ
    have hmv₂ : mvfderiv I₁ g₁ x₀ δ =
        fderiv ℝ (g₁ ∘ c₁.symm) u₁₀ (tangentSpaceCastModel I₁ x₀ δ) := by
      rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]; rfl
    have hslice : g₁ ∘ c₁.symm = fun u₁ ↦ ξbar (u₁, u₂₀) := by
      ext u₁; dsimp only [Function.comp_apply, g₁, ξbar]; rw [hc₂_inv]
    have hderiv_inl : HasFDerivAt (fun u₁ ↦ ξbar (u₁, u₂₀)) L₁ u₁₀ := by
      change HasFDerivAt (fun u₁ ↦ ξbar (u₁, u₂₀)) (fderiv ℝ ξbar (u₁₀, u₂₀) ∘L .inl ℝ E₁ E₂) u₁₀
      exact HasFDerivAt.comp u₁₀ hξbar_diff.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) u₁₀ u₂₀)
    rw [← hmv₁, hmv₂, hslice, hderiv_inl.fderiv]
  let ψ : E₁ → E₂ := hξbar_cd.implicitFunction one_ne_zero hL₂_inv
  have hψ_self : ψ u₁₀ = u₂₀ := hξbar_cd.implicitFunction_apply_self one_ne_zero hL₂_inv
  have hψ_cd : ContDiffAt ℝ 1 ψ u₁₀ := hξbar_cd.contDiffAt_implicitFunction one_ne_zero hL₂_inv
  have hψ_strict : HasStrictFDerivAt ψ (-L₂.inverse ∘L L₁) u₁₀ :=
    hξbar_cd.hasStrictFDerivAt_implicitFunction one_ne_zero hL₂_inv
  have hψ_uniq : ∀ᶠ p : E₁ × E₂ in 𝓝 (u₁₀, u₂₀), ξbar p = 0 ↔ ψ p.1 = p.2 := by
    simpa only [hξbar_zero] using
      hξbar_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hL₂_inv
  obtain ⟨V₁, hV₁_open, hu₁V₁, hψ_on⟩ := hψ_cd.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hψ_on
  have hE_nhds : (fun p : E₁ × E₂ ↦ (c₁.symm p.1, c₂.symm p.2)) ⁻¹'
      (E ∩ (c₁.source ×ˢ (c₂.source ∩ e₂.baseSet))) ∈ 𝓝 (u₁₀, u₂₀) := by
    refine ((continuousAt_extChartAt_symm x₀).prodMap
      (continuousAt_extChartAt_symm y₀)).preimage_mem_nhds ((hE.inter
        ((isOpen_extChartAt_source x₀).prod
          ((isOpen_extChartAt_source y₀).inter e₂.open_baseSet))).mem_nhds ?_)
    dsimp only [Prod.map]; rw [hc₁_inv, hc₂_inv]
    exact ⟨hxy, mem_extChartAt_source x₀, mem_extChartAt_source y₀, hy₀_base⟩
  have hB_nhds : {p : E₁ × E₂ | ξbar p = 0 ↔ ψ p.1 = p.2} ∩
      (fun p : E₁ × E₂ ↦ (c₁.symm p.1, c₂.symm p.2)) ⁻¹'
        (E ∩ (c₁.source ×ˢ (c₂.source ∩ e₂.baseSet))) ∩
      ((V₁ ∩ c₁.target) ×ˢ c₂.target) ∈ 𝓝 (u₁₀, u₂₀) :=
    inter_mem (inter_mem hψ_uniq hE_nhds)
      (prod_mem_nhds (inter_mem (hV₁_open.mem_nhds hu₁V₁)
        ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)))
        ((isOpen_extChartAt_target y₀).mem_nhds (mem_extChartAt_target y₀)))
  rw [mem_nhds_prod_iff] at hB_nhds
  rcases hB_nhds with ⟨A₁, hA₁_nhds, A₂, hA₂_nhds, hA_sub⟩
  rcases _root_.mem_nhds_iff.mp hA₁_nhds with ⟨B₁, hB₁A₁, hB₁_open, hu₁B₁⟩
  rcases _root_.mem_nhds_iff.mp hA₂_nhds with ⟨B₂, hB₂A₂, hB₂_open, hu₂B₂⟩
  have hB_sub : ∀ p ∈ B₁ ×ˢ B₂,
      (ξbar p = 0 ↔ ψ p.1 = p.2) ∧ (c₁.symm p.1, c₂.symm p.2) ∈ E ∧
      c₁.symm p.1 ∈ c₁.source ∧ c₂.symm p.2 ∈ c₂.source ∧ c₂.symm p.2 ∈ e₂.baseSet ∧
      p.1 ∈ V₁ ∧ p.1 ∈ c₁.target ∧ p.2 ∈ c₂.target :=
    fun p hp ↦ have hm := hA_sub (Set.prod_mono hB₁A₁ hB₂A₂ hp)
      ⟨hm.1.1, hm.1.2.1, hm.1.2.2.1, hm.1.2.2.2.1, hm.1.2.2.2.2, hm.2.1.1, hm.2.1.2, hm.2.2⟩
  have hD₁_nhds : B₁ ∩ ψ ⁻¹' B₂ ∈ 𝓝 u₁₀ := inter_mem (hB₁_open.mem_nhds hu₁B₁)
    (hψ_cd.continuousAt.preimage_mem_nhds (by rw [hψ_self]; exact hB₂_open.mem_nhds hu₂B₂))
  rcases _root_.mem_nhds_iff.mp hD₁_nhds with ⟨D₁, hD₁_sub, hD₁_open, hu₁D₁⟩
  let U₁ : Set M₁ := c₁.source ∩ c₁ ⁻¹' B₁
  let U₂ : Set M₂ := c₂.source ∩ c₂ ⁻¹' B₂
  let W₁ : Set M₁ := c₁.source ∩ c₁ ⁻¹' D₁
  let h : M₁ → M₂ := fun x ↦ c₂.symm (ψ (c₁ x))
  have hW₁_open : IsOpen W₁ := isOpen_extChartAt_preimage I₁ x₀ hD₁_open
  have hx₀W₁ : x₀ ∈ W₁ := ⟨mem_extChartAt_source x₀, hu₁D₁⟩
  have hh_self : h x₀ = y₀ := by simp only [h, show c₁ x₀ = u₁₀ from rfl, hψ_self, hc₂_inv]
  have hh_cd : ContMDiffOn I₁ I₂ 1 h W₁ := by
    have hc₁_on : ContMDiffOn I₁ 𝓘(ℝ, E₁) 1 c₁ W₁ := (contMDiffOn_extChartAt (I := I₁)
      (x := x₀)).mono fun x hx ↦ by simpa only [← extChartAt_source (I := I₁)] using hx.1
    have hψ_on' : ContMDiffOn 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) 1 ψ D₁ := (hψ_on.mono fun u₁ hu₁ ↦
      (hB_sub (u₁, u₂₀) ⟨(hD₁_sub hu₁).1, hu₂B₂⟩).2.2.2.2.2.1).contMDiffOn
    have hc₂_on : ContMDiffOn 𝓘(ℝ, E₂) I₂ 1 c₂.symm B₂ := (contMDiffOn_extChartAt_symm (I := I₂)
      y₀).mono fun u₂ hu₂ ↦ (hB_sub (u₁₀, u₂) ⟨hu₁B₁, hu₂⟩).2.2.2.2.2.2.2
    exact hc₂_on.comp (hψ_on'.comp hc₁_on fun _ hx ↦ hx.2) fun _ hx ↦ (hD₁_sub hx.2).2
  have hh_sol : ∀ x ∈ W₁, h x ∈ U₂ ∧ ξ x (h x) = 0 ∧ (∀ y ∈ U₂, ξ x y = 0 → y = h x) := by
    intro x hx
    have hm := hB_sub (c₁ x, ψ (c₁ x)) ⟨(hD₁_sub hx.2).1, (hD₁_sub hx.2).2⟩
    have hc₂t : ψ (c₁ x) ∈ c₂.target := hm.2.2.2.2.2.2.2
    have hhx_U₂ : h x ∈ U₂ := ⟨c₂.map_target hc₂t, by
      change c₂ (c₂.symm (ψ (c₁ x))) ∈ B₂; rw [c₂.right_inv hc₂t]; exact (hD₁_sub hx.2).2⟩
    have hξ_hx : ξ x (h x) = 0 := by
      have hξbar_val : ξbar (c₁ x, ψ (c₁ x)) = 0 := hm.1.mpr rfl
      have hbase : h x ∈ e₂.baseSet := hm.2.2.2.2.1
      have hτ_val : (e₂.continuousLinearEquivAt ℝ (h x) hbase) (ξ x (h x)) = 0 := by
        have h1 := congrArg Prod.snd
          (e₂.apply_eq_prod_continuousLinearEquivAt ℝ (h x) hbase (ξ x (h x)))
        simpa only [ξbar, c₁.left_inv hx.1, h, h1] using hξbar_val
      exact (e₂.continuousLinearEquivAt ℝ (h x) hbase).map_eq_zero_iff.mp hτ_val
    refine ⟨hhx_U₂, hξ_hx, fun y hy hxy0 ↦ ?_⟩
    have hmy := hB_sub (c₁ x, c₂ y) ⟨(hD₁_sub hx.2).1, hy.2⟩
    have hy_base : y ∈ e₂.baseSet := by simpa only [c₂.left_inv hy.1] using hmy.2.2.2.2.1
    have hξbar_y : ξbar (c₁ x, c₂ y) = 0 := by
      dsimp only [ξbar]
      rw [c₁.left_inv hx.1, c₂.left_inv hy.1, hxy0,
        congrArg Prod.snd (e₂.apply_eq_prod_continuousLinearEquivAt ℝ y hy_base 0), map_zero]
    calc y = c₂.symm (c₂ y) := (c₂.left_inv hy.1).symm
      _ = h x := congrArg c₂.symm (hmy.1.mp hξbar_y).symm
  have hh_deriv : ∀ δ : TangentSpace I₁ x₀,
      mfderiv I₁ I₂ h x₀ δ = -(D₂.inverse (partialDerivX I₁ I₂ ξ x₀ y₀ δ)) := fun δ ↦ by
    have hh_mdiff : MDifferentiableAt I₁ I₂ h x₀ :=
      (hh_cd.contMDiffAt (hW₁_open.mem_nhds hx₀W₁)).mdifferentiableAt one_ne_zero
    have hwritten_ev : writtenInExtChartAt I₁ I₂ x₀ h =ᶠ[𝓝 u₁₀] ψ := by
      filter_upwards [hD₁_open.mem_nhds hu₁D₁] with u₁ hu₁
      have hm := hB_sub (u₁, ψ u₁) ⟨(hD₁_sub hu₁).1, (hD₁_sub hu₁).2⟩
      simp only [writtenInExtChartAt, Function.comp_apply, c₁, c₂, h, hh_self]
      rw [c₁.right_inv hm.2.2.2.2.2.2.1, c₂.right_inv hm.2.2.2.2.2.2.2]
    have hinv_eq : L₂.inverse =
        τ₂.toContinuousLinearMap ∘L D₂.inverse ∘L τ₂.symm.toContinuousLinearMap := by
      rw [hL₂_eq, ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv]
      rfl
    have hcast_rhs : tangentSpaceCastModel I₂ (h x₀) (mfderiv I₁ I₂ h x₀ δ) =
        τ₂ (-(D₂.inverse (partialDerivX I₁ I₂ ξ x₀ y₀ δ))) := by
      rw [hh_mdiff.tangentSpaceCastModel_mfderiv_apply δ, show extChartAt I₁ x₀ x₀ = u₁₀ from rfl,
        hwritten_ev.fderiv_eq, hψ_strict.hasFDerivAt.fderiv]
      simp only [ContinuousLinearMap.comp_apply, neg_apply, hL₁_eq, hinv_eq,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, map_neg]
    have hτ_cast : ∀ v : TangentSpace I₂ y₀, τ₂ v = tangentSpaceCastModel I₂ y₀ v := fun v ↦ by
      change e₂.continuousLinearEquivAt ℝ y₀ hy₀_base v = v
      rw [congrFun (e₂.coe_continuousLinearEquivAt_eq hy₀_base) v]
      exact TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self y₀ v
    have hcast_eq : ∀ (y₁ : M₂), y₁ = y₀ → ∀ (v₁ : TangentSpace I₂ y₁)
        (v₀ : TangentSpace I₂ y₀),
        tangentSpaceCastModel I₂ y₁ v₁ = tangentSpaceCastModel I₂ y₀ v₀ → v₁ = v₀ := by
      rintro y₁ rfl v₁ v₀ hv; exact (tangentSpaceCastModel I₂ _).injective hv
    exact hcast_eq (h x₀) hh_self _ _ (hcast_rhs.trans (hτ_cast _))
  refine ⟨U₁, U₂, W₁, h, isOpen_extChartAt_preimage I₁ x₀ hB₁_open,
    isOpen_extChartAt_preimage I₂ y₀ hB₂_open, hW₁_open, hx₀W₁,
    fun x hx ↦ ⟨hx.1, (hD₁_sub hx.2).1⟩, ?_, ⟨mem_extChartAt_source y₀, hu₂B₂⟩,
    hh_self, hh_cd, hh_sol, hh_deriv⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hm := (hB_sub (c₁ x, c₂ y) ⟨hx.2, hy.2⟩).2.1
  rwa [c₁.left_inv hx.1, c₂.left_inv hy.1] at hm

end ImplicitFunction

/-! ### 2. `C¹` Regularity of `gradY` and Second-Order Helpers -/

section Helpers

/-- For a `C²` function `f : M₁ × M₂ → ℝ`, the partial Riemannian gradient `gradY I₂ f` is `C¹` on
an open product neighborhood `V₁ ×ˢ V₂` of `(x₀, y₀)`. -/
theorem contMDiffOn_gradY
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f : M₁ × M₂ → ℝ} {x₀ : M₁} {y₀ : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x₀, y₀)) :
    ∃ (V₁ : Set M₁) (V₂ : Set M₂),
      IsOpen V₁ ∧ IsOpen V₂ ∧ x₀ ∈ V₁ ∧ y₀ ∈ V₂ ∧
        ContMDiffOn (I₁.prod I₂) I₂.tangent 1
          (fun p : M₁ × M₂ ↦ TotalSpace.mk' E₂ p.2 (gradY I₂ f p.1 p.2)) (V₁ ×ˢ V₂) := by
  let c₁ := extChartAt I₁ x₀
  let c₂ := extChartAt I₂ y₀
  let e₂ := trivializationAt E₂ (TangentSpace I₂) y₀
  let b₂ := Module.finBasis ℝ E₂
  let F := chartFun I₁ I₂ f x₀ y₀
  have hF : ContDiffAt ℝ 2 F (c₁ x₀, c₂ y₀) := contDiffAt_chartFun I₁ I₂ hf
  obtain ⟨O, hO_open, hO_mem, hF_on⟩ := hF.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hF_on
  have hO_nhds : O ∩ (c₁.target ×ˢ c₂.target) ∈ 𝓝 (c₁ x₀, c₂ y₀) :=
    inter_mem (hO_open.mem_nhds hO_mem)
      (prod_mem_nhds ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
        ((isOpen_extChartAt_target y₀).mem_nhds (mem_extChartAt_target y₀)))
  rw [mem_nhds_prod_iff] at hO_nhds
  rcases hO_nhds with ⟨S₁, hS₁_nhds, S₂, hS₂_nhds, hS_sub⟩
  rcases _root_.mem_nhds_iff.mp hS₁_nhds with ⟨A₁, hA₁S₁, hA₁_open, hu₁A₁⟩
  rcases _root_.mem_nhds_iff.mp hS₂_nhds with ⟨A₂, hA₂S₂, hA₂_open, hu₂A₂⟩
  have hA_sub : A₁ ×ˢ A₂ ⊆ O ∩ (c₁.target ×ˢ c₂.target) :=
    (Set.prod_mono hA₁S₁ hA₂S₂).trans hS_sub
  let V₁ : Set M₁ := c₁.source ∩ c₁ ⁻¹' A₁
  let V₂ : Set M₂ := c₂.source ∩ c₂ ⁻¹' A₂
  have hV₂_base : ∀ y ∈ V₂, y ∈ e₂.baseSet := fun y hy ↦ by
    simpa only [e₂, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I₂)]
      using hy.1
  have hV₂_chart : ∀ y ∈ V₂, y ∈ (chartAt H₂ y₀).source := fun y hy ↦ by
    simpa only [← extChartAt_source (I := I₂)] using hy.1
  have hmap : MapsTo (fun p : M₁ × M₂ ↦ TotalSpace.mk' E₂ p.2 (gradY I₂ f p.1 p.2))
      (V₁ ×ˢ V₂) e₂.source := fun p hp ↦ e₂.mem_source.mpr (hV₂_base p.2 hp.2)
  refine ⟨V₁, V₂, isOpen_extChartAt_preimage I₁ x₀ hA₁_open,
    isOpen_extChartAt_preimage I₂ y₀ hA₂_open,
    ⟨mem_extChartAt_source x₀, hu₁A₁⟩, ⟨mem_extChartAt_source y₀, hu₂A₂⟩,
    (e₂.contMDiffOn_iff hmap).mpr ⟨contMDiffOn_snd, ?_⟩⟩
  have hF_deriv_on : ContDiffOn ℝ 1 (fderiv ℝ F) (A₁ ×ˢ A₂) :=
    (hF_on.fderiv_of_isOpen hO_open (by norm_num)).mono (hA_sub.trans inter_subset_left)
  have hc₁_base : ContMDiffOn I₁ 𝓘(ℝ, E₁) 1 c₁ V₁ :=
    (contMDiffOn_extChartAt (I := I₁) (x := x₀)).mono fun x hx ↦ by
      simpa only [← extChartAt_source (I := I₁)] using hx.1
  have hc₂_base : ContMDiffOn I₂ 𝓘(ℝ, E₂) 1 c₂ V₂ :=
    (contMDiffOn_extChartAt (I := I₂) (x := y₀)).mono fun y hy ↦ by
      simpa only [← extChartAt_source (I := I₂)] using hy.1
  have hc_prod : ContMDiffOn (I₁.prod I₂) 𝓘(ℝ, E₁ × E₂) 1
      (fun p : M₁ × M₂ ↦ (c₁ p.1, c₂ p.2)) (V₁ ×ˢ V₂) :=
    (hc₁_base.comp (contMDiffOn_fst (s := V₁ ×ˢ V₂)) fun _ hp ↦ hp.1).prodMk_space
      (hc₂_base.comp (contMDiffOn_snd (s := V₁ ×ˢ V₂)) fun _ hp ↦ hp.2)
  have hderiv_on (k : Fin (Module.finrank ℝ E₂)) : ContMDiffOn (I₁.prod I₂) 𝓘(ℝ) 1
      (fun p : M₁ × M₂ ↦ fderiv ℝ F (c₁ p.1, c₂ p.2) (0, b₂ k)) (V₁ ×ˢ V₂) :=
    ((ContinuousLinearMap.apply ℝ ℝ (0, b₂ k)).contDiff.comp_contDiffOn
      hF_deriv_on).contMDiffOn.comp hc_prod fun p hp ↦ ⟨hp.1.2, hp.2.2⟩
  have hgram_on (j k : Fin (Module.finrank ℝ E₂)) : ContMDiffOn (I₁.prod I₂) 𝓘(ℝ) 1
      (fun p : M₁ × M₂ ↦ chartInvGramMatrix (I := I₂) y₀ p.2 j k) (V₁ ×ˢ V₂) := by
    have _ : IsManifold I₂ ((1 : ℕ∞ω) + 1) M₂ := by
      simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I₂ 2 M₂)
    exact (contMDiffOn_chartInvGramMatrix_entry (I := I₂) (n := 1) y₀ j k).comp
      contMDiffOn_snd fun p hp ↦ hV₂_base p.2 hp.2
  have hsum_on : ContMDiffOn (I₁.prod I₂) 𝓘(ℝ, E₂) 1
      (fun p : M₁ × M₂ ↦ ∑ j, (∑ k, chartInvGramMatrix (I := I₂) y₀ p.2 j k *
        fderiv ℝ F (c₁ p.1, c₂ p.2) (0, b₂ k)) • b₂ j) (V₁ ×ˢ V₂) :=
    contMDiffOn_finsetSum fun j _ ↦ ContMDiffOn.smul
      (contMDiffOn_finsetSum fun k _ ↦ (hgram_on j k).mul (hderiv_on k)) contMDiffOn_const
  refine hsum_on.congr fun ⟨x, y⟩ hp ↦ ?_
  have hF_diff : DifferentiableAt ℝ F (c₁ x, c₂ y) :=
    (hF_on.differentiableOn (by norm_num)).differentiableAt
      (hO_open.mem_nhds (hA_sub (Set.mk_mem_prod hp.1.2 hp.2.2)).1)
  have hslice_diff : MDifferentiableAt I₂ 𝓘(ℝ) (fun z ↦ f (x, z)) y := by
    have hF_y := hF_diff.comp (c₂ y) (differentiableAt_const (c₁ x) |>.prodMk differentiableAt_id)
    have hc₂_diff : MDifferentiableAt I₂ 𝓘(ℝ, E₂) c₂ y :=
      ((contMDiffOn_extChartAt (I := I₂) (x := y₀)).contMDiffAt
        ((chartAt H₂ y₀).open_source.mem_nhds (hV₂_chart y hp.2))).mdifferentiableAt one_ne_zero
    have heq_f : (fun z ↦ f (x, z)) =ᶠ[𝓝 y] fun z ↦ F (c₁ x, c₂ z) := by
      filter_upwards [(isOpen_extChartAt_source y₀).mem_nhds hp.2.1] with z hz
      dsimp only [F, chartFun_def, c₁, c₂]; rw [c₁.left_inv hp.1.1, c₂.left_inv hz]
    exact (hF_y.mdifferentiableAt.comp y hc₂_diff).congr_of_eventuallyEq heq_f
  have hcoeff_eq (k : Fin (Module.finrank ℝ E₂)) :
      mvfderiv I₂ (fun z ↦ f (x, z)) y (chartLocalFrame (I := I₂) y₀ k y) =
        fderiv ℝ F (c₁ x, c₂ y) (0, b₂ k) := by
    rw [mvfderiv_chartLocalFrame y₀ (hV₂_chart y hp.2) hslice_diff k]
    have hcomp : (fun z ↦ f (x, z)) ∘ c₂.symm = fun u₂ ↦ F (c₁ x, u₂) := by
      ext u₂; dsimp only [Function.comp_apply, F, chartFun_def, c₁, c₂]; rw [c₁.left_inv hp.1.1]
    have hhas : HasFDerivAt (fun u₂ ↦ F (c₁ x, u₂))
        ((fderiv ℝ F (c₁ x, c₂ y)).comp (.inr ℝ E₁ E₂)) (c₂ y) :=
      HasFDerivAt.comp (c₂ y) hF_diff.hasFDerivAt (hasFDerivAt_prodMk_right (c₁ x) (c₂ y))
    rw [hcomp, hhas.fderiv]; rfl
  have hy_base : y ∈ e₂.baseSet := hV₂_base y hp.2
  rw [gradY_eq_sum_chartLocalFrame (I₂ := I₂) f x y₀ (hV₂_chart y hp.2),
    e₂.apply_eq_prod_continuousLinearEquivAt ℝ y hy_base]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  · simp only [Matrix.mulVec, dotProduct, hcoeff_eq]
  · rw [congrFun (e₂.coe_continuousLinearEquivAt_eq hy_base) _, chartLocalFrame_def]
    exact TauCeti.Manifold.continuousLinearMapAt_localFrame b₂ hy_base j

private lemma exists_pos_mul_norm_sq_le_of_posDef {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ v : V, v ≠ 0 → 0 < B v v) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ v : V, μ * ‖v‖ ^ 2 ≤ B v v := by
  by_cases hsub : Subsingleton V
  · exact ⟨1, zero_lt_one, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨v₀, hv₀S, hv₀_min⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (B.continuous.clm_apply continuous_id).continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using hv₀S
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hv₀_norm)
  refine ⟨B v₀ v₀, hB v₀ hv₀_ne, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · let w : V := (‖v‖⁻¹) • v
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hwS : w ∈ Metric.sphere (0 : V) 1 := by
      simp only [mem_sphere_zero_iff_norm, w, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hnorm_pos.ne'
    have hle : B v₀ v₀ ≤ (‖v‖⁻¹) ^ 2 * B v v := by
      have h : B v₀ v₀ ≤ B w w := hv₀_min hwS
      simp only [w, map_smul, smul_apply, smul_eq_mul] at h
      rwa [← mul_assoc, ← sq] at h
    have hmul := mul_le_mul_of_nonneg_right hle (sq_pos_of_pos hnorm_pos).le
    have hcancel : (‖v‖⁻¹) ^ 2 * B v v * ‖v‖ ^ 2 = B v v := by field_simp [hnorm_pos.ne']
    rwa [hcancel] at hmul

private lemma eventually_posDef_of_continuousAt {P V : Type*}
    [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Q : P → V →L[ℝ] V →L[ℝ] ℝ} {p₀ : P}
    (hQ_cont : ContinuousAt Q p₀) (hQ_pos : ∀ v : V, v ≠ 0 → 0 < Q p₀ v v) :
    ∀ᶠ p in 𝓝 p₀, ∀ v : V, v ≠ 0 → 0 < Q p v v := by
  obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_pos_mul_norm_sq_le_of_posDef hQ_pos
  have hball : Q ⁻¹' Metric.ball (Q p₀) (μ / 2) ∈ 𝓝 p₀ :=
    hQ_cont.preimage_mem_nhds (Metric.ball_mem_nhds (Q p₀) (half_pos hμ_pos))
  filter_upwards [hball] with p hp v hv
  have hp_norm : ‖Q p - Q p₀‖ < μ / 2 := by
    simpa only [dist_eq_norm] using Metric.mem_ball.mp hp
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdiff : ‖(Q p₀ - Q p) v v‖ ≤ ‖Q p - Q p₀‖ * ‖v‖ ^ 2 := by
    rw [← norm_sub_rev (Q p₀) (Q p)]
    calc ‖(Q p₀ - Q p) v v‖ ≤ ‖(Q p₀ - Q p) v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖Q p₀ - Q p‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) hnorm_pos.le
      _ = ‖Q p₀ - Q p‖ * ‖v‖ ^ 2 := by ring
  have hdiff' : Q p₀ v v - Q p v v ≤ ‖Q p - Q p₀‖ * ‖v‖ ^ 2 :=
    (Real.le_norm_self ((Q p₀ - Q p) v v)).trans hdiff
  have hp' := mul_lt_mul_of_pos_right hp_norm (sq_pos_of_pos hnorm_pos)
  have hμ_v := mul_lt_mul_of_pos_right (half_lt_self hμ_pos) (sq_pos_of_pos hnorm_pos)
  linarith [hμ_le v]

private lemma strictMin_on_convex_of_sndDeriv_pos {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (hS : Convex ℝ S) {a : V} (ha : a ∈ S)
    {g : V → ℝ} {g' : V → (V →L[ℝ] ℝ)} {G' : V → (V →L[ℝ] V →L[ℝ] ℝ)}
    (hg : ∀ x ∈ S, HasFDerivAt g (g' x) x) (hga : g' a = 0)
    (hg' : ∀ x ∈ S, HasFDerivAt g' (G' x) x)
    (hG'_pos : ∀ x ∈ S, ∀ v : V, v ≠ 0 → 0 < G' x v v)
    {x : V} (hx : x ∈ S) (hne : x ≠ a) : g a < g x := by
  let δ : V := x - a
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hne
  let σ : ℝ → V := AffineMap.lineMap a x
  have hσ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, σ t ∈ S := fun t ht ↦ hS.lineMap_mem ha hx ht
  let γ : ℝ → ℝ := fun t ↦ g (σ t)
  let γ' : ℝ → ℝ := fun t ↦ g' (σ t) δ
  have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := fun t ht ↦
    (hg (σ t) (hσ_mem t ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hγ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ' (G' (σ t) δ δ) t := fun t ht ↦
    (ContinuousLinearMap.apply ℝ ℝ δ).hasFDerivAt.comp_hasDerivAt t
      ((hg' (σ t) (hσ_mem t ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap)
  have hγ'_mono : StrictMonoOn γ' (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun t ht ↦ (hγ'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hγ'_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hG'_pos (σ t) (hσ_mem t (interior_subset ht)) δ hδ0)
  have hγ'0 : γ' 0 = 0 := by simp only [γ', σ, AffineMap.lineMap_apply_zero, hga, zero_apply]
  have hγ_mono : StrictMonoOn γ (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hγ_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 < t := (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht).1
        have hlt : γ' 0 < γ' t := hγ'_mono ⟨le_rfl, zero_le_one⟩ (interior_subset ht) ht0
        rwa [hγ'0] at hlt)
  simpa only [γ, σ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
    hγ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

private lemma strictMax_on_convex_of_sndDeriv_neg {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set V} (hS : Convex ℝ S) {a : V} (ha : a ∈ S)
    {g : V → ℝ} {g' : V → (V →L[ℝ] ℝ)} {G' : V → (V →L[ℝ] V →L[ℝ] ℝ)}
    (hg : ∀ x ∈ S, HasFDerivAt g (g' x) x) (hga : g' a = 0)
    (hg' : ∀ x ∈ S, HasFDerivAt g' (G' x) x)
    (hG'_neg : ∀ x ∈ S, ∀ v : V, v ≠ 0 → 0 < (-G' x) v v)
    {x : V} (hx : x ∈ S) (hne : x ≠ a) : g x < g a :=
  neg_lt_neg_iff.mp (strictMin_on_convex_of_sndDeriv_pos hS ha (g := -g) (g' := -g') (G' := -G')
    (fun y hy ↦ (hg y hy).neg) (by simp [hga]) (fun y hy ↦ (hg' y hy).neg) hG'_neg hx hne)

private lemma fderiv_fderiv_prodMk_left {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ × E₂ → ℝ} {O : Set (E₁ × E₂)} (hO_open : IsOpen O)
    {u₁₀ : E₁} {u₂₀ : E₂} (hO_mem : (u₁₀, u₂₀) ∈ O) (hF_on : ContDiffOn ℝ 2 F O)
    (δ₁ δ₂ : E₁) :
    fderiv ℝ (fderiv ℝ (fun u₁ ↦ F (u₁, u₂₀))) u₁₀ δ₁ δ₂ =
      fderiv ℝ (fderiv ℝ F) (u₁₀, u₂₀) (δ₁, 0) (δ₂, 0) := by
  have hev : fderiv ℝ (fun u₁' ↦ F (u₁', u₂₀)) =ᶠ[𝓝 u₁₀]
      fun u₁ ↦ (fderiv ℝ F (u₁, u₂₀)).comp (.inl ℝ E₁ E₂) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
      (hO_open.mem_nhds hO_mem)] with u₁ hu₁
    have hFu₁ := (hF_on.differentiableOn (by norm_num)).differentiableAt (hO_open.mem_nhds hu₁)
    exact (HasFDerivAt.comp u₁ hFu₁.hasFDerivAt (hasFDerivAt_prodMk_left u₁ u₂₀)).fderiv
  have hF'₀ := ((hF_on.fderiv_of_isOpen hO_open (by norm_num)).differentiableOn
    one_ne_zero).differentiableAt (hO_open.mem_nhds hO_mem)
  have hchain := ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip (.inl ℝ E₁ E₂)).hasFDerivAt.comp
    u₁₀ (hF'₀.hasFDerivAt.comp u₁₀ (hasFDerivAt_prodMk_left u₁₀ u₂₀))
  rw [hev.fderiv_eq]; exact congrArg (fun L : E₁ →L[ℝ] E₁ →L[ℝ] ℝ ↦ L δ₁ δ₂) hchain.fderiv

private lemma fderiv_fderiv_prodMk_right {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ × E₂ → ℝ} {O : Set (E₁ × E₂)} (hO_open : IsOpen O)
    {u₁₀ : E₁} {u₂₀ : E₂} (hO_mem : (u₁₀, u₂₀) ∈ O) (hF_on : ContDiffOn ℝ 2 F O)
    (v₁ v₂ : E₂) :
    fderiv ℝ (fderiv ℝ (fun u₂ ↦ F (u₁₀, u₂))) u₂₀ v₁ v₂ =
      fderiv ℝ (fderiv ℝ F) (u₁₀, u₂₀) (0, v₁) (0, v₂) := by
  have hev : fderiv ℝ (fun u₂' ↦ F (u₁₀, u₂')) =ᶠ[𝓝 u₂₀]
      fun u₂ ↦ (fderiv ℝ F (u₁₀, u₂)).comp (.inr ℝ E₁ E₂) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      (hO_open.mem_nhds hO_mem)] with u₂ hu₂
    have hFu₂ := (hF_on.differentiableOn (by norm_num)).differentiableAt (hO_open.mem_nhds hu₂)
    exact (HasFDerivAt.comp u₂ hFu₂.hasFDerivAt (hasFDerivAt_prodMk_right u₁₀ u₂)).fderiv
  have hF'₀ := ((hF_on.fderiv_of_isOpen hO_open (by norm_num)).differentiableOn
    one_ne_zero).differentiableAt (hO_open.mem_nhds hO_mem)
  have hchain := ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip (.inr ℝ E₁ E₂)).hasFDerivAt.comp
    u₂₀ (hF'₀.hasFDerivAt.comp u₂₀ (hasFDerivAt_prodMk_right u₁₀ u₂₀))
  rw [hev.fderiv_eq]; exact congrArg (fun L : E₂ →L[ℝ] E₂ →L[ℝ] ℝ ↦ L v₁ v₂) hchain.fderiv

end Helpers

/-! ### 3. Local Minimax Ridge Theorems (`Section 2.1`) -/

section LocalMinimax

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- **Strict Local Minimax Ridge Theorem** (`Section 2.1`): if `(x₀, y₀)` is a Differential
Stackelberg Equilibrium of a `C²` function `f : M₁ × M₂ → ℝ`, then there exist open neighborhoods
`U₁` of `x₀` and `U₂` of `y₀` and a unique `C¹` function `h : M₁ → M₂` (sending `U₁` into `U₂`
with `h x₀ = y₀`) such that `h x` is the unique strict maximizer of `f (x, ·)` on `U₂` (with
`gradY I₂ f x (h x) = 0`) and `x₀` is the unique strict minimizer of `x ↦ f (x, h x)` on `U₁`. -/
theorem localStrictMinimax_of_isDSE [I₁.Boundaryless] [I₂.Boundaryless]
    {f : M₁ × M₂ → ℝ} {x₀ : M₁} {y₀ : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x₀, y₀)) (hdse : IsDSE I₁ I₂ f x₀ y₀) :
    ∃ (U₁ : Set M₁) (U₂ : Set M₂) (h : M₁ → M₂),
      IsOpen U₁ ∧ IsOpen U₂ ∧ x₀ ∈ U₁ ∧ y₀ ∈ U₂ ∧ h x₀ = y₀ ∧
        ContMDiffOn I₁ I₂ 1 h U₁ ∧
        (∀ x ∈ U₁, h x ∈ U₂ ∧ gradY I₂ f x (h x) = 0 ∧
          (∀ y ∈ U₂, y ≠ h x → f (x, y) < f (x, h x))) ∧
        (∀ x ∈ U₁, x ≠ x₀ → f (x₀, y₀) < f (x, h x)) ∧
        (∀ h' : M₁ → M₂,
          (∀ x ∈ U₁, h' x ∈ U₂ ∧ ∀ y ∈ U₂, f (x, y) ≤ f (x, h' x)) →
            ∀ x ∈ U₁, h' x = h x) := by
  classical
  -- Step 1: Apply the Riemannian IFT to `gradY I₂ f` on a `C¹` open product neighborhood.
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hx₀V₁, hy₀V₂, hgrad_cd⟩ := contMDiffOn_gradY I₁ I₂ hf
  have hinv_neg : (leviCivitaConnection I₂ M₂ (gradY I₂ f x₀) y₀).IsInvertible := by
    have hconn : leviCivitaConnection I₂ M₂ (gradY I₂ f x₀) y₀ = -(-hessY I₂ f x₀ y₀) := by
      have h1 : gradY I₂ f x₀ = mgradient I₂ (fun y' ↦ f (x₀, y')) := by
        ext y'; exact gradY_def I₂ f x₀ y'
      rw [h1, ← mhessianOp_def, ← hessY_def, neg_neg]
    exact hconn ▸ isInvertible_neg hdse.neg_hessY_posDef.isInvertible
  obtain ⟨_, U₂_imp, W₁_imp, h, _, hU₂_imp_open, hW₁_imp_open, hx₀W₁,
    _, _, hy₀U₂, hh_self, hh_cd, hh_sol, -⟩ :=
    riemannianImplicitFunction I₁ I₂ (hV₁_open.prod hV₂_open) hgrad_cd
      ⟨hx₀V₁, hy₀V₂⟩ hdse.gradY_eq_zero hinv_neg
  -- Step 2: Set up `chartFun` and keep `-D²_{u₂u₂} F` positive definite near `(u₁₀, u₂₀)`.
  let c₁ := extChartAt I₁ x₀
  let c₂ := extChartAt I₂ y₀
  let u₁₀ : E₁ := c₁ x₀
  let u₂₀ : E₂ := c₂ y₀
  have hc₁_inv : c₁.symm u₁₀ = x₀ := c₁.left_inv (mem_extChartAt_source x₀)
  have hc₂_inv : c₂.symm u₂₀ = y₀ := c₂.left_inv (mem_extChartAt_source y₀)
  let F : E₁ × E₂ → ℝ := chartFun I₁ I₂ f x₀ y₀
  let F' : E₁ × E₂ → (E₁ × E₂ →L[ℝ] ℝ) := fderiv ℝ F
  let F'' : E₁ × E₂ → (E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] ℝ) := fderiv ℝ F'
  have hF : ContDiffAt ℝ 2 F (u₁₀, u₂₀) := contDiffAt_chartFun I₁ I₂ hf
  obtain ⟨O, hO_open, hO_mem, hF_on⟩ := hF.contDiffOn' le_rfl (by simp)
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hF_on
  have hF'_on : ContDiffOn ℝ 1 F' O := hF_on.fderiv_of_isOpen hO_open (by norm_num)
  have hF''_cont : ContinuousOn F'' O := hF'_on.continuousOn_fderiv_of_isOpen hO_open le_rfl
  let Q₂ : E₁ × E₂ → E₂ →L[ℝ] E₂ →L[ℝ] ℝ := fun p ↦
    -((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip (.inr ℝ E₁ E₂) ∘L F'' p ∘L .inr ℝ E₁ E₂)
  have hQ₂_cont : ContinuousAt Q₂ (u₁₀, u₂₀) := by
    let Φ : (E₁ × E₂ →L[ℝ] E₁ × E₂ →L[ℝ] ℝ) →L[ℝ] E₂ →L[ℝ] E₂ →L[ℝ] ℝ :=
      -(ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂ →L[ℝ] ℝ) (E₂ →L[ℝ] ℝ)
        ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip (.inr ℝ E₁ E₂)) ∘L
        (ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) (E₁ × E₂ →L[ℝ] ℝ)).flip (.inr ℝ E₁ E₂))
    exact Φ.continuous.continuousAt.comp (hF''_cont.continuousAt (hO_open.mem_nhds hO_mem))
  have hdse_chart : ChartDSE I₁ I₂ f x₀ y₀ := (isDSE_iff_chartDSE I₁ I₂ hf).mp hdse
  have hQ₂_pos₀ : ∀ v : E₂, v ≠ 0 → 0 < Q₂ (u₁₀, u₂₀) v v := by
    let b₂ := Module.finBasis ℝ E₂
    intro v hv
    let d : Fin (Module.finrank ℝ E₂) → ℝ := b₂.equivFun v
    have hd0 : d ≠ 0 := fun hz ↦ hv (b₂.equivFun.injective (by simpa only [d, map_zero] using hz))
    have hv_sum : v = ∑ j, d j • b₂ j := by
      simpa only [d, Basis.equivFun_symm_apply] using (b₂.equivFun.symm_apply_apply v).symm
    have hquad : Q₂ (u₁₀, u₂₀) v v = dotProduct d (chartNegHessYMatrix I₁ I₂ f x₀ y₀ *ᵥ d) := by
      conv_lhs => rw [hv_sum]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
        dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      have hQ_jk : Q₂ (u₁₀, u₂₀) (b₂ j₂) (b₂ j₁) = chartNegHessYMatrix I₁ I₂ f x₀ y₀ j₁ j₂ := by
        simp only [Q₂, F'', F', neg_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
          ContinuousLinearMap.inr_apply]
        rw [← fderiv_fderiv_prodMk_right hO_open hO_mem hF_on,
          ← chartNegHessYMatrix_apply I₁ I₂ f x₀ y₀ j₂ j₁]
        simpa only [star_trivial] using (chartNegHessYMatrix_isHermitian I₁ I₂ hf).apply j₁ j₂
      rw [hQ_jk]; ring
    rw [hquad]
    simpa only [star_trivial] using hdse_chart.negHessY_posDef.dotProduct_mulVec_pos hd0
  have hQ₂_ev := eventually_posDef_of_continuousAt hQ₂_cont hQ₂_pos₀
  -- Step 3: Build chart balls `B₂ = ball u₂₀ r₂` and `B₁ = ball u₁₀ r₁`, and define `ψ`.
  have hc₁_nhds : c₁.symm ⁻¹' W₁_imp ∈ 𝓝 u₁₀ := (continuousAt_extChartAt_symm x₀).preimage_mem_nhds
    (by rw [hc₁_inv]; exact hW₁_imp_open.mem_nhds hx₀W₁)
  have hc₂_nhds : c₂.symm ⁻¹' U₂_imp ∈ 𝓝 u₂₀ := (continuousAt_extChartAt_symm y₀).preimage_mem_nhds
    (by rw [hc₂_inv]; exact hU₂_imp_open.mem_nhds hy₀U₂)
  have hA_nhds : {p : E₁ × E₂ | ∀ v : E₂, v ≠ 0 → 0 < Q₂ p v v} ∩ O ∩
      ((c₁.target ∩ c₁.symm ⁻¹' W₁_imp) ×ˢ (c₂.target ∩ c₂.symm ⁻¹' U₂_imp)) ∈ 𝓝 (u₁₀, u₂₀) :=
    inter_mem (inter_mem hQ₂_ev (hO_open.mem_nhds hO_mem)) (prod_mem_nhds
      (inter_mem ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)) hc₁_nhds)
      (inter_mem ((isOpen_extChartAt_target y₀).mem_nhds (mem_extChartAt_target y₀)) hc₂_nhds))
  rw [mem_nhds_prod_iff] at hA_nhds
  rcases hA_nhds with ⟨S₁, hS₁_nhds, S₂, hS₂_nhds, hS_sub⟩
  rcases _root_.mem_nhds_iff.mp hS₁_nhds with ⟨A₁, hA₁S₁, hA₁_open, hu₁A₁⟩
  rcases _root_.mem_nhds_iff.mp hS₂_nhds with ⟨A₂, hA₂S₂, hA₂_open, hu₂A₂⟩
  have hA_sub : ∀ p ∈ A₁ ×ˢ A₂, (∀ v : E₂, v ≠ 0 → 0 < Q₂ p v v) ∧ p ∈ O ∧
      p.1 ∈ c₁.target ∧ c₁.symm p.1 ∈ W₁_imp ∧ p.2 ∈ c₂.target ∧ c₂.symm p.2 ∈ U₂_imp :=
    fun p hp ↦ have hm := hS_sub (Set.prod_mono hA₁S₁ hA₂S₂ hp)
      ⟨hm.1.1, hm.1.2, hm.2.1.1, hm.2.1.2, hm.2.2.1, hm.2.2.2⟩
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (hA₂_open.mem_nhds hu₂A₂)
  let B₂ : Set E₂ := Metric.ball u₂₀ r₂
  let U₂ : Set M₂ := c₂.source ∩ c₂ ⁻¹' B₂
  have hU₂_open : IsOpen U₂ := isOpen_extChartAt_preimage I₂ y₀ Metric.isOpen_ball
  have hy₀U₂' : y₀ ∈ U₂ := ⟨mem_extChartAt_source y₀, Metric.mem_ball_self hr₂_pos⟩
  have hh_nhds_u₁₀ : c₁.symm ⁻¹' (h ⁻¹' U₂) ∈ 𝓝 u₁₀ := (continuousAt_extChartAt_symm
    x₀).preimage_mem_nhds (by rw [hc₁_inv]; exact (hh_cd.contMDiffAt (hW₁_imp_open.mem_nhds
      hx₀W₁)).continuousAt.preimage_mem_nhds (by rw [hh_self]; exact hU₂_open.mem_nhds hy₀U₂'))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hA₁_open.mem_nhds hu₁A₁) hh_nhds_u₁₀)
  let B₁ : Set E₁ := Metric.ball u₁₀ r₁
  let ψ : E₁ → E₂ := fun u₁ ↦ c₂ (h (c₁.symm u₁))
  have hB₁_mem : ∀ u₁ ∈ B₁, u₁ ∈ A₁ ∧ u₁ ∈ c₁.target ∧ c₁.symm u₁ ∈ W₁_imp ∧
      h (c₁.symm u₁) ∈ U₂ ∧ ψ u₁ ∈ B₂ ∧ c₂.symm (ψ u₁) = h (c₁.symm u₁) := fun u₁ hu₁ ↦ by
    have h1 := hr₁_sub hu₁; have hA := hA_sub (u₁, u₂₀) ⟨h1.1, hu₂A₂⟩
    exact ⟨h1.1, hA.2.2.1, hA.2.2.2.1, h1.2, h1.2.2, c₂.left_inv h1.2.1⟩
  have hψ_self : ψ u₁₀ = u₂₀ := by simp only [ψ, hc₁_inv, hh_self, u₂₀]
  have hψ_cd : ContDiffOn ℝ 1 ψ B₁ := by
    have hc₁_s : ContMDiffOn 𝓘(ℝ, E₁) I₁ 1 c₁.symm B₁ :=
      (contMDiffOn_extChartAt_symm (I := I₁) x₀).mono fun u₁ hu₁ ↦ (hB₁_mem u₁ hu₁).2.1
    have hc₂_o : ContMDiffOn I₂ 𝓘(ℝ, E₂) 1 c₂ U₂ := (contMDiffOn_extChartAt (I := I₂)
      (x := y₀)).mono fun y hy ↦ by simpa only [← extChartAt_source (I := I₂)] using hy.1
    exact contMDiffOn_iff_contDiffOn.mp (hc₂_o.comp (hh_cd.comp hc₁_s fun u₁ hu₁ ↦
      (hB₁_mem u₁ hu₁).2.2.1) fun u₁ hu₁ ↦ (hB₁_mem u₁ hu₁).2.2.2.1)
  have hF_gradY_zero : ∀ u₁ ∈ B₁, fderiv ℝ (fun u₂ ↦ F (u₁, u₂)) (ψ u₁) = 0 := fun u₁ hu₁ ↦ by
    have hm := hB₁_mem u₁ hu₁
    have hcrit : mfderiv I₂ 𝓘(ℝ) (fun y' ↦ f (c₁.symm u₁, y')) (h (c₁.symm u₁)) = 0 := by
      have hmg : mgradient I₂ (fun y' ↦ f (c₁.symm u₁, y')) (h (c₁.symm u₁)) = 0 := by
        simpa only [← gradY_def] using (hh_sol (c₁.symm u₁) hm.2.2.1).2.1
      exact TauCeti.mvfderiv_eq_zero_iff.mp (mgradient_eq_zero_iff.mp hmg)
    have hslice_eq : (fun y' ↦ f (c₁.symm u₁, y')) ∘ c₂.symm = fun u₂ ↦ F (u₁, u₂) := rfl
    have hF_diff : DifferentiableAt ℝ F (u₁, ψ u₁) :=
      (hF_on.differentiableOn (by norm_num)).differentiableAt
        (hO_open.mem_nhds (hA_sub (u₁, ψ u₁) ⟨hm.1, hr₂_sub hm.2.2.2.2.1⟩).2.1)
    have hslice_diff : DifferentiableAt ℝ ((fun y' ↦ f (c₁.symm u₁, y')) ∘ c₂.symm)
        (c₂ (h (c₁.symm u₁))) :=
      hslice_eq ▸ hF_diff.comp (ψ u₁) (differentiableAt_const u₁ |>.prodMk differentiableAt_id)
    have hz := (TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero
      (I := I₂) (x := y₀) hm.2.2.2.1.1 hslice_diff).mp hcrit
    rwa [hslice_eq] at hz
  -- Step 4: Strict concavity along `u₂` in `B₂` for every `u₁ ∈ B₁`.
  have hF_inr_zero : ∀ u₁ ∈ B₁, (F' (u₁, ψ u₁)).comp (.inr ℝ E₁ E₂) = 0 := fun u₁ hu₁ ↦ by
    have hm := hB₁_mem u₁ hu₁
    have hFu₁ := (hF_on.differentiableOn (by norm_num)).differentiableAt
      (hO_open.mem_nhds (hA_sub (u₁, ψ u₁) ⟨hm.1, hr₂_sub hm.2.2.2.2.1⟩).2.1)
    have hslice : HasFDerivAt (fun u₂ ↦ F (u₁, u₂)) ((F' (u₁, ψ u₁)).comp (.inr ℝ E₁ E₂))
        (ψ u₁) := HasFDerivAt.comp (ψ u₁) hFu₁.hasFDerivAt (hasFDerivAt_prodMk_right u₁ (ψ u₁))
    rw [← hslice.fderiv, hF_gradY_zero u₁ hu₁]
  have hF_max_u₂ : ∀ u₁ ∈ B₁, ∀ u₂ ∈ B₂, u₂ ≠ ψ u₁ → F (u₁, u₂) < F (u₁, ψ u₁) :=
      fun u₁ hu₁ u₂ hu₂ hne ↦ by
    have hm := hB₁_mem u₁ hu₁
    let f₂ : E₂ → ℝ := fun u₂' ↦ F (u₁, u₂')
    let f₂' : E₂ → (E₂ →L[ℝ] ℝ) := fun u₂' ↦ (F' (u₁, u₂')).comp (.inr ℝ E₁ E₂)
    have hf₂ : ∀ v ∈ B₂, HasFDerivAt f₂ (f₂' v) v := fun v hv ↦
      HasFDerivAt.comp v ((hF_on.differentiableOn (by norm_num)).differentiableAt
        (hO_open.mem_nhds (hA_sub (u₁, v) ⟨hm.1, hr₂_sub hv⟩).2.1)).hasFDerivAt
        (hasFDerivAt_prodMk_right u₁ v)
    have hf₂a : f₂' (ψ u₁) = 0 := by
      rw [← (hf₂ (ψ u₁) hm.2.2.2.2.1).fderiv]; exact hF_gradY_zero u₁ hu₁
    have hf₂' : ∀ v ∈ B₂, HasFDerivAt f₂' (-Q₂ (u₁, v)) v := fun v hv ↦ by
      have hF'v := (hF'_on.differentiableOn one_ne_zero).differentiableAt
        (hO_open.mem_nhds (hA_sub (u₁, v) ⟨hm.1, hr₂_sub hv⟩).2.1)
      have hderiv := ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip
        (.inr ℝ E₁ E₂)).hasFDerivAt.comp v (hF'v.hasFDerivAt.comp v (hasFDerivAt_prodMk_right u₁ v))
      have hder_eq : ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip (.inr ℝ E₁ E₂)) ∘L
          F'' (u₁, v) ∘L (.inr ℝ E₁ E₂) = -Q₂ (u₁, v) := by simp only [Q₂, neg_neg]
      exact hder_eq ▸ hderiv
    exact strictMax_on_convex_of_sndDeriv_neg (convex_ball u₂₀ r₂) hm.2.2.2.2.1
      hf₂ hf₂a hf₂' (fun v hv w hw ↦ by
        simpa only [neg_neg] using (hA_sub (u₁, v) ⟨hm.1, hr₂_sub hv⟩).1 w hw) hu₂ hne
  -- Step 5: Differentiate `g(u₁) = F(u₁, ψ(u₁))` twice (without needing `ψ ∈ C²`).
  let g : E₁ → ℝ := fun u₁ ↦ F (u₁, ψ u₁)
  let g' : E₁ → (E₁ →L[ℝ] ℝ) := fun u₁ ↦ (F' (u₁, ψ u₁)).comp (.inl ℝ E₁ E₂)
  have hg_hasFDeriv : ∀ u₁ ∈ B₁, HasFDerivAt g (g' u₁) u₁ := fun u₁ hu₁ ↦ by
    have hm := hB₁_mem u₁ hu₁
    have hFu₁ := (hF_on.differentiableOn (by norm_num)).differentiableAt
      (hO_open.mem_nhds (hA_sub (u₁, ψ u₁) ⟨hm.1, hr₂_sub hm.2.2.2.2.1⟩).2.1)
    have hψu₁ := (hψ_cd.differentiableOn one_ne_zero).differentiableAt
      (Metric.isOpen_ball.mem_nhds hu₁)
    have hcomp := hFu₁.hasFDerivAt.comp u₁ ((hasFDerivAt_id u₁).prodMk hψu₁.hasFDerivAt)
    have hlin : F' (u₁, ψ u₁) ∘L ((ContinuousLinearMap.id ℝ E₁).prod (fderiv ℝ ψ u₁)) =
        g' u₁ := by
      ext δ
      have hsplit : (δ, fderiv ℝ ψ u₁ δ) = (δ, (0 : E₂)) + ((0 : E₁), fderiv ℝ ψ u₁ δ) := by
        ext <;> simp
      have h0 : F' (u₁, ψ u₁) (0, fderiv ℝ ψ u₁ δ) = 0 := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, zero_apply] using
          congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L (fderiv ℝ ψ u₁ δ)) (hF_inr_zero u₁ hu₁)
      change F' (u₁, ψ u₁) (δ, fderiv ℝ ψ u₁ δ) = F' (u₁, ψ u₁) (δ, 0)
      rw [hsplit, map_add, h0, add_zero]
    exact hlin ▸ hcomp
  have hg'_cd : ContDiffOn ℝ 1 g' B₁ :=
    ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip (.inl ℝ E₁ E₂)).contDiff.comp_contDiffOn
      (hF'_on.comp (contDiffOn_id.prodMk hψ_cd) fun u₁ hu₁ ↦
        (hA_sub (u₁, ψ u₁) ⟨(hB₁_mem u₁ hu₁).1, hr₂_sub (hB₁_mem u₁ hu₁).2.2.2.2.1⟩).2.1)
  let G' : E₁ → (E₁ →L[ℝ] E₁ →L[ℝ] ℝ) := fderiv ℝ g'
  have hG'_cont : ContinuousOn G' B₁ :=
    hg'_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hG'_hasFDeriv : ∀ u₁ ∈ B₁, HasFDerivAt g' (G' u₁) u₁ := fun u₁ hu₁ ↦
    ((hg'_cd.differentiableOn one_ne_zero).differentiableAt
      (Metric.isOpen_ball.mem_nhds hu₁)).hasFDerivAt
  have hG'_apply : ∀ u₁ ∈ B₁, ∀ δ₁ δ₂ : E₁,
      G' u₁ δ₁ δ₂ = F'' (u₁, ψ u₁) (δ₁, fderiv ℝ ψ u₁ δ₁) (δ₂, 0) := fun u₁ hu₁ δ₁ δ₂ ↦ by
    have hm := hB₁_mem u₁ hu₁
    have hF'u₁ := (hF'_on.differentiableOn one_ne_zero).differentiableAt
      (hO_open.mem_nhds (hA_sub (u₁, ψ u₁) ⟨hm.1, hr₂_sub hm.2.2.2.2.1⟩).2.1)
    have hψu₁ := (hψ_cd.differentiableOn one_ne_zero).differentiableAt
      (Metric.isOpen_ball.mem_nhds hu₁)
    have hchain := ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) ℝ).flip
      (.inl ℝ E₁ E₂)).hasFDerivAt.comp u₁
      (hF'u₁.hasFDerivAt.comp u₁ ((hasFDerivAt_id u₁).prodMk hψu₁.hasFDerivAt))
    exact congrArg (fun L : E₁ →L[ℝ] E₁ →L[ℝ] ℝ ↦ L δ₁ δ₂) hchain.fderiv
  have hg'_zero : g' u₁₀ = 0 := by
    let b₁ := Module.finBasis ℝ E₁
    have hF₀ := (hF_on.differentiableOn (by norm_num)).differentiableAt (hO_open.mem_nhds hO_mem)
    have hslice₁ := HasFDerivAt.comp u₁₀ hF₀.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) u₁₀ u₂₀)
    have hbasis_zero (i : Fin (Module.finrank ℝ E₁)) : F' (u₁₀, u₂₀) (b₁ i, 0) = 0 := by
      have h0 := congrFun hdse_chart.gradX_eq_zero i
      rw [Pi.zero_apply, chartGradXVec_apply] at h0
      change fderiv ℝ (F ∘ fun e ↦ (e, u₂₀)) u₁₀ (b₁ i) = 0 at h0
      rwa [hslice₁.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h0
    ext δ
    have hsum_eq : (δ, (0 : E₂)) = ∑ i, b₁.repr δ i • (b₁ i, (0 : E₂)) := by
      simpa only [map_sum, map_smul, ContinuousLinearMap.inl_apply] using
        congrArg (ContinuousLinearMap.inl ℝ E₁ E₂) (b₁.sum_repr δ).symm
    simp only [g', hψ_self, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      zero_apply]
    rw [hsum_eq, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hbasis_zero i, smul_zero]
  have hG'_pos₀ : ∀ δ : E₁, δ ≠ 0 → 0 < G' u₁₀ δ δ := by
    let b₁ := Module.finBasis ℝ E₁
    let b₂ := Module.finBasis ℝ E₂
    let A := chartNegHessYMatrix I₁ I₂ f x₀ y₀
    let B := chartCrossMatrix I₁ I₂ f x₀ y₀
    let C := chartHessXMatrix I₁ I₂ f x₀ y₀
    have hA_symm (j₁ j₂ : Fin (Module.finrank ℝ E₂)) : A j₁ j₂ = A j₂ j₁ := by
      simpa only [star_trivial] using (chartNegHessYMatrix_isHermitian I₁ I₂ hf).apply j₂ j₁
    have hA_inv : A⁻¹ * A = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdse_chart.negHessY_posDef.det_pos.ne')
    have hF''_inr_zero (δ : E₁) (w : E₂) :
        F'' (u₁₀, u₂₀) (δ, fderiv ℝ ψ u₁₀ δ) (0, w) = 0 := by
      let k : E₁ → ℝ := fun u₁ ↦ F' (u₁, ψ u₁) ((0 : E₁), w)
      have hk_ev : k =ᶠ[𝓝 u₁₀] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)] with u₁ hu₁
        exact congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L w) (hF_inr_zero u₁ hu₁)
      have hF'₀ := (hF'_on.differentiableOn one_ne_zero).differentiableAt (hO_open.mem_nhds hO_mem)
      have hψ₀ := (hψ_cd.differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos))
      have hF'₀' : HasFDerivAt F' (F'' (u₁₀, u₂₀)) (u₁₀, ψ u₁₀) := by
        rw [hψ_self]; exact hF'₀.hasFDerivAt
      have hF'ψ := hF'₀'.comp u₁₀ ((hasFDerivAt_id u₁₀).prodMk hψ₀.hasFDerivAt)
      have hchain := (ContinuousLinearMap.apply ℝ ℝ ((0 : E₁), w)).hasFDerivAt.comp u₁₀ hF'ψ
      have hfd : fderiv ℝ k u₁₀ = _ := hchain.fderiv
      have hk0 : fderiv ℝ k u₁₀ δ = 0 := by rw [hk_ev.fderiv_eq]; simp
      rw [← hk0, hfd]; rfl
    intro δ hδ0
    let c : Fin (Module.finrank ℝ E₁) → ℝ := b₁.equivFun δ
    let η : E₂ := fderiv ℝ ψ u₁₀ δ
    let d : Fin (Module.finrank ℝ E₂) → ℝ := b₂.equivFun η
    have hc0 : c ≠ 0 := fun hz ↦ hδ0 (b₁.equivFun.injective (by simpa only [c, map_zero] using hz))
    have hδ_sum : (δ, (0 : E₂)) = ∑ i, c i • (b₁ i, (0 : E₂)) := by
      simpa only [c, Basis.equivFun_symm_apply, map_sum, map_smul,
        ContinuousLinearMap.inl_apply] using
        congrArg (ContinuousLinearMap.inl ℝ E₁ E₂) (b₁.equivFun.symm_apply_apply δ).symm
    have hη_sum : ((0 : E₁), η) = ∑ j, d j • ((0 : E₁), b₂ j) := by
      simpa only [d, Basis.equivFun_symm_apply, map_sum, map_smul,
        ContinuousLinearMap.inr_apply] using
        congrArg (ContinuousLinearMap.inr ℝ E₁ E₂) (b₂.equivFun.symm_apply_apply η).symm
    have hAd : A *ᵥ d = Bᵀ *ᵥ c := by
      ext k
      have hk0 := hF''_inr_zero δ (b₂ k)
      rw [show (δ, η) = (δ, (0 : E₂)) + ((0 : E₁), η) by ext <;> simp, map_add, add_apply] at hk0
      have hterm₁ : F'' (u₁₀, u₂₀) (δ, 0) (0, b₂ k) = (Bᵀ *ᵥ c) k := by
        rw [hδ_sum, map_sum, sum_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_apply, smul_eq_mul, Matrix.transpose_apply,
          ← chartCrossMatrix_apply I₁ I₂ f x₀ y₀ i k, mul_comm]
      have hterm₂ : F'' (u₁₀, u₂₀) (0, η) (0, b₂ k) = -(A *ᵥ d) k := by
        rw [hη_sum, map_sum, sum_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hF_jk : F'' (u₁₀, u₂₀) (0, b₂ j) (0, b₂ k) = -A k j := by
          have h1 := chartNegHessYMatrix_apply I₁ I₂ f x₀ y₀ j k
          rw [← hA_symm j k]; dsimp only [A, F'', F']
          rw [h1, ← fderiv_fderiv_prodMk_right hO_open hO_mem hF_on, neg_neg]
        rw [map_smul, smul_apply, smul_eq_mul, hF_jk]; ring
      rw [hterm₁, hterm₂] at hk0; linarith
    have hd_eq : d = (A⁻¹ * Bᵀ) *ᵥ c := by
      calc d = (A⁻¹ * A) *ᵥ d := by rw [hA_inv, Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ (Bᵀ *ᵥ c) := by rw [← Matrix.mulVec_mulVec, hAd]
        _ = (A⁻¹ * Bᵀ) *ᵥ c := Matrix.mulVec_mulVec _ _ _
    have hG_val : G' u₁₀ δ δ = F'' (u₁₀, u₂₀) (δ, 0) (δ, 0) + F'' (u₁₀, u₂₀) (0, η) (δ, 0) := by
      rw [hG'_apply u₁₀ (Metric.mem_ball_self hr₁_pos) δ δ, hψ_self]
      change F'' (u₁₀, u₂₀) (δ, η) (δ, 0) = _
      rw [show (δ, η) = (δ, (0 : E₂)) + ((0 : E₁), η) by ext <;> simp, map_add, add_apply]
    have htermC : F'' (u₁₀, u₂₀) (δ, 0) (δ, 0) = dotProduct c (C *ᵥ c) := by
      rw [hδ_sum]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
        dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
      have hC_ij : F'' (u₁₀, u₂₀) (b₁ i₂, 0) (b₁ i₁, 0) = C i₁ i₂ := by
        dsimp only [F'', F', C]
        rw [← fderiv_fderiv_prodMk_left hO_open hO_mem hF_on,
          ← chartHessXMatrix_apply I₁ I₂ f x₀ y₀ i₂ i₁]
        simpa only [star_trivial] using (chartHessXMatrix_isHermitian I₁ I₂ hf).apply i₁ i₂
      rw [hC_ij]; ring
    have htermB : F'' (u₁₀, u₂₀) (0, η) (δ, 0) = dotProduct c (B *ᵥ d) := by
      have h1 : F'' (u₁₀, u₂₀) (0, η) (δ, 0) = ∑ i, c i * F'' (u₁₀, u₂₀) (b₁ i, 0) (0, η) := by
        dsimp only [F'', F']; rw [hF.isSymmSndFDerivAt (by simp)]
        conv_lhs => arg 1; arg 2; rw [hδ_sum]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      rw [h1, hη_sum]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← chartCrossMatrix_apply I₁ I₂ f x₀ y₀ i j]; ring
    have hschur_val : G' u₁₀ δ δ = dotProduct c ((C + B * A⁻¹ * Bᵀ) *ᵥ c) := by
      rw [hG_val, htermC, htermB, hd_eq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc B A⁻¹ Bᵀ,
        Matrix.add_mulVec, dotProduct_add]
    rw [hschur_val]
    simpa only [star_trivial] using hdse_chart.schur_posDef.dotProduct_mulVec_pos hc0
  -- Step 6: Shrink `B₁` to `B₁'` where `G'` stays positive definite, giving strict minimization.
  have hG'_ev := eventually_posDef_of_continuousAt
    (hG'_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos))) hG'_pos₀
  obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hG'_ev (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)))
  let B₁' : Set E₁ := Metric.ball u₁₀ r₁'
  let U₁' : Set M₁ := c₁.source ∩ c₁ ⁻¹' B₁'
  have hB₁'_sub : B₁' ⊆ B₁ := fun u₁ hu₁ ↦ (hr₁'_sub hu₁).2
  have hg_min_u₁ : ∀ u₁ ∈ B₁', u₁ ≠ u₁₀ → g u₁₀ < g u₁ := fun u₁ hu₁ hne ↦
    strictMin_on_convex_of_sndDeriv_pos (convex_ball u₁₀ r₁') (Metric.mem_ball_self hr₁'_pos)
      (fun y hy ↦ hg_hasFDeriv y (hB₁'_sub hy)) hg'_zero
      (fun y hy ↦ hG'_hasFDeriv y (hB₁'_sub hy)) (fun y hy δ hδ ↦ (hr₁'_sub hy).1 δ hδ) hu₁ hne
  have hU₁'_W₁ : U₁' ⊆ W₁_imp := fun x hx ↦ by
    simpa only [c₁.left_inv hx.1] using (hB₁_mem (c₁ x) (hB₁'_sub hx.2)).2.2.1
  have hhx_eq : ∀ x ∈ U₁', c₂.symm (ψ (c₁ x)) = h x := fun x hx ↦ by
    simpa only [c₁.left_inv hx.1] using (hB₁_mem (c₁ x) (hB₁'_sub hx.2)).2.2.2.2.2
  have hF_eval : ∀ x ∈ U₁', ∀ y ∈ c₂.source, F (c₁ x, c₂ y) = f (x, y) := fun x hx y hy ↦ by
    dsimp only [F, chartFun_def, c₁, c₂]; rw [c₁.left_inv hx.1, c₂.left_inv hy]
  have hF_hx : ∀ x ∈ U₁', F (c₁ x, ψ (c₁ x)) = f (x, h x) := fun x hx ↦ by
    dsimp only [F, chartFun_def, c₁, c₂]; rw [c₁.left_inv hx.1, hhx_eq x hx]
  refine ⟨U₁', U₂, h, isOpen_extChartAt_preimage I₁ x₀ Metric.isOpen_ball, hU₂_open,
    ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr₁'_pos⟩, hy₀U₂', hh_self,
    hh_cd.mono hU₁'_W₁, ?_, ?_, ?_⟩
  · intro x hx
    have hhx_U₂ : h x ∈ U₂ := by
      simpa only [c₁.left_inv hx.1] using (hB₁_mem (c₁ x) (hB₁'_sub hx.2)).2.2.2.1
    refine ⟨hhx_U₂, (hh_sol x (hU₁'_W₁ hx)).2.1, fun y hy hne ↦ ?_⟩
    have hne_u : c₂ y ≠ ψ (c₁ x) := fun heq ↦ hne (by
      calc y = c₂.symm (c₂ y) := (c₂.left_inv hy.1).symm
        _ = c₂.symm (ψ (c₁ x)) := congrArg c₂.symm heq
        _ = h x := hhx_eq x hx)
    rw [← hF_eval x hx y hy.1, ← hF_hx x hx]
    exact hF_max_u₂ (c₁ x) (hB₁'_sub hx.2) (c₂ y) hy.2 hne_u
  · intro x hx hne
    have hne_u : c₁ x ≠ u₁₀ := fun heq ↦ hne (by
      calc x = c₁.symm (c₁ x) := (c₁.left_inv hx.1).symm
        _ = c₁.symm u₁₀ := congrArg c₁.symm heq
        _ = x₀ := hc₁_inv)
    have h0 : f (x₀, y₀) = g u₁₀ := by
      dsimp only [g, F, chartFun_def, c₁, c₂]; rw [hψ_self, hc₁_inv, hc₂_inv]
    rw [h0, ← hF_hx x hx]
    exact hg_min_u₁ (c₁ x) hx.2 hne_u
  · intro h' hh' x hx
    have hhx_U₂ : h x ∈ U₂ := by
      simpa only [c₁.left_inv hx.1] using (hB₁_mem (c₁ x) (hB₁'_sub hx.2)).2.2.2.1
    by_contra hne
    have hne_u : c₂ (h' x) ≠ ψ (c₁ x) := fun heq ↦ hne (by
      calc h' x = c₂.symm (c₂ (h' x)) := (c₂.left_inv (hh' x hx).1.1).symm
        _ = c₂.symm (ψ (c₁ x)) := congrArg c₂.symm heq
        _ = h x := hhx_eq x hx)
    have hlt := hF_max_u₂ (c₁ x) (hB₁'_sub hx.2) (c₂ (h' x)) (hh' x hx).1.2 hne_u
    rw [hF_eval x hx (h' x) (hh' x hx).1.1, hF_hx x hx] at hlt
    exact absurd ((hh' x hx).2 (h x) hhx_U₂) (not_le_of_gt hlt)

/-- **Local Minimax Ridge Theorem** (`Section 2.1`): if `(x₀, y₀)` is a Differential Stackelberg
Equilibrium of a `C²` function `f : M₁ × M₂ → ℝ`, then there exist open neighborhoods `U₁` of `x₀`
and `U₂` of `y₀` on which there is a unique function `h : U₁ → U₂` (moreover `C¹` with `h x₀ = y₀`)
satisfying `f(x₀, y) ≤ f(x₀, y₀) ≤ max_{y' ∈ U₂} f(x, y') = f(x, h(x))` for all
`(x, y) ∈ U₁ × U₂`. -/
theorem localMinimax_of_isDSE [I₁.Boundaryless] [I₂.Boundaryless]
    {f : M₁ × M₂ → ℝ} {x₀ : M₁} {y₀ : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x₀, y₀)) (hdse : IsDSE I₁ I₂ f x₀ y₀) :
    ∃ (U₁ : Set M₁) (U₂ : Set M₂) (h : M₁ → M₂),
      IsOpen U₁ ∧ IsOpen U₂ ∧ x₀ ∈ U₁ ∧ y₀ ∈ U₂ ∧ h x₀ = y₀ ∧
        ContMDiffOn I₁ I₂ 1 h U₁ ∧
        (∀ x ∈ U₁, h x ∈ U₂ ∧ ∀ y ∈ U₂,
          f (x₀, y) ≤ f (x₀, y₀) ∧ f (x₀, y₀) ≤ f (x, h x) ∧ f (x, y) ≤ f (x, h x)) ∧
        (∀ h' : M₁ → M₂,
          (∀ x ∈ U₁, h' x ∈ U₂ ∧ ∀ y ∈ U₂, f (x, y) ≤ f (x, h' x)) →
            ∀ x ∈ U₁, h' x = h x) := by
  obtain ⟨U₁, U₂, h, hU₁, hU₂, hx₀, hy₀, hh₀, hh_cd, hh_max, hh_min, hh_uniq⟩ :=
    localStrictMinimax_of_isDSE I₁ I₂ hf hdse
  refine ⟨U₁, U₂, h, hU₁, hU₂, hx₀, hy₀, hh₀, hh_cd, fun x hx ↦ ?_, hh_uniq⟩
  refine ⟨(hh_max x hx).1, fun y hy ↦ ⟨?_, ?_, ?_⟩⟩
  · rcases eq_or_ne y y₀ with rfl | hne; · exact le_rfl
    rw [← hh₀]; exact ((hh_max x₀ hx₀).2.2 y hy (by rwa [hh₀])).le
  · rcases eq_or_ne x x₀ with rfl | hne; · rw [hh₀]
    exact (hh_min x hx hne).le
  · rcases eq_or_ne y (h x) with rfl | hne; · exact le_rfl
    exact ((hh_max x hx).2.2 y hy hne).le

/-- Every `C²` Differential Nash Equilibrium is a local minimax point. -/
theorem localMinimax_of_isDNE [I₁.Boundaryless] [I₂.Boundaryless]
    {f : M₁ × M₂ → ℝ} {x₀ : M₁} {y₀ : M₂}
    (hf : ContMDiffAt (I₁.prod I₂) 𝓘(ℝ) 2 f (x₀, y₀)) (hdne : IsDNE I₁ I₂ f x₀ y₀) :
    ∃ (U₁ : Set M₁) (U₂ : Set M₂) (h : M₁ → M₂),
      IsOpen U₁ ∧ IsOpen U₂ ∧ x₀ ∈ U₁ ∧ y₀ ∈ U₂ ∧ h x₀ = y₀ ∧
        ContMDiffOn I₁ I₂ 1 h U₁ ∧
        (∀ x ∈ U₁, h x ∈ U₂ ∧ ∀ y ∈ U₂,
          f (x₀, y) ≤ f (x₀, y₀) ∧ f (x₀, y₀) ≤ f (x, h x) ∧ f (x, y) ≤ f (x, h x)) ∧
        (∀ h' : M₁ → M₂,
          (∀ x ∈ U₁, h' x ∈ U₂ ∧ ∀ y ∈ U₂, f (x, y) ≤ f (x, h' x)) →
            ∀ x ∈ U₁, h' x = h x) :=
  localMinimax_of_isDSE I₁ I₂ hf (hdne.isDSE I₁ I₂ hf)

end LocalMinimax

end Papers.arxiv_2405_13392
