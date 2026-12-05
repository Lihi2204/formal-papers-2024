

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted from Marien Chenaud, Frédéric Magoulès, José Alves
   (https://arxiv.org/abs/2410.02819v1); copyright (c) 2024 the author(s), CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties. Modifications:
   formalized in Lean 4; no endorsement implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import PaperLib.Analysis.PDE.PlanarViscoelasticStress
public import Papers.arxiv_2410_02819.AutodiffBiasAndKernels
public import Papers.arxiv_2410_02819.CollocationPINN
public import Papers.arxiv_2410_02819.GraphMeshNetwork
public import Papers.arxiv_2410_02819.VariationalLagrangianLoss
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainTrace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
/-!
# Mixed Electrostatic and Linear Elastic Boundary-Value Problems and Joint PiGMeN Synthesis
Formalizes the 2D and 3D mixed boundary-value problems in Sections 4.2, 4.3, and 5.1 of Marien
Chenaud, Frédéric Magoulès, and José Alves, *Physics-Informed Graph-Mesh Networks for PDEs: A
hybrid approach for complex problems* (`arXiv:2410.02819v1`), and proves joint synthesis theorems
connecting all five modules of the formalization:
1. **Mixed Electrostatic BVPs, Euclidean Covariance, and Smooth-Domain Uniqueness**:
   `IsMixedElectrostaticSol`, `IsElectrostatic2DSol` ($V_0 = 100$), `IsElectrostatic3DSol`
   ($V_0 = 0.01$), collocation PINN zero-loss bridges, unconditional affine-isometry and spatial
   translation covariance, and classical $C^2$ uniqueness on connected smooth bounded domains
   (`eqOn_closure_of_isMixedElectrostaticSol`).
2. **Isotropic Linear Elasticity System and 2D Benchmark**: `dispJacobianMat`, `elasticStrainMat`
   (bridged in 2D to `TauCeti.PDE.symmStrainMat`), `cauchyStressMat`, `stressDivVec`, symmetry,
   linearity, rigid-motion vanishing, translation covariance, the Lamé–Navier differential identity
   (`stressDivVec_eq_lameNavier`), `elasticEnergyDensity` with strict positivity and
   `TauCeti.PDE.SobolevH1Vec` coercivity at $\lambda = 1, \mu = 1$, `IsElasticity2DSol`, and the
   uniaxial displacement benchmark (`planarUniaxialDisp`, `isElasticity2DSol_planarUniaxialDisp`).
3. **Channel Potentials and Joint 2D/3D Cross-Module Synthesis**: `channelElectrostaticPotential`,
   `unitCubeLateralNormal`, `channelPotentialBallW12`, `electrostatic2D_joint_synthesis`, and
   `electrostatic3D_pigmen_joint_synthesis`.

## Main declarations

* Electrostatics: `IsMixedElectrostaticSol`, `IsElectrostatic2DSol`,
  `IsElectrostatic3DSol`, `isMixedElectrostaticSol_affineIsometryEquiv`,
  `Papers.arxiv_2410_02819.isMixedElectrostaticSol_translate`,
  `Papers.arxiv_2410_02819.eqOn_closure_of_isMixedElectrostaticSol`.
* Linear elasticity: `dispJacobianMat`, `elasticStrainMat`,
  `elasticStrainMat_two_eq_symmStrainMat`, `cauchyStressMat`,
  `Papers.arxiv_2410_02819.stressDivVec`, `Papers.arxiv_2410_02819.stressDivVec_eq_lameNavier`,
  `Papers.arxiv_2410_02819.elasticEnergyDensity`, `Papers.arxiv_2410_02819.elasticEnergyDensity_eq`,
  `Papers.arxiv_2410_02819.elasticEnergyDensity_pos_of_ne_zero`,
  `Papers.arxiv_2410_02819.two_mul_norm_sobolevSymmStrainL_sq_le_isotropicElasticBilin_one_one`,
  `Papers.arxiv_2410_02819.IsElasticity2DSol`, `Papers.arxiv_2410_02819.planarUniaxialDisp`,
  `Papers.arxiv_2410_02819.isElasticity2DSol_planarUniaxialDisp`.
* Synthesis: `channelElectrostaticPotential`, `unitCubeLateralNormal`,
  `Papers.arxiv_2410_02819.channelPotentialBallW12`,
  `Papers.arxiv_2410_02819.sobolevHybridCost_channelPotentialBallW12_eq_zero`,
  `Papers.arxiv_2410_02819.electrostatic2D_joint_synthesis`,
  `Papers.arxiv_2410_02819.electrostatic3D_pigmen_joint_synthesis`.

## Source correspondence

Anchored to `paper.tex`:
* Section 4.2 (`\label{eq:staticPb2d}`, L394–432): `IsMixedElectrostaticSol`,
  `IsElectrostatic2DSol`, `isMixedElectrostaticSol_translate`,
  `Papers.arxiv_2410_02819.eqOn_closure_of_isMixedElectrostaticSol`,
  `channelElectrostaticPotential`, `electrostatic2D_joint_synthesis`.
* Section 4.3 (`\label{eq:elasticPb2d}`, L434–463): `Papers.arxiv_2410_02819.dispJacobianMat`,
  `elasticStrainMat`, `elasticStrainMat_two_eq_symmStrainMat`,
  `Papers.arxiv_2410_02819.cauchyStressMat`, `Papers.arxiv_2410_02819.stressDivVec`,
  `stressDivVec_eq_lameNavier`, `elasticEnergyDensity`,
  `Papers.arxiv_2410_02819.IsElasticity2DSol`, `Papers.arxiv_2410_02819.planarUniaxialDisp`,
  `Papers.arxiv_2410_02819.isElasticity2DSol_planarUniaxialDisp`.
* Section 5.1 (`\label{subsec:pb}`, `\label{eq:staticPb}`, L539–570) and Section 3.3
  (`\label{subsec:loss}`, L333–363): `Papers.arxiv_2410_02819.IsElectrostatic3DSol`,
  `Papers.arxiv_2410_02819.channelPotentialBallW12`,
  `Papers.arxiv_2410_02819.sobolevHybridCost_channelPotentialBallW12_eq_zero`,
  `Papers.arxiv_2410_02819.electrostatic3D_pigmen_joint_synthesis`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2410_02819

/-! ### Section 1: Mixed Electrostatic BVPs, Euclidean Covariance, and Uniqueness -/

section MixedElectrostatics

section GeneralDim
variable {d : ℕ}

/-- Mixed Dirichlet–Neumann electrostatic boundary-value problem on $\Omega \subseteq \mathbb{R}^d$
with grounded electrode $\Gamma_1$, voltage-$V_0$ electrode $\Gamma_2$, and insulated Neumann
boundary $\partial\Omega \setminus (\Gamma_1 \cup \Gamma_2)$ with outward normal $n_{\mathrm{out}}$.
-/
def IsMixedElectrostaticSol (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (V₀ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ Ω, Laplacian.laplacian V x = 0) ∧ (∀ x ∈ Γ₁, V x = 0) ∧ (∀ x ∈ Γ₂, V x = V₀) ∧
    (∀ x ∈ frontier Ω \ (Γ₁ ∪ Γ₂), ⟪gradient V x, nOut x⟫_ℝ = 0)
theorem isMixedElectrostaticSol_def (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (V₀ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut V₀ V =
      ((∀ x ∈ Ω, Laplacian.laplacian V x = 0) ∧ (∀ x ∈ Γ₁, V x = 0) ∧ (∀ x ∈ Γ₂, V x = V₀) ∧
        (∀ x ∈ frontier Ω \ (Γ₁ ∪ Γ₂), ⟪gradient V x, nOut x⟫_ℝ = 0)) := rfl
@[simp, grind =] theorem isMixedElectrostaticSol_iff {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {V₀ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} : IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut V₀ V ↔
      (∀ x ∈ Ω, Laplacian.laplacian V x = 0) ∧ (∀ x ∈ Γ₁, V x = 0) ∧ (∀ x ∈ Γ₂, V x = V₀) ∧
        (∀ x ∈ frontier Ω \ (Γ₁ ∪ Γ₂), ⟪gradient V x, nOut x⟫_ℝ = 0) := Iff.rfl

/-- The zero potential solves the homogeneous ($V_0 = 0$) mixed electrostatic BVP. -/
theorem isMixedElectrostaticSol_zero (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut 0 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) = affinePotential 0 0 := by ext y; simp
  refine ⟨fun x _ ↦ by rw [h0, laplacian_affinePotential, Pi.zero_apply],
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun x _ ↦ ?_⟩
  have hg : gradient (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun _ ↦ (0 : ℝ)) x) = 0; simp
  rw [hg, inner_zero_left]

/-- Difference of two $C^2$ solutions of `IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut V₀` solves the
homogeneous ($V_0 = 0$) mixed electrostatic BVP. -/
theorem IsMixedElectrostaticSol.sub {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {V₀ : ℝ}
    {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut V₀ V₁)
    (h₂ : IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut V₀ V₂)
    (hV₁ : ContDiff ℝ 2 V₁) (hV₂ : ContDiff ℝ 2 V₂) :
    IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut 0 (V₁ - V₂) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [ContDiffAt.laplacian_sub hV₁.contDiffAt hV₂.contDiffAt, h₁.1 x hx, h₂.1 x hx, sub_self]
  · simp [h₁.2.1 x hx, h₂.2.1 x hx]
  · simp [h₁.2.2.1 x hx, h₂.2.2.1 x hx]
  · have hg₁ := hasGradientAt_iff_hasFDerivAt.mp
      ((hV₁.of_le one_le_two).differentiable one_ne_zero x).hasGradientAt
    have hg₂ := hasGradientAt_iff_hasFDerivAt.mp
      ((hV₂.of_le one_le_two).differentiable one_ne_zero x).hasGradientAt
    have hg_sub : gradient (V₁ - V₂) x = gradient V₁ x - gradient V₂ x :=
      HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
        ((hg₁.sub hg₂).congr_fderiv (by ext w; simp [map_sub])))
    rw [hg_sub, inner_sub_left, h₁.2.2.2 x hx, h₂.2.2.2 x hx, sub_self]

/-- Every solution $V$ of `IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut V₀` achieves zero interior,
boundary, and combined `relaxedPINNLoss` on interior samples in $\Omega$ and Dirichlet boundary
samples in $\Gamma_1 \cup \Gamma_2$. -/
theorem IsMixedElectrostaticSol.relaxedPINNLoss_eq_zero {N M : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {V₀ : ℝ}
    {V u_b : EuclideanSpace ℝ (Fin d) → ℝ} (hV : IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut V₀ V)
    {x_int : Fin N → EuclideanSpace ℝ (Fin d)} (hx_int : ∀ i : Fin N, x_int i ∈ Ω)
    {x_b : Fin M → EuclideanSpace ℝ (Fin d)} (hx_b : ∀ j : Fin M, x_b j ∈ Γ₁ ∪ Γ₂)
    (hub₁ : ∀ x ∈ Γ₁, u_b x = 0) (hub₂ : ∀ x ∈ Γ₂, u_b x = V₀) (lam_r lam_ub : ℝ) :
    interiorResidualLoss Laplacian.laplacian x_int V = 0 ∧
      boundaryCollocationLoss x_b u_b V = 0 ∧
      relaxedPINNLoss Laplacian.laplacian x_int x_b u_b lam_r lam_ub V = 0 := by
  have hint0 : interiorResidualLoss Laplacian.laplacian x_int V = 0 := by
    simp [interiorResidualLoss_def, fun i ↦ hV.1 _ (hx_int i)]
  have hbd0 : boundaryCollocationLoss x_b u_b V = 0 := by
    have hmatch : ∀ j : Fin M, V (x_b j) - u_b (x_b j) = 0 := fun j ↦
      (hx_b j).elim (fun h₁ ↦ by rw [hV.2.1 _ h₁, hub₁ _ h₁, sub_self])
        (fun h₂ ↦ by rw [hV.2.2.1 _ h₂, hub₂ _ h₂, sub_self])
    simp [boundaryCollocationLoss_def, hmatch]
  exact ⟨hint0, hbd0, by simp [relaxedPINNLoss_def, hint0, hbd0]⟩

private theorem affineIsometryEquiv_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ᵃⁱ[ℝ] F) (x : E) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have heq : (e : E → F) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 := by
    funext y; simpa [vadd_eq_add] using e.map_vadd (0 : E) y
  rw [heq]
  exact (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const
    (e 0)

/-- Unconditional orthogonal equivariance of the Euclidean gradient under pullback by $e^{-1}$ for
an affine isometry equivalence $e : \mathbb{R}^d \simeq^{\mathrm{ai}} \mathbb{R}^d$. -/
theorem gradient_comp_affineIsometryEquiv_symm
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    gradient (V ∘ e.symm) y = e.linearIsometryEquiv (gradient V (e.symm y)) := by
  by_cases hd : DifferentiableAt ℝ V (e.symm y)
  · have hcomp := hd.hasFDerivAt.comp y (affineIsometryEquiv_hasFDerivAt e.symm y)
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hsymm : e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap w =
        e.linearIsometryEquiv.symm w := rfl
    rw [hsymm, ← inner_gradient_left, ← e.linearIsometryEquiv.inner_map_map
      (gradient V (e.symm y)) (e.linearIsometryEquiv.symm w),
      LinearIsometryEquiv.apply_symm_apply]
  · have hd' : ¬ DifferentiableAt ℝ (V ∘ e.symm) y := fun hcomp ↦ by
      have hV : V = (V ∘ e.symm) ∘ e := by ext z; simp
      rw [hV] at hd
      exact hd (DifferentiableAt.comp (e.symm y) (by simpa [e.apply_symm_apply] using hcomp)
        (affineIsometryEquiv_hasFDerivAt e (e.symm y)).differentiableAt)
    have hg₁ : gradient (V ∘ e.symm) y = 0 := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (V ∘ e.symm) y) = 0
      rw [fderiv_zero_of_not_differentiableAt hd', map_zero]
    have hg₂ : gradient V (e.symm y) = 0 := by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ V (e.symm y)) = 0
      rw [fderiv_zero_of_not_differentiableAt hd, map_zero]
    rw [hg₁, hg₂, map_zero]

/-- **Euclidean Rigid-Motion Covariance of the Mixed Electrostatic BVP**: pushforward along any
$e : \mathbb{R}^d \simeq^{\mathrm{ai}} \mathbb{R}^d$ maps solutions on $(\Omega, \Gamma_1,
\Gamma_2, n_{\mathrm{out}}, V_0)$ bijectively onto solutions on $(e(\Omega), e(\Gamma_1),
e(\Gamma_2), e_{\mathrm{lin}} \circ n_{\mathrm{out}} \circ e^{-1}, V_0)$. -/
theorem isMixedElectrostaticSol_affineIsometryEquiv
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (V₀ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMixedElectrostaticSol (e '' Ω) (e '' Γ₁) (e '' Γ₂)
        (e.linearIsometryEquiv ∘ nOut ∘ e.symm) V₀ (V ∘ e.symm) ↔
      IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut V₀ V := by
  have hfr : frontier (e '' Ω) \ (e '' Γ₁ ∪ e '' Γ₂) = e '' (frontier Ω \ (Γ₁ ∪ Γ₂)) := by
    change frontier (e.toHomeomorph '' Ω) \ (e '' Γ₁ ∪ e '' Γ₂) = _
    rw [← e.toHomeomorph.image_frontier Ω, ← image_union]
    exact (image_sdiff e.injective (frontier Ω) (Γ₁ ∪ Γ₂)).symm
  have hlap_eq := TauCeti.laplacian_comp_affineIsometryEquiv_right e.symm V
  rw [isMixedElectrostaticSol_iff, isMixedElectrostaticSol_iff, hfr]
  refine and_congr ?_ (and_congr (by simp) (and_congr (by simp) ?_))
  · exact ⟨fun h x hx ↦ by
      simpa [Function.comp_apply, e.symm_apply_apply] using
        (congrFun hlap_eq (e x)).symm.trans (h (e x) ⟨x, hx, rfl⟩),
      by rintro h _ ⟨x, hx, rfl⟩
         rw [congrFun hlap_eq (e x), Function.comp_apply, e.symm_apply_apply]; exact h x hx⟩
  · exact ⟨fun h x hx ↦ by
      have hy := h (e x) ⟨x, hx, rfl⟩
      rwa [gradient_comp_affineIsometryEquiv_symm, Function.comp_apply, Function.comp_apply,
        e.symm_apply_apply, LinearIsometryEquiv.inner_map_map] at hy,
      by rintro h _ ⟨x, hx, rfl⟩
         rw [gradient_comp_affineIsometryEquiv_symm, Function.comp_apply, Function.comp_apply,
           e.symm_apply_apply, LinearIsometryEquiv.inner_map_map]; exact h x hx⟩

private theorem constVAdd_props (δ : EuclideanSpace ℝ (Fin d)) :
    let e := AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) δ
    (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = (fun x ↦ x + δ) ∧
      (e.symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = (fun y ↦ y - δ) ∧
      (e.linearIsometryEquiv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id := by
  intro e
  have he : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun x ↦ x + δ := by
    ext x; simp [e, vadd_eq_add, add_comm]
  have he_symm : (e.symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun y ↦ y - δ := by funext y; refine e.symm_apply_eq.mpr ?_; simp [he]
  refine ⟨he, he_symm, funext fun v ↦ ?_⟩
  have h0 := e.map_vadd (0 : EuclideanSpace ℝ (Fin d)) v
  simp only [e, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, add_zero] at h0
  exact (add_right_cancel (by rw [add_comm]; exact h0 : v + δ = e.linearIsometryEquiv v + δ)).symm

/-- **Spatial Translation Covariance of the Mixed Electrostatic BVP**: shifting a domain and its
boundary partitions by $\delta \in \mathbb{R}^d$ maps solutions $V$ on $\Omega$ bijectively onto
translated solutions $y \mapsto V(y - \delta)$ on $\Omega + \delta$. -/
theorem isMixedElectrostaticSol_translate (δ : EuclideanSpace ℝ (Fin d))
    (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (nOut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (V₀ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMixedElectrostaticSol ((fun x ↦ x + δ) '' Ω) ((fun x ↦ x + δ) '' Γ₁)
        ((fun x ↦ x + δ) '' Γ₂) (fun y ↦ nOut (y - δ)) V₀ (fun y ↦ V (y - δ)) ↔
      IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut V₀ V := by
  obtain ⟨he, he_symm, he_lin⟩ := constVAdd_props δ
  convert isMixedElectrostaticSol_affineIsometryEquiv
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) δ) Ω Γ₁ Γ₂ nOut V₀ V using 2
  · rw [he]
  · rw [he]
  · rw [he]
  · ext y; simp [Function.comp_apply, he_symm, he_lin]
  · ext y; simp [Function.comp_apply, he_symm]

/-- **Classical Smooth-Domain Uniqueness for the Mixed Electrostatic BVP**: on a preconnected
smooth bounded domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$) with global smooth defining
function $\rho$ (outward unit normal $-\nabla\rho$ on $\partial\Omega$), if
$(\Gamma_1 \cup \Gamma_2) \cap \overline{\Omega}$ is nonempty, any two $C^2(\mathbb{R}^d)$
solutions $V_1, V_2$ of `IsMixedElectrostaticSol Ω Γ₁ Γ₂ (-gradient ρ) V₀` agree on
$\overline{\Omega}$. -/
theorem eqOn_closure_of_isMixedElectrostaticSol (hd : 2 ≤ d)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hconn : IsPreconnected Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    (hΓ_ne : ((Γ₁ ∪ Γ₂) ∩ closure Ω).Nonempty) {V₀ : ℝ}
    {V₁ V₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV₁_cd : ContDiff ℝ 2 V₁) (hV₂_cd : ContDiff ℝ 2 V₂)
    (hV₁ : IsMixedElectrostaticSol Ω Γ₁ Γ₂ (-gradient ρ) V₀ V₁)
    (hV₂ : IsMixedElectrostaticSol Ω Γ₁ Γ₂ (-gradient ρ) V₀ V₂) :
    EqOn V₁ V₂ (closure Ω) := by
  set w : EuclideanSpace ℝ (Fin d) → ℝ := V₁ - V₂
  have hw_cd : ContDiff ℝ 2 w := hV₁_cd.sub hV₂_cd
  have hw_sol : IsMixedElectrostaticSol Ω Γ₁ Γ₂ (-gradient ρ) 0 w := hV₁.sub hV₂ hV₁_cd hV₂_cd
  have hgreen := TauCeti.PDE.greenFirstIdentity hd hΩ hρ_cd hρ_pos hρ_zero hρ_norm
    hw_cd (hw_cd.of_le one_le_two)
  have hlap0 : ∫ x in Ω, Laplacian.laplacian w x * w x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hw_sol.1 x hx, zero_mul]
  have hsurf0 : ∫ x, w x * ⟪gradient w x, gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxfr
    change w x * ⟪gradient w x, gradient ρ x⟫_ℝ = 0
    by_cases hxD : x ∈ Γ₁ ∪ Γ₂
    · rw [hxD.elim (hw_sol.2.1 x) (hw_sol.2.2.1 x), zero_mul]
    · have hN := hw_sol.2.2.2 x ⟨hxfr, hxD⟩
      simp only [Pi.neg_apply, inner_neg_right, neg_eq_zero] at hN; rw [hN, mul_zero]
  have hint_zero : ∫ x in Ω, ‖gradient w x‖ ^ 2 = 0 := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ (real_inner_self_eq_norm_sq _).symm]
    linarith [hgreen, hlap0, hsurf0]
  have hnorm_cont : Continuous (fun x ↦ ‖gradient w x‖ ^ 2) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ((hw_cd.of_le one_le_two).continuous_fderiv one_ne_zero)).norm.pow 2
  have hae0 : (fun x ↦ ‖gradient w x‖ ^ 2) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hnorm_cont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
        subset_closure)).mp hint_zero
  have hgrad0 : ∀ x ∈ Ω, gradient w x = 0 := fun x hx ↦ by
    by_contra hne
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp
      (hΩ.isOpen.inter (isOpen_lt continuous_const hnorm_cont)) x
      ⟨hx, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩
    have hnull : volume (ball x r) = 0 := by
      have h0 : (volume.restrict Ω) {y | ‖gradient w y‖ ^ 2 ≠ 0} = 0 := ae_iff.mp hae0
      rw [Measure.restrict_apply' hΩ.isOpen.measurableSet] at h0
      refine measure_mono_null (fun y hy ↦ ?_) h0
      exact ⟨(hsub hy).2.ne', (hsub hy).1⟩
    exact (Metric.measure_ball_pos volume x hr).ne' hnull
  have hfderiv0 : Ω.EqOn (fderiv ℝ w) 0 := fun x hx ↦ by
    rw [(hasGradientAt_iff_hasFDerivAt.mp
      ((hw_cd.of_le one_le_two).differentiable one_ne_zero x).hasGradientAt).fderiv,
      hgrad0 x hx, map_zero]; rfl
  obtain ⟨c, hc⟩ := hΩ.isOpen.exists_is_const_of_fderiv_eq_zero hconn
    ((hw_cd.of_le one_le_two).differentiable one_ne_zero).differentiableOn hfderiv0
  have hc_cl : ∀ x ∈ closure Ω, w x = c :=
    closure_minimal (s := Ω) (t := {x | w x = c}) hc (isClosed_eq hw_cd.continuous continuous_const)
  obtain ⟨x₀, hx₀D, hx₀cl⟩ := hΓ_ne
  have hc0 : c = 0 := (hc_cl x₀ hx₀cl).symm.trans (hx₀D.elim (hw_sol.2.1 x₀) (hw_sol.2.2.1 x₀))
  exact fun x hx ↦ sub_eq_zero.mp ((hc_cl x hx).trans hc0)

end GeneralDim

/-- Two-dimensional mixed electrostatic benchmark BVP on $\Omega \subseteq \mathbb{R}^2$
($V_0 = 100$). -/
abbrev IsElectrostatic2DSol (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (nOut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (V : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop := IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut 100 V

/-- Three-dimensional mixed electrostatic benchmark BVP on $\Omega \subseteq \mathbb{R}^3$
($V_0 = 1 / 100$). -/
abbrev IsElectrostatic3DSol (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (nOut : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop := IsMixedElectrostaticSol Ω Γ₁ Γ₂ nOut (1 / 100) V

/-- Spatial translation covariance specialized to the 2D electrostatic BVP (`V₀ = 100`). -/
theorem isElectrostatic2DSol_translate (δ : EuclideanSpace ℝ (Fin 2))
    (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (nOut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (V : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsElectrostatic2DSol ((fun x ↦ x + δ) '' Ω) ((fun x ↦ x + δ) '' Γ₁)
        ((fun x ↦ x + δ) '' Γ₂) (fun y ↦ nOut (y - δ)) (fun y ↦ V (y - δ)) ↔
      IsElectrostatic2DSol Ω Γ₁ Γ₂ nOut V :=
  isMixedElectrostaticSol_translate δ Ω Γ₁ Γ₂ nOut 100 V

/-- Spatial translation covariance specialized to the 3D electrostatic BVP (`V₀ = 1 / 100`). -/
theorem isElectrostatic3DSol_translate (δ : EuclideanSpace ℝ (Fin 3))
    (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 3)))
    (nOut : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsElectrostatic3DSol ((fun x ↦ x + δ) '' Ω) ((fun x ↦ x + δ) '' Γ₁)
        ((fun x ↦ x + δ) '' Γ₂) (fun y ↦ nOut (y - δ)) (fun y ↦ V (y - δ)) ↔
      IsElectrostatic3DSol Ω Γ₁ Γ₂ nOut V :=
  isMixedElectrostaticSol_translate δ Ω Γ₁ Γ₂ nOut (1 / 100) V

end MixedElectrostatics

/-! ### Section 2: Isotropic Linear Elasticity System and 2D Benchmark -/

section LinearElasticity

private theorem fderiv_comp_add_right_uncond {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (δ x : E) : fderiv ℝ (fun y ↦ g (y + δ)) x = fderiv ℝ g (x + δ) := by
  by_cases hd : DifferentiableAt ℝ g (x + δ)
  · have hcomp := hd.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const δ)
    change fderiv ℝ (g ∘ fun y ↦ y + δ) x = _
    simpa [ContinuousLinearMap.comp_id] using hcomp.fderiv
  · have hd' : ¬ DifferentiableAt ℝ (fun y ↦ g (y + δ)) x := fun hc ↦ by
      have hback : DifferentiableAt ℝ ((fun y ↦ g (y + δ)) ∘ fun z ↦ z - δ) (x + δ) :=
        DifferentiableAt.comp (x + δ) (by simpa [sub_add_cancel] using hc)
          (differentiableAt_id.sub_const δ)
      have heq : ((fun y ↦ g (y + δ)) ∘ fun z ↦ z - δ) = g := by ext z; simp [sub_add_cancel]
      exact hd (heq ▸ hback)
    rw [fderiv_zero_of_not_differentiableAt hd', fderiv_zero_of_not_differentiableAt hd]

private theorem fderiv_const_mul_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (g : E → ℝ) (x : E) : fderiv ℝ (fun y ↦ c * g y) x = c • fderiv ℝ g x := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hd : DifferentiableAt ℝ g x
    · exact (hd.hasFDerivAt.const_mul c).fderiv
    · have hd' : ¬ DifferentiableAt ℝ (fun y ↦ c * g y) x := fun hmul ↦
        hd (by simpa [inv_mul_cancel_left₀ hc] using hmul.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hd', fderiv_zero_of_not_differentiableAt hd,
        smul_zero]

section GeneralElasticity
variable {d : ℕ}

/-- Displacement Jacobian matrix $(\nabla \mathbf{u}(x))_{ij} = \partial_{x_j} u_i(x)$ of
$\mathbf{u} : \mathbb{R}^d \to \mathbb{R}^d$. -/
def dispJacobianMat (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1)
theorem dispJacobianMat_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : dispJacobianMat u x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := rfl
@[simp, grind =] theorem dispJacobianMat_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    dispJacobianMat u x i j = fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := rfl

/-- Linearized symmetric strain matrix $\varepsilon(\mathbf{u}) = \frac{1}{2}(\nabla \mathbf{u} +
\nabla \mathbf{u}^{\mathsf{T}})$. -/
def elasticStrainMat (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (dispJacobianMat u x + (dispJacobianMat u x)ᵀ)
theorem elasticStrainMat_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    elasticStrainMat u x = (1 / 2 : ℝ) • (dispJacobianMat u x + (dispJacobianMat u x)ᵀ) := rfl
@[simp, grind =] theorem elasticStrainMat_apply
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    elasticStrainMat u x i j =
      (1 / 2 : ℝ) * (dispJacobianMat u x i j + dispJacobianMat u x j i) := rfl

/-- Isotropic Hooke–Lamé Cauchy stress matrix $\sigma(\mathbf{u}) = \lambda\,\mathrm{tr}
(\varepsilon)\,I + 2\mu\,\varepsilon$. -/
def cauchyStressMat (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  lam • (Matrix.trace (elasticStrainMat u x)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    (2 * μ) • elasticStrainMat u x
theorem cauchyStressMat_def (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : cauchyStressMat lam μ u x =
      lam • (Matrix.trace (elasticStrainMat u x)) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 * μ) • elasticStrainMat u x := rfl
@[simp, grind =] theorem cauchyStressMat_apply (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    cauchyStressMat lam μ u x i j =
      lam * Matrix.trace (elasticStrainMat u x) * (1 : Matrix (Fin d) (Fin d) ℝ) i j +
        2 * μ * elasticStrainMat u x i j := by simp [cauchyStressMat_def, mul_assoc]

/-- Stress divergence vector $(\nabla \cdot \sigma(\mathbf{u}))_i(x) =
\sum_j \partial_{x_j} \sigma(\mathbf{u})_{ij}(x)$ in $\mathbb{R}^d$. -/
def stressDivVec (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    ∑ j : Fin d, fderiv ℝ (fun y ↦ cauchyStressMat lam μ u y i j) x (EuclideanSpace.single j 1)
theorem stressDivVec_def (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : stressDivVec lam μ u x = WithLp.toLp 2 fun i ↦
      ∑ j : Fin d,
        fderiv ℝ (fun y ↦ cauchyStressMat lam μ u y i j) x (EuclideanSpace.single j 1) := rfl
@[simp, grind =] theorem stressDivVec_apply (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    stressDivVec lam μ u x i =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ cauchyStressMat lam μ u y i j) x (EuclideanSpace.single j 1) :=
  rfl

@[simp, grind =] theorem elasticStrainMat_transpose
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (elasticStrainMat u x)ᵀ = elasticStrainMat u x := by ext i j; simp [add_comm]

/-- Symmetry of the linearized strain matrix $\varepsilon(\mathbf{u})(x)$. -/
theorem isSymm_elasticStrainMat (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (elasticStrainMat u x).IsSymm := elasticStrainMat_transpose u x

/-- The trace of the symmetric strain equals the trace of the displacement Jacobian. -/
@[simp, grind =] theorem trace_elasticStrainMat
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (elasticStrainMat u x) = Matrix.trace (dispJacobianMat u x) := by
  simp only [Matrix.trace, Matrix.diag_apply, elasticStrainMat_apply, ← Finset.mul_sum,
    Finset.sum_add_distrib]; ring

@[simp, grind =] theorem cauchyStressMat_transpose (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (cauchyStressMat lam μ u x)ᵀ = cauchyStressMat lam μ u x := by
  rw [cauchyStressMat_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul, elasticStrainMat_transpose]

/-- Symmetry of the isotropic Cauchy stress matrix $\sigma(\mathbf{u})(x)$. -/
theorem isSymm_cauchyStressMat (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (cauchyStressMat lam μ u x).IsSymm := cauchyStressMat_transpose lam μ u x

/-- Trace identity $\mathrm{tr}(\sigma(\mathbf{u})) = (d\lambda + 2\mu)\,\mathrm{tr}(\varepsilon)$.
-/
theorem trace_cauchyStressMat (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (cauchyStressMat lam μ u x) =
      ((d : ℝ) * lam + 2 * μ) * Matrix.trace (elasticStrainMat u x) := by
  simp only [Matrix.trace, Matrix.diag_apply, cauchyStressMat_apply, Matrix.one_apply_eq, mul_one,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]; ring

@[simp, grind =] theorem dispJacobianMat_smul (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    dispJacobianMat (c • u) x = c • dispJacobianMat u x := by
  ext i j; change fderiv ℝ (fun y ↦ c * u y i) x (EuclideanSpace.single j 1) = _
  rw [fderiv_const_mul_uncond]; simp

@[simp, grind =] theorem elasticStrainMat_smul (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    elasticStrainMat (c • u) x = c • elasticStrainMat u x := by
  rw [elasticStrainMat_def, elasticStrainMat_def, dispJacobianMat_smul, Matrix.transpose_smul,
    ← smul_add, smul_comm]
@[simp, grind =] theorem cauchyStressMat_smul (lam μ c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyStressMat lam μ (c • u) x = c • cauchyStressMat lam μ u x := by
  ext i j; rw [cauchyStressMat_apply, Matrix.smul_apply, cauchyStressMat_apply,
    elasticStrainMat_smul, Matrix.trace_smul, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]; ring
@[simp, grind =] theorem stressDivVec_smul (lam μ c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    stressDivVec lam μ (c • u) x = c • stressDivVec lam μ u x := by
  ext i; simp only [stressDivVec_apply, cauchyStressMat_smul, Matrix.smul_apply, smul_eq_mul,
    PiLp.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_const_mul_uncond]; simp

/-- Additivity of `dispJacobianMat` on differentiable vector fields. -/
theorem dispJacobianMat_add {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dispJacobianMat (u + v) x = dispJacobianMat u x + dispJacobianMat v x := by
  ext i j
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt.comp x hu
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt.comp x hv
  change fderiv ℝ (fun y ↦ u y i + v y i) x (EuclideanSpace.single j 1) = _
  rw [fderiv_fun_add hui hvi]; simp

/-- Additivity of `elasticStrainMat` on differentiable vector fields. -/
theorem elasticStrainMat_add {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    elasticStrainMat (u + v) x = elasticStrainMat u x + elasticStrainMat v x := by
  ext i j; simp only [elasticStrainMat_apply, dispJacobianMat_add hu hv, Matrix.add_apply]; ring

/-- Additivity of `cauchyStressMat` on differentiable vector fields. -/
theorem cauchyStressMat_add (lam μ : ℝ) {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    cauchyStressMat lam μ (u + v) x = cauchyStressMat lam μ u x + cauchyStressMat lam μ v x := by
  ext i j; rw [cauchyStressMat_apply, Matrix.add_apply, cauchyStressMat_apply,
    cauchyStressMat_apply, elasticStrainMat_add hu hv, Matrix.trace_add, Matrix.add_apply]; ring

@[simp] theorem dispJacobianMat_const (c x : EuclideanSpace ℝ (Fin d)) :
    dispJacobianMat (fun _ ↦ c) x = 0 := by ext i j; simp
@[simp] theorem elasticStrainMat_const (c x : EuclideanSpace ℝ (Fin d)) :
    elasticStrainMat (fun _ ↦ c) x = 0 := by ext i j; simp
@[simp] theorem cauchyStressMat_const (lam μ : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    cauchyStressMat lam μ (fun _ ↦ c) x = 0 := by ext i j; simp
@[simp] theorem stressDivVec_const (lam μ : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    stressDivVec lam μ (fun _ ↦ c) x = 0 := by ext i; simp

/-- The displacement Jacobian of an affine field $y \mapsto A y + c$ equals $A$ everywhere. -/
@[simp] theorem dispJacobianMat_toEuclideanLin_add_const (A : Matrix (Fin d) (Fin d) ℝ)
    (c x : EuclideanSpace ℝ (Fin d)) :
    dispJacobianMat (fun y ↦ Matrix.toEuclideanLin A y + c) x = A := by
  ext i j
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
      (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (Matrix.toEuclideanLin A y + c) i) =
      fun y ↦ L y + c i := rfl
  rw [dispJacobianMat_apply, hfun, (L.hasFDerivAt.add_const (c i)).fderiv]
  change (Matrix.toEuclideanLin A (EuclideanSpace.single j 1)) i = A i j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Vanishing of `elasticStrainMat` on $y \mapsto A y + c$ when $A^{\mathsf{T}} = -A$. -/
theorem elasticStrainMat_rigidMotion_eq_zero {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A)
    (c x : EuclideanSpace ℝ (Fin d)) :
    elasticStrainMat (fun y ↦ Matrix.toEuclideanLin A y + c) x = 0 := by
  rw [elasticStrainMat_def, dispJacobianMat_toEuclideanLin_add_const, hA, add_neg_cancel, smul_zero]

/-- Vanishing of `cauchyStressMat` on $y \mapsto A y + c$ when $A^{\mathsf{T}} = -A$. -/
theorem cauchyStressMat_rigidMotion_eq_zero (lam μ : ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ = -A) (c x : EuclideanSpace ℝ (Fin d)) :
    cauchyStressMat lam μ (fun y ↦ Matrix.toEuclideanLin A y + c) x = 0 := by
  rw [cauchyStressMat_def, elasticStrainMat_rigidMotion_eq_zero hA]; simp

/-- Vanishing of `stressDivVec` on $y \mapsto A y + c$ when $A^{\mathsf{T}} = -A$. -/
theorem stressDivVec_rigidMotion_eq_zero (lam μ : ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Aᵀ = -A) (c x : EuclideanSpace ℝ (Fin d)) :
    stressDivVec lam μ (fun y ↦ Matrix.toEuclideanLin A y + c) x = 0 := by
  ext i; rw [stressDivVec_apply]; simp_rw [cauchyStressMat_rigidMotion_eq_zero lam μ hA c]; simp

/-- Spatial translation covariance of `dispJacobianMat`. -/
@[simp] theorem dispJacobianMat_translate
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ x : EuclideanSpace ℝ (Fin d)) :
    dispJacobianMat (fun y ↦ u (y + δ)) x = dispJacobianMat u (x + δ) := by
  ext i j; rw [dispJacobianMat_apply, dispJacobianMat_apply,
    fderiv_comp_add_right_uncond (fun y ↦ u y i) δ x]
/-- Spatial translation covariance of `elasticStrainMat`. -/
@[simp] theorem elasticStrainMat_translate
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ x : EuclideanSpace ℝ (Fin d)) :
    elasticStrainMat (fun y ↦ u (y + δ)) x = elasticStrainMat u (x + δ) := by
  rw [elasticStrainMat_def, elasticStrainMat_def, dispJacobianMat_translate]
/-- Spatial translation covariance of `cauchyStressMat`. -/
@[simp] theorem cauchyStressMat_translate (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ x : EuclideanSpace ℝ (Fin d)) :
    cauchyStressMat lam μ (fun y ↦ u (y + δ)) x = cauchyStressMat lam μ u (x + δ) := by
  rw [cauchyStressMat_def, cauchyStressMat_def, elasticStrainMat_translate]
/-- Spatial translation covariance of `stressDivVec`. -/
@[simp] theorem stressDivVec_translate (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ x : EuclideanSpace ℝ (Fin d)) :
    stressDivVec lam μ (fun y ↦ u (y + δ)) x = stressDivVec lam μ u (x + δ) := by
  ext i; simp only [stressDivVec_apply, cauchyStressMat_translate]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_comp_add_right_uncond (fun y ↦ cauchyStressMat lam μ u y i j) δ x]

/-- **Lamé–Navier Differential Identity**: for every $C^2$ displacement field
$\mathbf{u} : \mathbb{R}^d \to \mathbb{R}^d$, $(\nabla \cdot \sigma(\mathbf{u}))_i(x) =
\mu\,\Delta u_i(x) + (\lambda + \mu)\,\partial_{x_i}(\nabla \cdot \mathbf{u})(x)$. -/
theorem stressDivVec_eq_lameNavier (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    stressDivVec lam μ u x i =
      μ * Laplacian.laplacian (fun y ↦ u y i) x +
        (lam + μ) * fderiv ℝ
          (fun y ↦ ∑ j : Fin d, fderiv ℝ (fun z ↦ u z j) y (EuclideanSpace.single j 1))
          x (EuclideanSpace.single i 1) := by
  have hu_comp : ∀ m : Fin d, ContDiff ℝ 2 (fun y ↦ u y m) := fun m ↦
    (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hu
  have hfd_cd : ∀ m : Fin d, ContDiff ℝ 1 (fderiv ℝ (fun y ↦ u y m)) := fun m ↦
    (hu_comp m).fderiv_right (m := 1) le_rfl
  have hpart_diff : ∀ (m k : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w m) z (EuclideanSpace.single k 1)) y :=
    fun m k y ↦ by
      change DifferentiableAt ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)) ∘
        fderiv ℝ (fun w ↦ u w m)) y
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).contDiff.comp
        (hfd_cd m)).differentiable one_ne_zero y
  have hswap : ∀ m j : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z m) y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z m) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := fun m j ↦ by
    have hfd_x := (hfd_cd m).differentiable one_ne_zero x
    have hL := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
      hfd_x.hasFDerivAt).fderiv
    have hR := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
      hfd_x.hasFDerivAt).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘
        fderiv ℝ (fun z ↦ u z m)) x (EuclideanSpace.single j 1) =
      fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘
        fderiv ℝ (fun z ↦ u z m)) x (EuclideanSpace.single i 1)
    rw [hL, hR]
    exact (((hu_comp m).contDiffAt (x := x)).isSymmSndFDerivAt (by simp))
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hdiv_diff : DifferentiableAt ℝ
      (fun y ↦ ∑ k : Fin d, fderiv ℝ (fun z ↦ u z k) y (EuclideanSpace.single k 1)) x :=
    DifferentiableAt.fun_sum fun k _ ↦ hpart_diff k k x
  have hterm : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ cauchyStressMat lam μ u y i j) x (EuclideanSpace.single j 1) =
        lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j *
          fderiv ℝ (fun y ↦ ∑ k : Fin d, fderiv ℝ (fun z ↦ u z k) y (EuclideanSpace.single k 1))
            x (EuclideanSpace.single j 1) +
        μ * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z i) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single j 1) +
        μ * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z j) y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) := fun j ↦ by
    set c_ij : ℝ := lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j
    have hfd_sum : HasFDerivAt (fun y ↦ cauchyStressMat lam μ u y i j) _ x :=
      ((hdiv_diff.hasFDerivAt.const_mul c_ij).fun_add
        (((hpart_diff i j x).hasFDerivAt.const_mul μ).fun_add
          ((hpart_diff j i x).hasFDerivAt.const_mul μ))).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by
          dsimp only [c_ij]
          rw [cauchyStressMat_apply, trace_elasticStrainMat, Matrix.trace]
          simp only [Matrix.diag_apply, dispJacobianMat_apply, elasticStrainMat_apply]; ring)
    rw [hfd_sum.fderiv, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hswap j j]; dsimp only [c_ij]; ring
  have hsum_one : ∑ j : Fin d,
      lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j *
        fderiv ℝ (fun y ↦ ∑ k : Fin d, fderiv ℝ (fun z ↦ u z k) y (EuclideanSpace.single k 1))
          x (EuclideanSpace.single j 1) =
      lam * fderiv ℝ (fun y ↦ ∑ k : Fin d, fderiv ℝ (fun z ↦ u z k) y (EuclideanSpace.single k 1))
        x (EuclideanSpace.single i 1) := by simp [Matrix.one_apply]
  have hlap : Laplacian.laplacian (fun y ↦ u y i) x =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z i) y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
      ((hfd_cd i).differentiable one_ne_zero x)]
    simp [EuclideanSpace.basisFun_apply]
  have hsum_div : fderiv ℝ
      (fun y ↦ ∑ j : Fin d, fderiv ℝ (fun z ↦ u z j) y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single i 1) =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z j) y (EuclideanSpace.single j 1))
        x (EuclideanSpace.single i 1) := by rw [fderiv_fun_sum fun j _ ↦ hpart_diff j j x]; simp
  rw [stressDivVec_apply, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hsum_one, ← Finset.mul_sum, ← Finset.mul_sum, ← hlap, ← hsum_div]; ring

/-- Pointwise isotropic linear elastic strain energy density
$W(\mathbf{u})(x) = \frac{1}{2} \sum_{i, j} \sigma(\mathbf{u})_{ij}(x)\,
\varepsilon(\mathbf{u})_{ij}(x)$. -/
def elasticEnergyDensity (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, cauchyStressMat lam μ u x i j * elasticStrainMat u x i j
theorem elasticEnergyDensity_def (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    elasticEnergyDensity lam μ u x =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        cauchyStressMat lam μ u x i j * elasticStrainMat u x i j := rfl

/-- Quadratic expansion $W(\mathbf{u})(x) = \frac{\lambda}{2}\,\mathrm{tr}(\varepsilon)^2 +
\mu \sum_{i, j} \varepsilon_{ij}^2$. -/
theorem elasticEnergyDensity_eq (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    elasticEnergyDensity lam μ u x =
      (lam / 2) * (Matrix.trace (elasticStrainMat u x)) ^ 2 +
        μ * ∑ i : Fin d, ∑ j : Fin d, (elasticStrainMat u x i j) ^ 2 := by
  have hdiag : ∑ i : Fin d, ∑ j : Fin d,
      (1 : Matrix (Fin d) (Fin d) ℝ) i j * elasticStrainMat u x i j =
      Matrix.trace (elasticStrainMat u x) := by
    simp [Matrix.one_apply, Matrix.trace, Matrix.diag_apply]
  have hpt : ∀ i j : Fin d, cauchyStressMat lam μ u x i j * elasticStrainMat u x i j =
      (lam * Matrix.trace (elasticStrainMat u x)) *
        ((1 : Matrix (Fin d) (Fin d) ℝ) i j * elasticStrainMat u x i j) +
      (2 * μ) * (elasticStrainMat u x i j) ^ 2 := fun i j ↦ by rw [cauchyStressMat_apply]; ring
  rw [elasticEnergyDensity_def]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hdiag]; ring

@[simp] theorem elasticEnergyDensity_translate (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (δ x : EuclideanSpace ℝ (Fin d)) :
    elasticEnergyDensity lam μ (fun y ↦ u (y + δ)) x = elasticEnergyDensity lam μ u (x + δ) := by
  simp only [elasticEnergyDensity_def, cauchyStressMat_translate, elasticStrainMat_translate]
@[simp] theorem elasticEnergyDensity_const (lam μ : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    elasticEnergyDensity lam μ (fun _ ↦ c) x = 0 := by simp [elasticEnergyDensity_def]

/-- Pointwise algebraic strain coercivity lower bound for `elasticEnergyDensity`. -/
theorem half_min_mul_sum_sq_le_elasticEnergyDensity (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * min (2 * μ) (2 * μ + (d : ℝ) * lam) *
        (∑ i : Fin d, ∑ j : Fin d, (elasticStrainMat u x i j) ^ 2) ≤
      elasticEnergyDensity lam μ u x := by
  set S : ℝ := ∑ i : Fin d, ∑ j : Fin d, (elasticStrainMat u x i j) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htr_le : (Matrix.trace (elasticStrainMat u x)) ^ 2 ≤ (d : ℝ) * S := by
    have hcs : (∑ i : Fin d, elasticStrainMat u x i i) ^ 2 ≤
        (d : ℝ) * ∑ i : Fin d, (elasticStrainMat u x i i) ^ 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ elasticStrainMat u x i i)
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
        (f := fun j : Fin d ↦ (elasticStrainMat u x i j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (Nat.cast_nonneg d))
  rw [elasticEnergyDensity_eq]
  rcases le_or_gt 0 lam with hlam | hlam
  · nlinarith [sq_nonneg (Matrix.trace (elasticStrainMat u x)),
      min_le_left (2 * μ) (2 * μ + (d : ℝ) * lam)]
  · nlinarith [mul_le_mul_of_nonpos_left htr_le hlam.le,
      min_le_right (2 * μ) (2 * μ + (d : ℝ) * lam)]

/-- **Strict Pointwise Positivity of Isotropic Strain Energy Density**: under $\mu > 0$ and
$2\mu + d\lambda > 0$, every nonzero strain state $\varepsilon(\mathbf{u})(x) \neq 0$ has
$0 < W(\mathbf{u})(x)$. -/
theorem elasticEnergyDensity_pos_of_ne_zero {lam μ : ℝ}
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hne : elasticStrainMat u x ≠ 0) :
    0 < elasticEnergyDensity lam μ u x := by
  have hex : ∃ i j : Fin d, elasticStrainMat u x i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hsum_pos : 0 < ∑ i : Fin d, ∑ j : Fin d, (elasticStrainMat u x i j) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hij)
      ((Finset.single_le_sum (f := fun j : Fin d ↦ (elasticStrainMat u x i₀ j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)).trans
        (Finset.single_le_sum (f := fun i : Fin d ↦ ∑ j : Fin d, (elasticStrainMat u x i j) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)))
  exact (mul_pos (mul_pos (by positivity) (lt_min (by linarith) hbulk)) hsum_pos).trans_le
    (half_min_mul_sum_sq_le_elasticEnergyDensity lam μ u x)

/-- **Sobolev $H^1(\Omega; \mathbb{R}^d)$ Strain Coercivity at $\lambda = 1, \mu = 1$**:
$2 \|\varepsilon(u)\|_{L^2(\Omega)}^2 \le a_{1, 1}(u, u)$, with equality to zero iff
$\varepsilon(u) = 0$. -/
theorem two_mul_norm_sobolevSymmStrainL_sq_le_isotropicElasticBilin_one_one
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    2 * ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 ≤ TauCeti.PDE.isotropicElasticBilin 1 1 u u ∧
      (TauCeti.PDE.isotropicElasticBilin 1 1 u u = 0 ↔ TauCeti.PDE.sobolevSymmStrainL u = 0) := by
  have hcoer := (TauCeti.PDE.isotropicElasticBilin_strain_coercive (d := d) (Ω := Ω)
    one_pos (by positivity : 0 < 2 * (1 : ℝ) + (d : ℝ) * 1)).2 u
  have hmin : min (2 * (1 : ℝ)) (2 * (1 : ℝ) + (d : ℝ) * 1) = 2 := by
    rw [min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) d])]; ring
  rw [hmin] at hcoer
  refine ⟨hcoer, ⟨fun h0 ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith) (sq_nonneg _))), fun h0 ↦ ?_⟩⟩
  rw [TauCeti.PDE.isotropicElasticBilin_apply, h0, inner_zero_left, mul_zero, zero_add]
  have hle := TauCeti.PDE.norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq u
  rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))),
    inner_zero_left, mul_zero]

end GeneralElasticity

/-- In spatial dimension $d = 2$, `elasticStrainMat` coincides with `TauCeti.PDE.symmStrainMat`. -/
theorem elasticStrainMat_two_eq_symmStrainMat
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    elasticStrainMat u x = TauCeti.PDE.symmStrainMat (dispJacobianMat u x) := by
  rw [elasticStrainMat_def, TauCeti.PDE.symmStrainMat_def]

/-- In spatial dimension $d = 2$, `cauchyStressMat` coincides with zero-pressure
`TauCeti.PDE.isotropicStressMat`. -/
theorem cauchyStressMat_two_eq_isotropicStressMat (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyStressMat lam μ u x =
      TauCeti.PDE.isotropicStressMat μ lam 0
        (TauCeti.PDE.symmStrainMat (dispJacobianMat u x)) := by
  ext i j; rw [cauchyStressMat_apply, elasticStrainMat_two_eq_symmStrainMat,
    TauCeti.PDE.isotropicStressMat_apply]; ring

/-- Strict strain-energy positivity at $\lambda = 1, \mu = 1$ ($d = 2$). -/
theorem elasticEnergyDensity_two_one_one_pos_of_ne_zero
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hne : elasticStrainMat u x ≠ 0) : 0 < elasticEnergyDensity 1 1 u x :=
  elasticEnergyDensity_pos_of_ne_zero one_pos (by norm_num) hne

/-- Two-dimensional isotropic linear elasticity benchmark BVP on $\Omega \subseteq \mathbb{R}^2$
with $\lambda = 1, \mu = 1$, $\mathbf{u} = (1, 0)$ on $\Gamma_1$, $\mathbf{u} = (-1, 0)$ on
$\Gamma_2$, and $\partial_n \mathbf{u} = 0$ on $\partial\Omega \setminus (\Gamma_1 \cup
\Gamma_2)$. -/
def IsElasticity2DSol (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (nOut u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ x ∈ Ω, stressDivVec 1 1 u x = 0) ∧ (∀ x ∈ Γ₁, u x = !₂[1, 0]) ∧
    (∀ x ∈ Γ₂, u x = !₂[-1, 0]) ∧
    (∀ x ∈ frontier Ω \ (Γ₁ ∪ Γ₂), ∀ i : Fin 2, ⟪gradient (fun y ↦ u y i) x, nOut x⟫_ℝ = 0)
theorem isElasticity2DSol_def (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (nOut u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsElasticity2DSol Ω Γ₁ Γ₂ nOut u =
      ((∀ x ∈ Ω, stressDivVec 1 1 u x = 0) ∧ (∀ x ∈ Γ₁, u x = !₂[1, 0]) ∧
        (∀ x ∈ Γ₂, u x = !₂[-1, 0]) ∧
        (∀ x ∈ frontier Ω \ (Γ₁ ∪ Γ₂),
          ∀ i : Fin 2, ⟪gradient (fun y ↦ u y i) x, nOut x⟫_ℝ = 0)) := rfl
@[simp, grind =] theorem isElasticity2DSol_iff {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {nOut u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsElasticity2DSol Ω Γ₁ Γ₂ nOut u ↔
      (∀ x ∈ Ω, stressDivVec 1 1 u x = 0) ∧ (∀ x ∈ Γ₁, u x = !₂[1, 0]) ∧
        (∀ x ∈ Γ₂, u x = !₂[-1, 0]) ∧
        (∀ x ∈ frontier Ω \ (Γ₁ ∪ Γ₂),
          ∀ i : Fin 2, ⟪gradient (fun y ↦ u y i) x, nOut x⟫_ℝ = 0) := Iff.rfl

/-- Spatial translation covariance of `IsElasticity2DSol`. -/
theorem isElasticity2DSol_translate (δ : EuclideanSpace ℝ (Fin 2))
    (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 2)))
    (nOut u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsElasticity2DSol ((fun x ↦ x + δ) '' Ω) ((fun x ↦ x + δ) '' Γ₁)
        ((fun x ↦ x + δ) '' Γ₂) (fun y ↦ nOut (y - δ)) (fun y ↦ u (y - δ)) ↔
      IsElasticity2DSol Ω Γ₁ Γ₂ nOut u := by
  let e := AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) δ
  obtain ⟨he, he_symm, he_lin⟩ := constVAdd_props δ
  have hfr : frontier ((fun x ↦ x + δ) '' Ω) \
      ((fun x ↦ x + δ) '' Γ₁ ∪ (fun x ↦ x + δ) '' Γ₂) =
      (fun x ↦ x + δ) '' (frontier Ω \ (Γ₁ ∪ Γ₂)) := by
    rw [← he]; change frontier (e.toHomeomorph '' Ω) \ (e '' Γ₁ ∪ e '' Γ₂) = _
    rw [← e.toHomeomorph.image_frontier Ω, ← image_union]
    exact (image_sdiff e.injective (frontier Ω) (Γ₁ ∪ Γ₂)).symm
  have hdiv : ∀ x : EuclideanSpace ℝ (Fin 2),
      stressDivVec 1 1 (fun y ↦ u (y - δ)) (x + δ) = stressDivVec 1 1 u x := fun x ↦ by
    have htr := stressDivVec_translate 1 1 (fun y ↦ u (y - δ)) δ x
    have hfun : (fun y ↦ u (y + δ - δ)) = u := by funext y; rw [add_sub_cancel_right]
    rwa [hfun, eq_comm] at htr
  have hgrad : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      gradient (fun y ↦ u (y - δ) i) (x + δ) = gradient (fun y ↦ u y i) x := fun x i ↦ by
    have hcomp : (fun y ↦ u (y - δ) i) = (fun y ↦ u y i) ∘ e.symm := by
      funext y; dsimp only [e, Function.comp_apply]; rw [congrFun he_symm y]
    rw [hcomp, gradient_comp_affineIsometryEquiv_symm, ← congrFun he x, e.symm_apply_apply,
      congrFun he_lin _, id_eq]
  rw [isElasticity2DSol_iff, isElasticity2DSol_iff, hfr]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact ⟨fun h x hx ↦ hdiv x ▸ h (x + δ) ⟨x, hx, rfl⟩,
      by rintro h _ ⟨x, hx, rfl⟩; rw [hdiv x]; exact h x hx⟩
  · exact ⟨fun h x hx ↦ by simpa [add_sub_cancel_right] using h (x + δ) ⟨x, hx, rfl⟩,
      by rintro h _ ⟨x, hx, rfl⟩; simpa [add_sub_cancel_right] using h x hx⟩
  · exact ⟨fun h x hx ↦ by simpa [add_sub_cancel_right] using h (x + δ) ⟨x, hx, rfl⟩,
      by rintro h _ ⟨x, hx, rfl⟩; simpa [add_sub_cancel_right] using h x hx⟩
  · exact ⟨fun h x hx i ↦ by
      have hy := h (x + δ) ⟨x, hx, rfl⟩ i; rwa [hgrad x i, add_sub_cancel_right] at hy,
      by rintro h _ ⟨x, hx, rfl⟩ i; rw [hgrad x i, add_sub_cancel_right]; exact h x hx i⟩

/-- Explicit planar uniaxial compressive displacement field $\mathbf{u}^*(x_0, x_1) =
(1 - 2 x_0, 0)$. -/
def planarUniaxialDisp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 - 2 * x 0, 0]
theorem planarUniaxialDisp_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarUniaxialDisp x = !₂[1 - 2 * x 0, 0] := rfl
@[simp, grind =] theorem planarUniaxialDisp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarUniaxialDisp x 0 = 1 - 2 * x 0 := rfl
@[simp, grind =] theorem planarUniaxialDisp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarUniaxialDisp x 1 = 0 := rfl

/-- Exact displacement Jacobian of `planarUniaxialDisp`: entry $(0, 0)$ equals $-2$. -/
theorem dispJacobianMat_planarUniaxialDisp (x : EuclideanSpace ℝ (Fin 2)) :
    dispJacobianMat planarUniaxialDisp x =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -2 else 0 := by
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - 2 * y 0)
      ((-2 : ℝ) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    (((hasFDerivAt_const (1 : ℝ) x).sub
      (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).const_mul
        2)).congr_fderiv (by ext v; simp))
  ext i j; fin_cases i <;> fin_cases j <;> simp [dispJacobianMat_apply, hf0.fderiv]

/-- Exact symmetric strain matrix of `planarUniaxialDisp`: entry $(0, 0)$ equals $-2$. -/
theorem elasticStrainMat_planarUniaxialDisp (x : EuclideanSpace ℝ (Fin 2)) :
    elasticStrainMat planarUniaxialDisp x =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -2 else 0 := by
  ext i j; rw [elasticStrainMat_apply, dispJacobianMat_planarUniaxialDisp]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Exact Cauchy stress matrix of `planarUniaxialDisp` at $\lambda = 1, \mu = 1$. -/
theorem cauchyStressMat_one_one_planarUniaxialDisp (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyStressMat 1 1 planarUniaxialDisp x =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -6 else if i = 1 ∧ j = 1 then -2 else 0 := by
  have htr : Matrix.trace (elasticStrainMat planarUniaxialDisp x) = -2 := by
    rw [Matrix.trace, Fin.sum_univ_two, elasticStrainMat_planarUniaxialDisp]; simp
  ext i j; rw [cauchyStressMat_apply, htr, elasticStrainMat_planarUniaxialDisp]
  fin_cases i <;> fin_cases j <;> norm_num

@[simp, grind =] theorem stressDivVec_one_one_planarUniaxialDisp (x : EuclideanSpace ℝ (Fin 2)) :
    stressDivVec 1 1 planarUniaxialDisp x = 0 := by
  ext i; rw [stressDivVec_apply]; simp_rw [cauchyStressMat_one_one_planarUniaxialDisp]; simp

/-- Exact strain energy density $W_{1, 1}(\mathbf{u}^*)(x) = 6$. -/
@[simp, grind =] theorem elasticEnergyDensity_one_one_planarUniaxialDisp
    (x : EuclideanSpace ℝ (Fin 2)) : elasticEnergyDensity 1 1 planarUniaxialDisp x = 6 := by
  have htr : Matrix.trace (elasticStrainMat planarUniaxialDisp x) = -2 := by
    rw [Matrix.trace, Fin.sum_univ_two, elasticStrainMat_planarUniaxialDisp]; simp
  rw [elasticEnergyDensity_eq, htr, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, elasticStrainMat_planarUniaxialDisp, Matrix.of_apply]; norm_num

/-- **Non-Degenerate 2D Linear Elasticity Benchmark Solution**: on $\Omega = (0, 1)^2$ with
$\Gamma_1 = \{x \in \partial\Omega \mid x_0 = 0\}$, $\Gamma_2 = \{x \in \partial\Omega \mid
x_0 = 1\}$, and $n_{\mathrm{out}}(x) = (0, \pm 1)$, `planarUniaxialDisp` solves `IsElasticity2DSol`
with $\varepsilon_{00} = -2$, $\sigma_{00} = -6$, $\sigma_{11} = -2$, and
$W_{1, 1}(\mathbf{u}^*)(x) = 6 > 0$. -/
theorem isElasticity2DSol_planarUniaxialDisp :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo (0 : ℝ) 1 ∧ x 1 ∈ Ioo (0 : ℝ) 1}
    let Γ₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ frontier Ω | x 0 = 0}
    let Γ₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ frontier Ω | x 0 = 1}
    let nOut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[0, if x 1 ≤ (1 / 2 : ℝ) then -1 else 1]
    Γ₁.Nonempty ∧ Γ₂.Nonempty ∧ (frontier Ω \ (Γ₁ ∪ Γ₂)).Nonempty ∧
      (∀ x, ‖nOut x‖ = 1) ∧ IsElasticity2DSol Ω Γ₁ Γ₂ nOut planarUniaxialDisp ∧
      (∀ x, elasticStrainMat planarUniaxialDisp x ≠ 0 ∧
        elasticStrainMat planarUniaxialDisp x 0 0 = -2 ∧
        cauchyStressMat 1 1 planarUniaxialDisp x ≠ 0 ∧
        cauchyStressMat 1 1 planarUniaxialDisp x 0 0 = -6 ∧
        cauchyStressMat 1 1 planarUniaxialDisp x 1 1 = -2 ∧
        elasticEnergyDensity 1 1 planarUniaxialDisp x = 6 ∧
        0 < elasticEnergyDensity 1 1 planarUniaxialDisp x) := by
  intro Ω Γ₁ Γ₂ nOut
  have hΩ_eq : Ω = TauCeti.openPolyhedron (TauCeti.unitCubeNormal 2)
      (TauCeti.unitCubeThreshold 2) := by
    rw [TauCeti.openPolyhedron_unitCube]; ext x; simp [Ω, Fin.forall_fin_two]
  have hfr_eq : frontier Ω =
      {x : EuclideanSpace ℝ (Fin 2) | (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1)} \ Ω := by
    have hcl : closure Ω =
        {x : EuclideanSpace ℝ (Fin 2) | (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1)} := by
      rw [hΩ_eq, TauCeti.closure_openPolyhedron_eq_closedPolyhedron
        (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 2).1,
        TauCeti.closedPolyhedron_unitCube]
      ext x; simp [Fin.forall_fin_two]
    have hop : IsOpen Ω := by rw [hΩ_eq]; exact TauCeti.isOpen_openPolyhedron _ _
    rw [hop.frontier_eq, hcl]
  have hΓ₁_ne : Γ₁.Nonempty :=
    ⟨!₂[0, 1 / 2], by rw [show Γ₁ = _ from rfl, mem_sep_iff, hfr_eq]; simp [Ω]; norm_num⟩
  have hΓ₂_ne : Γ₂.Nonempty :=
    ⟨!₂[1, 1 / 2], by rw [show Γ₂ = _ from rfl, mem_sep_iff, hfr_eq]; simp [Ω]; norm_num⟩
  have hfree_ne : (frontier Ω \ (Γ₁ ∪ Γ₂)).Nonempty :=
    ⟨!₂[1 / 2, 0], by
      change !₂[1 / 2, 0] ∈ frontier Ω ∧ ¬ (!₂[1 / 2, 0] ∈ Γ₁ ∨ !₂[1 / 2, 0] ∈ Γ₂)
      rw [hfr_eq]; simp [Γ₁, Γ₂, Ω]; norm_num⟩
  have hnOut_norm : ∀ x, ‖nOut x‖ = 1 := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [nOut]; split_ifs <;> norm_num
  have hg0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ planarUniaxialDisp y 0) x = !₂[-2, 0] :=
    fun x ↦ by
      have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - 2 * y 0)
          (InnerProductSpace.toDual ℝ _ (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2))) x := by
        have h1 := (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)
        refine ((hasFDerivAt_const (1 : ℝ) x).sub (h1.const_mul 2)).congr_fderiv ?_
        ext v; simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
      exact HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr hf)
  have hg1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ planarUniaxialDisp y 1) x = 0 := fun x ↦ by
    change gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x = 0
    exact HasGradientAt.gradient (hasGradientAt_const x 0)
  have hsol : IsElasticity2DSol Ω Γ₁ Γ₂ nOut planarUniaxialDisp := by
    refine ⟨fun x _ ↦ stressDivVec_one_one_planarUniaxialDisp x,
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun x _ i ↦ ?_⟩
    · ext k; fin_cases k <;> simp [planarUniaxialDisp_def, hx.2]
    · ext k; fin_cases k <;> norm_num [planarUniaxialDisp_def, hx.2]
    · fin_cases i
      · rw [Fin.zero_eta, hg0 x, PiLp.inner_apply, Fin.sum_univ_two]; simp [nOut]
      · rw [Fin.mk_one, hg1 x, inner_zero_left]
  refine ⟨hΓ₁_ne, hΓ₂_ne, hfree_ne, hnOut_norm, hsol, fun x ↦ ?_⟩
  have hε00 : elasticStrainMat planarUniaxialDisp x 0 0 = -2 := by
    rw [elasticStrainMat_planarUniaxialDisp]; simp
  have hσ00 : cauchyStressMat 1 1 planarUniaxialDisp x 0 0 = -6 := by
    rw [cauchyStressMat_one_one_planarUniaxialDisp]; simp
  have hσ11 : cauchyStressMat 1 1 planarUniaxialDisp x 1 1 = -2 := by
    rw [cauchyStressMat_one_one_planarUniaxialDisp]; simp
  have hε_ne : elasticStrainMat planarUniaxialDisp x ≠ 0 := fun h0 ↦ by
    have : elasticStrainMat planarUniaxialDisp x 0 0 = 0 := by rw [h0]; rfl
    linarith
  have hσ_ne : cauchyStressMat 1 1 planarUniaxialDisp x ≠ 0 := fun h0 ↦ by
    have : cauchyStressMat 1 1 planarUniaxialDisp x 0 0 = 0 := by rw [h0]; rfl
    linarith
  exact ⟨hε_ne, hε00, hσ_ne, hσ00, hσ11, elasticEnergyDensity_one_one_planarUniaxialDisp x,
    elasticEnergyDensity_two_one_one_pos_of_ne_zero hε_ne⟩

end LinearElasticity

/-! ### Section 3: Channel Electrostatic Potentials and Joint 2D/3D Cross-Module Synthesis -/

section CrossModuleSynthesis

/-- Explicit linear channel electrostatic potential $V(x) = (V_0 / L)\,x_0$ on $\mathbb{R}^d$. -/
def channelElectrostaticPotential (d : ℕ) [NeZero d] (V₀ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (V₀ / L) * x 0
theorem channelElectrostaticPotential_def (d : ℕ) [NeZero d] (V₀ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    channelElectrostaticPotential d V₀ L x = (V₀ / L) * x 0 := rfl
@[simp, grind =] theorem channelElectrostaticPotential_apply (d : ℕ) [NeZero d] (V₀ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    channelElectrostaticPotential d V₀ L x = (V₀ / L) * x 0 := rfl

/-- `channelElectrostaticPotential` coincides with `affinePotential ((V₀ / L) • e_0) 0`. -/
theorem channelElectrostaticPotential_eq_affinePotential (d : ℕ) [NeZero d] (V₀ L : ℝ) :
    channelElectrostaticPotential d V₀ L =
      affinePotential ((V₀ / L) • EuclideanSpace.single 0 1) 0 := by
  funext x; simp [channelElectrostaticPotential_apply, affinePotential_apply, inner_smul_left,
    EuclideanSpace.inner_single_left]

/-- Smoothness of `channelElectrostaticPotential` of arbitrary order $n$. -/
theorem contDiff_channelElectrostaticPotential {n : WithTop ℕ∞} (d : ℕ) [NeZero d] (V₀ L : ℝ) :
    ContDiff ℝ n (channelElectrostaticPotential d V₀ L) := by
  rw [channelElectrostaticPotential_eq_affinePotential]; exact contDiff_affinePotential _ _

@[simp] theorem laplacian_channelElectrostaticPotential (d : ℕ) [NeZero d] (V₀ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (channelElectrostaticPotential d V₀ L) x = 0 := by
  rw [channelElectrostaticPotential_eq_affinePotential, laplacian_affinePotential, Pi.zero_apply]

@[simp] theorem gradient_channelElectrostaticPotential (d : ℕ) [NeZero d] (V₀ L : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (channelElectrostaticPotential d V₀ L) x =
      (V₀ / L) • EuclideanSpace.single 0 1 := by
  let w : EuclideanSpace ℝ (Fin d) := (V₀ / L) • EuclideanSpace.single 0 1
  have hfun : channelElectrostaticPotential d V₀ L = fun y ↦ ⟪w, y⟫_ℝ := by
    funext y; simp [w, channelElectrostaticPotential_apply, inner_smul_left,
      EuclideanSpace.inner_single_left]
  rw [hfun]
  exact HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ w).hasFDerivAt)

/-- When $V_0 \neq 0$ and $L \neq 0$, `channelElectrostaticPotential d V₀ L` has nonvanishing
gradient everywhere on $\mathbb{R}^d$. -/
theorem gradient_channelElectrostaticPotential_ne_zero (d : ℕ) [NeZero d] {V₀ L : ℝ}
    (hV₀ : V₀ ≠ 0) (hL : L ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (channelElectrostaticPotential d V₀ L) x ≠ 0 := by
  rw [gradient_channelElectrostaticPotential]; intro h0
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h0
  simp [div_ne_zero hV₀ hL] at hcoord

/-- `simplexMeshGradKernel d` recovers the exact constant gradient $(V_0 / L)\,e_0$ of
`channelElectrostaticPotential d V₀ L`. -/
theorem simplexMeshGradKernel_channelElectrostaticPotential (d : ℕ) [NeZero d] (V₀ L : ℝ) :
    simplexMeshGradKernel d (sampleNodes (simplexNodes d)
      (channelElectrostaticPotential d V₀ L)) = fun _ ↦ (V₀ / L) • EuclideanSpace.single 0 1 := by
  have hfun : channelElectrostaticPotential d V₀ L =
      fun y ↦ ⟪(V₀ / L) • EuclideanSpace.single 0 1, y⟫_ℝ := by
    funext y; simp [channelElectrostaticPotential_apply, inner_smul_left,
      EuclideanSpace.inner_single_left]
  rw [hfun]; exact simplexMeshGradKernel_inner d _

/-- Outward unit normal vector field on the lateral (non-$x_0$) boundary facets of $(0, 1)^d$
($d \ge 2$), equal to $\pm e_m$ on each lateral facet $x_m \in \{0, 1\}$ ($m \neq 0$) and
orthogonal to $e_0$ everywhere. -/
def unitCubeLateralNormal {d : ℕ} [NeZero d] (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact match (Finset.univ.filter (fun m : Fin d ↦ m ≠ 0 ∧ (x m ≤ 0 ∨ 1 ≤ x m))).min with
    | none => EuclideanSpace.single ⟨1, by omega⟩ 1
    | some m => if 1 ≤ x m then EuclideanSpace.single m 1 else -EuclideanSpace.single m 1

theorem unitCubeLateralNormal_def {d : ℕ} [NeZero d] (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    unitCubeLateralNormal hd x = by
      classical
      exact match (Finset.univ.filter (fun m : Fin d ↦ m ≠ 0 ∧ (x m ≤ 0 ∨ 1 ≤ x m))).min with
        | none => EuclideanSpace.single ⟨1, by omega⟩ 1
        | some m =>
          if 1 ≤ x m then EuclideanSpace.single m 1 else -EuclideanSpace.single m 1 := rfl

@[simp] theorem norm_unitCubeLateralNormal {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) : ‖unitCubeLateralNormal hd x‖ = 1 := by
  classical
  dsimp only [unitCubeLateralNormal]
  rcases (Finset.univ.filter (fun m : Fin d ↦ m ≠ 0 ∧ (x m ≤ 0 ∨ 1 ≤ x m))).min with _ | m
  · simp
  · dsimp only; split_ifs <;> simp

@[simp] theorem unitCubeLateralNormal_apply_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) : unitCubeLateralNormal hd x 0 = 0 := by
  classical
  dsimp only [unitCubeLateralNormal]
  rcases hmin : (Finset.univ.filter (fun m : Fin d ↦ m ≠ 0 ∧ (x m ≤ 0 ∨ 1 ≤ x m))).min with _ | m
  · have hk₁ : (0 : Fin d) ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this
    dsimp only; simp [hk₁]
  · have hm : (0 : Fin d) ≠ m := ((Finset.mem_filter.mp (Finset.mem_of_min hmin)).2.1).symm
    dsimp only; split_ifs <;> simp [hm]

private theorem volume_polyhedronBox_zero_one (d : ℕ) :
    volume (TauCeti.polyhedronBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  have hpi : (TauCeti.polyhedronBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d))) = (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Ioo (0 : ℝ) 1) := by ext y; simp [TauCeti.coe_polyhedronBox]
  rw [hpi, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]; simp

private theorem unitBox_electrostatic_core {d : ℕ} [NeZero d] (hd : 2 ≤ d) (V₀ : ℝ) :
    let ν := TauCeti.polyhedronBoxNormal (ι := Fin d)
    let c := TauCeti.polyhedronBoxThreshold (0 : Fin d → ℝ) (1 : Fin d → ℝ)
    let Ω : Set (EuclideanSpace ℝ (Fin d)) :=
      (TauCeti.polyhedronBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)))
    let VStar := channelElectrostaticPotential d V₀ 1
    IsMixedElectrostaticSol Ω (TauCeti.polyhedronFacet ν c (Sum.inr 0))
        (TauCeti.polyhedronFacet ν c (Sum.inl 0)) (unitCubeLateralNormal hd) V₀ VStar ∧
      dirichletEnergyIntegral Ω VStar = V₀ ^ 2 ∧
      IsLagrangianSaddlePointOn {u | ContDiff ℝ 1 u} Set.univ
        (polyhedronBoundaryLagrangian ν c {Sum.inl 0, Sum.inr 0} VStar) VStar
        (fun i x ↦ -2 * ⟪gradient VStar x, ν i⟫_ℝ) := by
  intro ν c Ω VStar
  have hΩ_poly : TauCeti.openPolyhedron ν c = Ω := TauCeti.openPolyhedron_polyhedronBox _ _
  have hsol : IsMixedElectrostaticSol Ω (TauCeti.polyhedronFacet ν c (Sum.inr 0))
      (TauCeti.polyhedronFacet ν c (Sum.inl 0)) (unitCubeLateralNormal hd) V₀ VStar := by
    refine ⟨fun x _ ↦ laplacian_channelElectrostaticPotential d V₀ 1 x,
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
    · have hx0 : x 0 = 0 := by
        simpa [ν, c, EuclideanSpace.inner_single_right] using
          (TauCeti.mem_polyhedronFacet_iff.mp hx).2
      simp [VStar, hx0]
    · have hx1 : x 0 = 1 := by
        simpa [ν, c, EuclideanSpace.inner_single_right] using
          (TauCeti.mem_polyhedronFacet_iff.mp hx).2
      simp [VStar, hx1]
    · rw [gradient_channelElectrostaticPotential, real_inner_smul_left,
        EuclideanSpace.inner_single_left, unitCubeLateralNormal_apply_zero, mul_zero, mul_zero]
  have henergy : dirichletEnergyIntegral Ω VStar = V₀ ^ 2 := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d), ‖gradient VStar x‖ ^ 2 = V₀ ^ 2 := fun x ↦ by
      rw [gradient_channelElectrostaticPotential, div_one, norm_smul, PiLp.norm_single, norm_one,
        mul_one, Real.norm_eq_abs, sq_abs]
    rw [dirichletEnergyIntegral_def]; simp_rw [hpt]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_polyhedronBox_zero_one,
      ENNReal.toReal_one, one_mul]
  have hbc_N : ∀ i, i ∉ ({Sum.inl 0, Sum.inr 0} : Finset (Fin d ⊕ Fin d)) →
      ∀ x ∈ TauCeti.polyhedronFacet ν c i, ⟪gradient VStar x, ν i⟫_ℝ = 0 := fun i hi x _ ↦ by
    rw [gradient_channelElectrostaticPotential, real_inner_smul_left]
    rcases i with m | m
    · have hm : m ≠ 0 := fun h ↦ hi (by simp [h])
      simp [ν, EuclideanSpace.inner_single_left, hm.symm]
    · have hm : m ≠ 0 := fun h ↦ hi (by simp [h])
      simp [ν, EuclideanSpace.inner_single_left, hm.symm]
  exact ⟨hsol, henergy, isLagrangianSaddlePointOn_polyhedronBoundaryLagrangian
    TauCeti.norm_polyhedronBoxNormal TauCeti.pairwise_ne_polyhedronBoxNormal c
    (hΩ_poly ▸ TauCeti.isBounded_polyhedronBox _ _) {Sum.inl 0, Sum.inr 0}
    (contDiff_channelElectrostaticPotential d V₀ 1)
    (fun x _ ↦ laplacian_channelElectrostaticPotential d V₀ 1 x) (fun _ _ _ _ ↦ rfl) hbc_N⟩

/-- Canonical Sobolev $W^{1,2}(B(0, 1))$ lift of `channelElectrostaticPotential d V₀ L` on
$B(0, 1) \subseteq \mathbb{R}^d$. -/
def channelPotentialBallW12 (d : ℕ) [NeZero d] (V₀ L : ℝ) :
    TauCeti.W1p volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin d))) 2 :=
  (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (Omega := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) (mu := volume) (p := 2) Metric.isBounded_ball
    ((V₀ / L) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))).choose

/-- Almost everywhere on $B(0, 1)$, `W1p.value (channelPotentialBallW12 d V₀ L)` agrees with
`channelElectrostaticPotential d V₀ L`. -/
theorem value_channelPotentialBallW12_ae (d : ℕ) [NeZero d] (V₀ L : ℝ) :
    TauCeti.W1p.value (channelPotentialBallW12 d V₀ L) =ᵐ[
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      channelElectrostaticPotential d V₀ L :=
  (TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (Omega := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) (mu := volume) (p := 2) Metric.isBounded_ball
    ((V₀ / L) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))).choose_spec.1

/-- Almost everywhere on $B(0, 1)$, `W1p.gradient (channelPotentialBallW12 d V₀ L)` equals
$(V_0 / L)\,e_0$. -/
theorem gradient_channelPotentialBallW12_ae (d : ℕ) [NeZero d] (V₀ L : ℝ) :
    TauCeti.W1p.gradient (channelPotentialBallW12 d V₀ L) =ᵐ[
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun _ ↦ (V₀ / L) • EuclideanSpace.single 0 1 := by
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      ((V₀ / L) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) =
      (V₀ / L) • EuclideanSpace.single 0 1 := ext_inner_right ℝ fun y ↦ by
    rw [InnerProductSpace.toDual_symm_apply, smul_apply, smul_eq_mul, real_inner_smul_left,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul]; rfl
  exact ((TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (Omega := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) (mu := volume) (p := 2) Metric.isBounded_ball
    ((V₀ / L) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))).choose_spec.2).trans
    (Eventually.of_forall fun _ ↦ hdual)

private theorem gradient_restrictL_ofTestFunction_ball_ae {d : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    TauCeti.W1p.gradient
      (TauCeti.W1p.restrictL (le_top : B ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
  intro B
  refine (TauCeti.W1p.gradient_restrictL_ae (le_top : B ≤ ⊤) _).trans ?_
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
  exact (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).filter_mono
    (ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.2 (le_top : B ≤ ⊤)) le_rfl))

private theorem isLagrangianSaddlePoint_neg_two_smul {U Λ : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
    {a : U →L[ℝ] U →L[ℝ] ℝ} (hsym : ∀ u v : U, a u v = a v u) (hpsd : ∀ w : U, 0 ≤ a w w)
    {γ_D : U →L[ℝ] Λ} {uTrue : U} (hibp : a uTrue = (innerSL ℝ (γ_D uTrue)).comp γ_D) :
    IsLagrangianSaddlePoint (abstractBoundaryLagrangian a γ_D (γ_D uTrue))
      uTrue ((-2 : ℝ) • γ_D uTrue) := by
  rw [isLagrangianSaddlePoint_abstractBoundaryLagrangian_iff hsym hpsd]
  refine ⟨?_, rfl⟩; ext v
  have hv : a uTrue v = ⟪γ_D uTrue, γ_D v⟫_ℝ := DFunLike.congr_fun hibp v
  rw [zero_apply, lagrangianPrimalDeriv_apply, hv, real_inner_smul_left]; ring

/-- **Exact Zero Hybrid Cost of `channelPotentialBallW12` on the Unit Ball**: on
$B(0, 1) \subseteq \mathbb{R}^d$ ($d \ge 2$), with $g_D = \gamma_{\partial B} u_{\mathrm{true}}$
and $\lambda_{\mathrm{ball}} = -2 g_D$, `channelPotentialBallW12 d V₀ L` achieves
`sobolevHybridCost = 0`, with strictly positive Dirichlet energy and zero-prediction cost whenever
$V_0 \neq 0$ and $L \neq 0$. -/
theorem sobolevHybridCost_channelPotentialBallW12_eq_zero {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (hLip : IsBoundedLipschitzDomain (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    {V₀ L : ℝ} (hV₀ : V₀ ≠ 0) (hL : L ≠ 0) :
    let hd₀ : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
    let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let Γ_D := frontier (B : Set (EuclideanSpace ℝ (Fin d)))
    let uTrue := channelPotentialBallW12 d V₀ L
    let g_D := TauCeti.PDE.partialBoundaryTraceL hd₀ hLip Γ_D uTrue
    0 < TauCeti.PDE.dirichletEnergyForm B uTrue uTrue ∧
      sobolevHybridCost hd₀ hLip Γ_D g_D uTrue uTrue ((-2 : ℝ) • g_D) = 0 ∧
      0 < sobolevHybridCost hd₀ hLip Γ_D g_D uTrue 0 0 := by
  intro hd₀ B Γ_D uTrue g_D
  set VStar := channelElectrostaticPotential d V₀ L
  have hSmooth : TauCeti.PDE.IsSmoothBoundedDomain (B : Set (EuclideanSpace ℝ (Fin d))) :=
    TauCeti.PDE.isSmoothBoundedDomain_ball 0 zero_lt_one
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) * (1 / 2 : ℝ)
  have hρ_cd : ContDiff ℝ ∞ ρ := (contDiff_const.sub (contDiff_norm_sq ℝ)).mul contDiff_const
  have hρ_grad : ∀ x : EuclideanSpace ℝ (Fin d), gradient ρ x = -x := fun x ↦
    HasGradientAt.gradient <| hasGradientAt_iff_hasFDerivAt.mpr <|
      (((hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_norm_sq x)).mul_const
        (1 / 2 : ℝ)).congr_fderiv (by ext v; simp)
  have hρ_pos : ∀ x ∈ (B : Set (EuclideanSpace ℝ (Fin d))), 0 < ρ x := fun x hx ↦ by
    have hlt : ‖x‖ < 1 := by simpa [B] using hx
    dsimp [ρ]; nlinarith [norm_nonneg x]
  have hρ_zero : ∀ x ∈ Γ_D, ρ x = 0 := fun x hx ↦ by
    have h1 : ‖x‖ = 1 := by
      simpa [Γ_D, B, frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero] using hx
    simp [ρ, h1]
  have hρ_norm : ∀ x ∈ Γ_D, ‖gradient ρ x‖ = 1 := fun x hx ↦ by
    rw [hρ_grad, norm_neg]
    simpa [Γ_D, B, frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero] using hx
  let Φ₁ : TauCeti.W1p volume B 2 →L[ℝ] ℝ := TauCeti.PDE.dirichletEnergyForm B uTrue
  let Φ₂ : TauCeti.W1p volume B 2 →L[ℝ] ℝ :=
    (innerSL ℝ g_D).comp (TauCeti.PDE.partialBoundaryTraceL hd₀ hLip Γ_D)
  have hsurf_eq : ((TauCeti.PDE.euclideanSurfaceMeasure
      (B : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D) =
      TauCeti.PDE.surfaceMeasure (B : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ← TauCeti.PDE.surfaceMeasure_def,
      Measure.restrict_eq_self_of_ae_mem (TauCeti.PDE.ae_surfaceMeasure_frontier _)]
  have hgD_ae : (g_D : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (TauCeti.PDE.euclideanSurfaceMeasure (B : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D]
      VStar :=
    (TauCeti.PDE.partialBoundaryTraceL_ae_eq hd₀ hLip Γ_D uTrue).trans
      (ae_restrict_of_ae (TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd₀ hLip
        (contDiff_channelElectrostaticPotential (n := 1) d V₀ L).continuous.continuousOn
        (value_channelPotentialBallW12_ae d V₀ L)))
  have hΦ_eq : Φ₁ = Φ₂ := by
    refine DFunLike.coe_injective
      ((TauCeti.PDE.denseRange_restrictL_ofTestFunctionₗ_smoothDomain hd hSmooth).equalizer
        Φ₁.continuous Φ₂.continuous (funext fun φ ↦ ?_))
    dsimp only [Function.comp_apply]
    set vφ := TauCeti.W1p.restrictL (le_top : B ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have hlhs : Φ₁ vφ = ∫ x in (B : Set _),
        ⟪gradient VStar x, gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
      dsimp only [Φ₁]; rw [TauCeti.PDE.dirichletEnergyForm_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [gradient_channelPotentialBallW12_ae d V₀ L,
        gradient_restrictL_ofTestFunction_ball_ae φ] with x hx1 hx2
      rw [hx1, hx2, gradient_channelElectrostaticPotential]
    have hvφ_tr : (TauCeti.PDE.partialBoundaryTraceL hd₀ hLip Γ_D vφ :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        (TauCeti.PDE.euclideanSurfaceMeasure (B : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ_D]
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      (TauCeti.PDE.partialBoundaryTraceL_ae_eq hd₀ hLip Γ_D vφ).trans
        (ae_restrict_of_ae (TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd₀ hLip
          φ.continuous.continuousOn
          (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (le_top : B ≤ ⊤)
            (p := 2) φ)))
    have hrhs : Φ₂ vφ = ∫ x, VStar x * φ x ∂(TauCeti.PDE.surfaceMeasure (B : Set _)) := by
      dsimp only [Φ₂]
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def, ← hsurf_eq]
      refine integral_congr_ae ?_
      filter_upwards [hgD_ae, hvφ_tr] with x hx1 hx2
      simp [RCLike.inner_apply, hx1, hx2, mul_comm]
    have hgreen := TauCeti.PDE.greenFirstIdentity hd hSmooth hρ_cd hρ_pos hρ_zero hρ_norm
      (contDiff_channelElectrostaticPotential d V₀ L) (φ.contDiff.of_le (by simp))
    have hlap0 : ∫ x in (B : Set _), Laplacian.laplacian VStar x * φ x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
        rw [laplacian_channelElectrostaticPotential, zero_mul]
    have hbd_eq : (∫ x, φ x * ⟪gradient VStar x, gradient ρ x⟫_ℝ
        ∂(TauCeti.PDE.surfaceMeasure (B : Set _))) =
        -(∫ x, VStar x * φ x ∂(TauCeti.PDE.surfaceMeasure (B : Set _))) := by
      rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [VStar]
      rw [gradient_channelElectrostaticPotential, hρ_grad, inner_neg_right, real_inner_smul_left,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul,
        channelElectrostaticPotential_apply]; ring
    rw [hlhs, hrhs]; linarith [hgreen, hlap0, hbd_eq]
  have henergy_pos : 0 < TauCeti.PDE.dirichletEnergyForm B uTrue uTrue := by
    rw [TauCeti.PDE.dirichletEnergyForm_self,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq uTrue]
    have hae : (fun x ↦ ‖TauCeti.W1p.gradient uTrue x‖ ^ 2) =ᵐ[volume.restrict (B : Set _)]
        fun _ ↦ (V₀ / L) ^ 2 := by
      filter_upwards [gradient_channelPotentialBallW12_ae d V₀ L] with x hx
      rw [hx, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne) (sq_pos_of_ne_zero (div_ne_zero hV₀ hL))
  have hpsd : ∀ w : TauCeti.W1p volume B 2, 0 ≤ TauCeti.PDE.dirichletEnergyForm B w w := fun w ↦ by
    rw [TauCeti.PDE.dirichletEnergyForm_self]; exact sq_nonneg _
  have hsaddle := isLagrangianSaddlePoint_neg_two_smul (TauCeti.PDE.dirichletEnergyForm_symm B)
    hpsd hΦ_eq
  have hcost0 : sobolevHybridCost hd₀ hLip Γ_D g_D uTrue uTrue ((-2 : ℝ) • g_D) = 0 :=
    (sobolevHybridCost_eq_zero_iff_eq_uTrue hd₀ hLip Γ_D g_D uTrue uTrue
      ((-2 : ℝ) • g_D)).mpr ⟨hsaddle, rfl⟩
  have hcost_pos : 0 < sobolevHybridCost hd₀ hLip Γ_D g_D uTrue 0 0 :=
    lt_of_le_of_ne (sobolevHybridCost_nonneg hd₀ hLip Γ_D g_D uTrue 0 0) fun hzero ↦ by
      obtain ⟨-, heq⟩ := (sobolevHybridCost_eq_zero_iff_eq_uTrue hd₀ hLip Γ_D g_D
        uTrue 0 0).mp hzero.symm
      rw [← heq, map_zero] at henergy_pos
      exact lt_irrefl 0 henergy_pos
  exact ⟨henergy_pos, hcost0, hcost_pos⟩

/-- **2D Joint Synthesis Theorem (`V₀ = 100`)**: on $\Omega = (0, 1)^2 \subseteq \mathbb{R}^2$,
$V_2^*(x) = 100 x_0$ solves `IsElectrostatic2DSol`, achieves zero collocation `relaxedPINNLoss`,
has Dirichlet energy `10000 > 0` and forms a polyhedral Lagrangian saddle point, and exhibits
detached autodifferentiation failure resolved identically by `simplexMeshGradKernel 2`. -/
theorem electrostatic2D_joint_synthesis :
    let ν := TauCeti.polyhedronBoxNormal (ι := Fin 2)
    let c := TauCeti.polyhedronBoxThreshold (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      (TauCeti.polyhedronBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)))
    let Γ₁ := TauCeti.polyhedronFacet ν c (Sum.inr 0)
    let Γ₂ := TauCeti.polyhedronFacet ν c (Sum.inl 0)
    let D : Finset (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inr 0}
    let nOut := unitCubeLateralNormal (d := 2) le_rfl
    let V₂Star := channelElectrostaticPotential 2 100 1
    let lamStar : (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i x ↦ -2 * ⟪gradient V₂Star x, ν i⟫_ℝ
    IsElectrostatic2DSol Ω Γ₁ Γ₂ nOut V₂Star ∧
      (∀ {N M : ℕ} (x_int : Fin N → EuclideanSpace ℝ (Fin 2))
          (x_b : Fin M → EuclideanSpace ℝ (Fin 2)) (u_b : EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ i, x_int i ∈ Ω) → (∀ j, x_b j ∈ Γ₁ ∪ Γ₂) →
        (∀ x ∈ Γ₁, u_b x = 0) → (∀ x ∈ Γ₂, u_b x = 100) →
        ∀ lam_r lam_ub : ℝ,
          relaxedPINNLoss Laplacian.laplacian x_int x_b u_b lam_r lam_ub V₂Star = 0) ∧
      dirichletEnergyIntegral Ω V₂Star = 10000 ∧ 0 < dirichletEnergyIntegral Ω V₂Star ∧
      IsLagrangianSaddlePointOn {u | ContDiff ℝ 1 u} Set.univ
        (polyhedronBoundaryLagrangian ν c D V₂Star) V₂Star lamStar ∧
      evalWithField fieldPassthroughMap V₂Star = V₂Star ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2),
        gradient V₂Star x₀ = !₂[100, 0] ∧ gradient V₂Star x₀ ≠ 0 ∧
          detachedSpatialGrad fieldPassthroughMap V₂Star x₀ = 0 ∧
          detachedSpatialGrad fieldPassthroughMap V₂Star x₀ ≠
            gradient (evalWithField fieldPassthroughMap V₂Star) x₀) ∧
      simplexMeshGradKernel 2
          (sampleNodes (simplexNodes 2) (evalWithField fieldPassthroughMap V₂Star)) =
        fun _ ↦ !₂[100, 0] := by
  intro ν c Ω Γ₁ Γ₂ D nOut V₂Star lamStar
  obtain ⟨hsol, henergy, hsaddle⟩ := unitBox_electrostatic_core (d := 2) le_rfl 100
  have henergy_val : dirichletEnergyIntegral Ω V₂Star = 10000 := by rw [henergy]; norm_num
  have hvec : ((100 : ℝ) / 1) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[100, 0] := by ext k; fin_cases k <;> simp
  refine ⟨hsol, fun x_int x_b u_b hx_int hx_b hub₁ hub₂ lam_r lam_ub ↦
      (hsol.relaxedPINNLoss_eq_zero hx_int hx_b hub₁ hub₂ lam_r lam_ub).2.2,
    henergy_val, by rw [henergy_val]; norm_num, hsaddle,
    evalWithField_fieldPassthroughMap V₂Star, fun x₀ ↦ ?_, ?_⟩
  · have hg_eq : gradient V₂Star x₀ = !₂[100, 0] := by
      rw [gradient_channelElectrostaticPotential, hvec]
    have hg_ne : gradient V₂Star x₀ ≠ 0 :=
      gradient_channelElectrostaticPotential_ne_zero 2 (by norm_num) one_ne_zero x₀
    obtain ⟨_, hdet0, hdet_ne⟩ := targetPotential_autodiff_gradient_failure hg_ne
    exact ⟨hg_eq, hg_ne, hdet0, hdet_ne⟩
  · rw [evalWithField_fieldPassthroughMap, simplexMeshGradKernel_channelElectrostaticPotential,
      hvec]

/-- **3D PiGMeN Joint Synthesis Theorem (`V₀ = 1 / 100`)**: on $(0, 1)^3 \subseteq \mathbb{R}^3$
and $B(0, 1) \subseteq \mathbb{R}^3$, $V_3^*(x) = 0.01\,x_0$ solves `IsElectrostatic3DSol`, forms
a polyhedral Lagrangian saddle point on $(0, 1)^3$ with energy `1 / 10000 > 0`, achieves
`sobolevHybridCost = 0` on $W^{1,2}(B(0, 1))$, exhibits nonzero autodiff gradient bias resolved by
`simplexMeshGradKernel 3`, and pairs with exact spatial translation invariance of
`table1PiGMeNArch` and translation covariance of `IsElectrostatic3DSol`. -/
theorem electrostatic3D_pigmen_joint_synthesis :
    let ν := TauCeti.polyhedronBoxNormal (ι := Fin 3)
    let c := TauCeti.polyhedronBoxThreshold (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ)
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
      (TauCeti.polyhedronBox (0 : Fin 3 → ℝ) (1 : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)))
    let Γ₁ := TauCeti.polyhedronFacet ν c (Sum.inr 0)
    let Γ₂ := TauCeti.polyhedronFacet ν c (Sum.inl 0)
    let D : Finset (Fin 3 ⊕ Fin 3) := {Sum.inl 0, Sum.inr 0}
    let nOut := unitCubeLateralNormal (d := 3) (Nat.le_succ 2)
    let V₃Star := channelElectrostaticPotential 3 (1 / 100) 1
    let lamStar : (Fin 3 ⊕ Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun i x ↦ -2 * ⟪gradient V₃Star x, ν i⟫_ℝ
    let B₃ : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let V₃Ball := channelPotentialBallW12 3 (1 / 100) 1
    IsElectrostatic3DSol Ω Γ₁ Γ₂ nOut V₃Star ∧
      dirichletEnergyIntegral Ω V₃Star = (1 / 10000 : ℝ) ∧ 0 < dirichletEnergyIntegral Ω V₃Star ∧
      IsLagrangianSaddlePointOn {u | ContDiff ℝ 1 u} Set.univ
        (polyhedronBoundaryLagrangian ν c D V₃Star) V₃Star lamStar ∧
      0 < TauCeti.PDE.dirichletEnergyForm B₃ V₃Ball V₃Ball ∧
      (∃ hLip : IsBoundedLipschitzDomain (B₃ : Set (EuclideanSpace ℝ (Fin 3))),
        let g_D := TauCeti.PDE.partialBoundaryTraceL (Nat.succ_pos 2) hLip
          (frontier (B₃ : Set (EuclideanSpace ℝ (Fin 3)))) V₃Ball
        sobolevHybridCost (Nat.succ_pos 2) hLip
            (frontier (B₃ : Set (EuclideanSpace ℝ (Fin 3)))) g_D V₃Ball V₃Ball ((-2 : ℝ) • g_D) =
          0 ∧
          0 < sobolevHybridCost (Nat.succ_pos 2) hLip
            (frontier (B₃ : Set (EuclideanSpace ℝ (Fin 3)))) g_D V₃Ball 0 0) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 3),
        detachedSpatialGrad fieldPassthroughMap V₃Star x₀ = 0 ∧
          detachedSpatialGrad fieldPassthroughMap V₃Star x₀ ≠
            gradient (evalWithField fieldPassthroughMap V₃Star) x₀) ∧
      simplexMeshGradKernel 3
          (sampleNodes (simplexNodes 3) (evalWithField fieldPassthroughMap V₃Star)) =
        (fun _ ↦ (1 / 100 : ℝ) • EuclideanSpace.single 0 1) ∧
      (∀ {Nv Ne dNodeIn : ℕ} (C : MeshConnectivity Nv Ne)
          (θ : (table1PiGMeNArch dNodeIn 2).Parameters)
          (x : Fin Nv → EuclideanSpace ℝ (Fin 3)) (φ : Fin Nv → Fin dNodeIn → ℝ)
          (δ : EuclideanSpace ℝ (Fin 3)),
        (table1PiGMeNArch dNodeIn 2).forward θ (spatialMeshGraph C (fun i ↦ x i + δ) φ) =
            (table1PiGMeNArch dNodeIn 2).forward θ (spatialMeshGraph C x φ) ∧
          IsElectrostatic3DSol ((fun y ↦ y + δ) '' Ω) ((fun y ↦ y + δ) '' Γ₁)
            ((fun y ↦ y + δ) '' Γ₂) (fun y ↦ nOut (y - δ)) (fun y ↦ V₃Star (y - δ))) := by
  intro ν c Ω Γ₁ Γ₂ D nOut V₃Star lamStar B₃ V₃Ball
  obtain ⟨hsol, henergy, hsaddle⟩ := unitBox_electrostatic_core (d := 3) (Nat.le_succ 2) (1 / 100)
  have henergy_val : dirichletEnergyIntegral Ω V₃Star = (1 / 10000 : ℝ) := by
    rw [henergy]; norm_num
  have hLip : IsBoundedLipschitzDomain (B₃ : Set (EuclideanSpace ℝ (Fin 3))) :=
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (d := 3) (Nat.le_succ 2) le_rfl le_rfl zero_le_one
      one_pos 0).isBoundedLipschitzDomain
  obtain ⟨hball_en, hball_cost0, hball_cost_pos⟩ :=
    sobolevHybridCost_channelPotentialBallW12_eq_zero (d := 3) (Nat.le_succ 2) hLip
      (V₀ := 1 / 100) (L := 1) (by norm_num) one_ne_zero
  refine ⟨hsol, henergy_val, by rw [henergy_val]; norm_num, hsaddle,
    hball_en, ⟨hLip, hball_cost0, hball_cost_pos⟩, fun x₀ ↦ ?_, ?_,
    fun C θ x φ δ ↦ ⟨table1PiGMeNArch_forward_translate_invariant θ C x φ δ,
      (isElectrostatic3DSol_translate δ Ω Γ₁ Γ₂ nOut V₃Star).mpr hsol⟩⟩
  · have hg_ne : gradient V₃Star x₀ ≠ 0 :=
      gradient_channelElectrostaticPotential_ne_zero 3 (by norm_num) one_ne_zero x₀
    obtain ⟨_, hdet0, hdet_ne⟩ := targetPotential_autodiff_gradient_failure hg_ne
    exact ⟨hdet0, hdet_ne⟩
  · rw [evalWithField_fieldPassthroughMap, simplexMeshGradKernel_channelElectrostaticPotential,
      div_one]

end CrossModuleSynthesis

end Papers.arxiv_2410_02819

end
