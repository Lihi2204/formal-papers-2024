module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "An augmented
   Lagrangian trust-region method with inexact gradient evaluations to accelerate constrained
   optimization problems using model hyperreduction", arXiv:2405.14827 (arXiv:2405.14827v1),
   https://arxiv.org/abs/2405.14827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14827.ProblemFormulation

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Galerkin Reduced-Order Model and Empirical Quadrature Procedure (EQP) Hyperreduction

Formalization of Sections 3.1–3.2 (`hyperreduction.tex` lines 1–446) and `appendix_B.tex`
lines 122–135 of Wen & Zahr (`arXiv:2405.14827v1`): Galerkin ROM, EQP hyperreduction, unit-weight
consistency (`rem:rho_one`), `ℓ^∞` norms, and EQP LP feasibility (`rem:eqp_props`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_14827

noncomputable section

open Finset Set
open ContinuousLinearMap (fst snd)
open scoped InnerProductSpace Matrix RealInnerProductSpace

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### Private calculus and adjoint helpers -/

private lemma gradient_comp_matToCLM {Nu n : ℕ} (Phi : Matrix (Fin Nu) (Fin n) ℝ)
    (g : E(Nu) → ℝ) (y : E(n)) (hg : DifferentiableAt ℝ g (matToCLM Phi y)) :
    gradient (fun w ↦ g (matToCLM Phi w)) y = matToCLM Phiᵀ (gradient g (matToCLM Phi y)) := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
    ((hg.hasGradientAt.hasFDerivAt.comp y (matToCLM Phi).hasFDerivAt).congr_fderiv ?_))
  ext h; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    inner_matToCLM_right]

private lemma adjoint_fderiv_proj_comp {Nu n M : ℕ} (Phi : Matrix (Fin Nu) (Fin n) ℝ)
    (F : E(Nu) → E(M)) (y : E(n)) (hF : DifferentiableAt ℝ F (matToCLM Phi y)) (w : E(M)) :
    (fderiv ℝ (fun v ↦ F (matToCLM Phi v)) y).adjoint w =
      matToCLM Phiᵀ ((fderiv ℝ F (matToCLM Phi y)).adjoint w) := by
  rw [show (fun v ↦ F (matToCLM Phi v)) = F ∘ matToCLM Phi from rfl,
    (hF.hasFDerivAt.comp y (matToCLM Phi).hasFDerivAt).fderiv, ContinuousLinearMap.adjoint_comp,
    adjoint_matToCLM]; rfl

private lemma adjointResidual_regroup_aux {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (R : X → X) (J : X → ℝ) (C : X → Y) (z x : X) (θ : Y) (τ : ℝ)
    (hJ : DifferentiableAt ℝ J x) (hC : DifferentiableAt ℝ C x) :
    (fderiv ℝ R x).adjoint z - gradient (fun w ↦ (J w - ⟪θ, C w⟫_ℝ) + (τ / 2) * ‖C w‖ ^ 2) x =
      ((fderiv ℝ R x).adjoint z - gradient J x + (fderiv ℝ C x).adjoint θ) -
        τ • (fderiv ℝ C x).adjoint (C x) := by
  have h1 : HasFDerivAt (fun w ↦ ⟪θ, C w⟫_ℝ) (innerSL ℝ ((fderiv ℝ C x).adjoint θ)) x :=
    ((innerSL ℝ θ).hasFDerivAt.comp x hC.hasFDerivAt).congr_fderiv
      (by ext h; simp [ContinuousLinearMap.adjoint_inner_left])
  have h2 : HasFDerivAt (fun w ↦ (τ / 2) * ‖C w‖ ^ 2)
      (innerSL ℝ (τ • (fderiv ℝ C x).adjoint (C x))) x :=
    ((hC.hasFDerivAt.norm_sq).const_mul (τ / 2)).congr_fderiv
      (by ext h; simp [ContinuousLinearMap.adjoint_inner_left]; ring)
  have h3 : HasGradientAt (fun w ↦ (J w - ⟪θ, C w⟫_ℝ) + (τ / 2) * ‖C w‖ ^ 2)
      (gradient J x - (fderiv ℝ C x).adjoint θ + τ • (fderiv ℝ C x).adjoint (C x)) x :=
    hasGradientAt_iff_hasFDerivAt.mpr (((hJ.hasGradientAt.hasFDerivAt.sub h1).add h2).congr_fderiv
      (by ext h; simp [InnerProductSpace.toDual_apply_apply]))
  rw [h3.gradient]; abel

private lemma gradReconstruct_regroup_aux {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (J : X → ℝ) (C : X → Y) (x : X) (θ : Y) (τ : ℝ)
    (hJ : DifferentiableAt ℝ J x) (hC : DifferentiableAt ℝ C x) :
    fderiv ℝ (fun ν ↦ (J ν - ⟪θ, C ν⟫_ℝ) + (τ / 2) * ‖C ν‖ ^ 2) x =
      fderiv ℝ J x - (innerSL ℝ θ).comp (fderiv ℝ C x) +
        τ • (innerSL ℝ (C x)).comp (fderiv ℝ C x) :=
  ((hJ.hasFDerivAt.sub ((innerSL ℝ θ).hasFDerivAt.comp x hC.hasFDerivAt)).add
    (((hC.hasFDerivAt.norm_sq).const_mul (τ / 2)).congr_fderiv (by ext h; simp; ring))).fderiv

private lemma adjoint_sub_gradient_eq_zero_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (A : X →L[ℝ] X) (g : X) (hinv : A.IsInvertible) (z : X) :
    A z - g = 0 ↔ z = A.inverse g := by
  obtain ⟨e, he⟩ := hinv; have hlin : A = (e : X →L[ℝ] X) := he.symm
  rw [sub_eq_zero, show A.inverse = e.symm from hlin ▸ ContinuousLinearMap.inverse_equiv e, hlin]
  exact e.toEquiv.eq_symm_apply.symm

private lemma toDual_gradReconstructVec_aux {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (L : X → ℝ) (R : X → Y) (z : Y) (x : X) (hL : DifferentiableAt ℝ L x) :
    InnerProductSpace.toDual ℝ X (gradient L x - (fderiv ℝ R x).adjoint z) =
      fderiv ℝ L x - (innerSL ℝ z).comp (fderiv ℝ R x) := by
  ext v; simp only [InnerProductSpace.toDual_apply_apply, sub_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left]
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), hL.hasGradientAt.gradient,
    toDual_gradient]

private lemma hasGradientAt_adjoint_system {n Nμ : ℕ} (R : E(n) → E(Nμ) → E(n))
    (L : E(n) → E(Nμ) → ℝ) {yStar : E(Nμ) → E(n)} {μ : E(Nμ)} {dyStar : E(Nμ) →L[ℝ] E(n)}
    (hyStar : HasFDerivAt yStar dyStar μ) {drY : E(n) →L[ℝ] E(n)} {drMu : E(Nμ) →L[ℝ] E(n)}
    (hr : HasFDerivAt (fun p : E(n) × E(Nμ) ↦ R p.1 p.2)
      (drY.comp (fst ℝ _ _) + drMu.comp (snd ℝ _ _)) (yStar μ, μ))
    {dℓY : StrongDual ℝ E(n)} {dℓMu : StrongDual ℝ E(Nμ)}
    (hℓ : HasFDerivAt (fun p : E(n) × E(Nμ) ↦ L p.1 p.2)
      (dℓY.comp (fst ℝ _ _) + dℓMu.comp (snd ℝ _ _)) (yStar μ, μ))
    (hr_zero : ∀ᶠ ν in nhds μ, R (yStar ν) ν = 0) {lamStar : E(n)}
    (hadj : (fderiv ℝ (fun w ↦ R w μ) (yStar μ)).adjoint lamStar -
      gradient (fun w ↦ L w μ) (yStar μ) = 0) :
    HasGradientAt (fun ν ↦ L (yStar ν) ν) (gradient (fun ν ↦ L (yStar μ) ν) μ -
      (fderiv ℝ (fun ν ↦ R (yStar μ) ν) μ).adjoint lamStar) μ := by
  have hr_y : HasFDerivAt (fun w ↦ R w μ) drY (yStar μ) := (hr.comp (f := fun w ↦ (w, μ))
    (yStar μ) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const μ _))).congr_fderiv (by ext; simp)
  have hr_mu : HasFDerivAt (fun ν ↦ R (yStar μ) ν) drMu μ :=
    (hr.comp μ ((hasFDerivAt_const _ μ).prodMk (hasFDerivAt_id μ))).congr_fderiv (by ext; simp)
  have hℓ_y : HasFDerivAt (fun w ↦ L w μ) dℓY (yStar μ) := (hℓ.comp (f := fun w ↦ (w, μ))
    (yStar μ) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const μ _))).congr_fderiv (by ext; simp)
  have hℓ_mu : HasFDerivAt (fun ν ↦ L (yStar μ) ν) dℓMu μ :=
    (hℓ.comp μ ((hasFDerivAt_const _ μ).prodMk (hasFDerivAt_id μ))).congr_fderiv (by ext; simp)
  have hr0 : drY.comp dyStar + drMu = 0 := (((hr.comp (f := fun ν ↦ (yStar ν, ν)) μ
    (hyStar.prodMk (hasFDerivAt_id μ))).congr_fderiv (by ext; simp)).congr_of_eventuallyEq
    (hr_zero.mono fun _ h ↦ h.symm)).unique (hasFDerivAt_const (𝕜 := ℝ) _ μ)
  have hℓc : HasFDerivAt (fun ν ↦ L (yStar ν) ν) (dℓY.comp dyStar + dℓMu) μ := (hℓ.comp
    (f := fun ν ↦ (yStar ν, ν)) μ (hyStar.prodMk (hasFDerivAt_id μ))).congr_fderiv (by ext; simp)
  rw [sub_eq_zero, hr_y.fderiv] at hadj; rw [hasGradientAt_iff_hasFDerivAt]
  refine hℓc.congr_fderiv ?_; ext v
  have h1 : ⟪gradient (fun ν ↦ L (yStar μ) ν) μ, v⟫_ℝ = dℓMu v := by
    rw [← InnerProductSpace.toDual_apply_apply,
      hℓ_mu.differentiableAt.hasGradientAt.hasFDerivAt.unique hℓ_mu]
  have h2 : dℓY (dyStar v) = ⟪drY.adjoint lamStar, dyStar v⟫_ℝ := by
    rw [← DFunLike.congr_fun (hℓ_y.differentiableAt.hasGradientAt.hasFDerivAt.unique hℓ_y) _,
      InnerProductSpace.toDual_apply_apply, ← hadj]
  have h3 : ⟪lamStar, drY (dyStar v)⟫_ℝ = -⟪lamStar, drMu v⟫_ℝ := by
    have h0 : drY (dyStar v) + drMu v = 0 := by simpa using DFunLike.congr_fun hr0 v
    exact eq_neg_of_add_eq_zero_left (by rw [← inner_add_right, h0, inner_zero_right])
  simp only [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    hr_mu.fderiv, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_left, h3]; ring

/-! ### 1. ROM projection and restricted elemental bases -/

/-- Reduced-basis subspace `V_Φ = {Φ y | y ∈ ℝ^n} ⊂ ℝ^{N_u}`. -/
def romBasisRange {Nu n : ℕ} (Phi : Matrix (Fin Nu) (Fin n) ℝ) : Submodule ℝ E(Nu) :=
  LinearMap.range (matToCLM Phi).toLinearMap
@[grind =] lemma mem_romBasisRange_iff {Nu n : ℕ} (Phi : Matrix (Fin Nu) (Fin n) ℝ)
    (u : E(Nu)) : u ∈ romBasisRange Phi ↔ ∃ y : E(n), matToCLM Phi y = u := Iff.rfl
/-- Elemental restricted reduced basis `Φ_e = P_eᵀ Φ ∈ ℝ^{N_u^e × n}`. -/
def romElemBasis (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (e : Fin P.Ne) : Matrix (Fin (P.Nue e)) (Fin n) ℝ := (P.Pe e)ᵀ * Phi
lemma romElemBasis_def (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (e : Fin P.Ne) : romElemBasis P Phi e = (P.Pe e)ᵀ * Phi := by rfl
/-- Neighbor-element restricted reduced basis `Φ_e' = (P_e')ᵀ Φ ∈ ℝ^{N_u^{e'} × n}`. -/
def romNeighborBasis (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (e : Fin P.Ne) : Matrix (Fin (P.Nue' e)) (Fin n) ℝ := (P.Pe' e)ᵀ * Phi
lemma romNeighborBasis_def (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (e : Fin P.Ne) : romNeighborBasis P Phi e = (P.Pe' e)ᵀ * Phi := by rfl
/-- `matToCLM (romElemBasis P Phi e) y = elemState P e (matToCLM Phi y)`. -/
@[simp] lemma matToCLM_romElemBasis (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (e : Fin P.Ne) (y : E(n)) :
    matToCLM (romElemBasis P Phi e) y = elemState P e (matToCLM Phi y) := by
  rw [romElemBasis, elemState_def P, ← matToCLM_comp, ContinuousLinearMap.comp_apply]
/-- `matToCLM (romNeighborBasis P Phi e) y = elemNeighbor P e (matToCLM Phi y)`. -/
@[simp] lemma matToCLM_romNeighborBasis (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (e : Fin P.Ne) (y : E(n)) :
    matToCLM (romNeighborBasis P Phi e) y = elemNeighbor P e (matToCLM Phi y) := by
  rw [romNeighborBasis, elemNeighbor_def, ← matToCLM_comp, ContinuousLinearMap.comp_apply]

section RomEqp

variable (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)

private lemma hasFDerivAt_weighted_elem_res_y (y : E(n)) (μ : E(P.Nμ)) (ρ : Fin P.Ne → ℝ)
    (hre : ∀ e, DifferentiableAt ℝ (fun p : E(P.Nue e) × E(P.Nue' e) ↦ P.re e p.1 p.2 μ)
      (matToCLM (romElemBasis P Phi e) y, matToCLM (romNeighborBasis P Phi e) y)) :
    HasFDerivAt (fun w ↦ ∑ e : Fin P.Ne, ρ e • matToCLM (romElemBasis P Phi e)ᵀ
        (P.re e (matToCLM (romElemBasis P Phi e) w) (matToCLM (romNeighborBasis P Phi e) w) μ))
      (∑ e : Fin P.Ne, ρ e • (matToCLM (romElemBasis P Phi e)ᵀ).comp
        ((fderiv ℝ (fun u ↦ P.re e u (matToCLM (romNeighborBasis P Phi e) y) μ)
            (matToCLM (romElemBasis P Phi e) y)).comp (matToCLM (romElemBasis P Phi e)) +
          (fderiv ℝ (fun u' ↦ P.re e (matToCLM (romElemBasis P Phi e) y) u' μ)
            (matToCLM (romNeighborBasis P Phi e) y)).comp
              (matToCLM (romNeighborBasis P Phi e)))) y := by
  refine HasFDerivAt.fun_sum fun e _ ↦ ?_
  set ye := matToCLM (romElemBasis P Phi e) y; set ye' := matToCLM (romNeighborBasis P Phi e) y
  let F : E(P.Nue e) × E(P.Nue' e) → E(P.Nue e) := fun p ↦ P.re e p.1 p.2 μ
  have hcomp := (hre e).hasFDerivAt.comp y ((matToCLM (romElemBasis P Phi e)).hasFDerivAt.prodMk
    (matToCLM (romNeighborBasis P Phi e)).hasFDerivAt)
  have hsplit : fderiv ℝ F (ye, ye') = (fderiv ℝ (fun u ↦ P.re e u ye' μ) ye).comp (fst ℝ _ _) +
      (fderiv ℝ (fun u' ↦ P.re e ye u' μ) ye').comp (snd ℝ _ _) := by
    refine ContinuousLinearMap.ext fun ⟨h₁, h₂⟩ ↦ ?_
    have h₁' : (fderiv ℝ F (ye, ye')).comp ((ContinuousLinearMap.id ℝ _).prod 0) =
        fderiv ℝ (fun u ↦ P.re e u ye' μ) ye := ((hre e).hasFDerivAt.comp (f := fun u ↦ (u, ye'))
      ye ((hasFDerivAt_id ye).prodMk (hasFDerivAt_const ye' ye))).fderiv.symm
    have h₂' : (fderiv ℝ F (ye, ye')).comp ((0 : _ →L[ℝ] _).prod (ContinuousLinearMap.id ℝ _)) =
        fderiv ℝ (fun u' ↦ P.re e ye u' μ) ye' := ((hre e).hasFDerivAt.comp (f := fun u' ↦
      (ye, u')) ye' ((hasFDerivAt_const ye ye').prodMk (hasFDerivAt_id ye'))).fderiv.symm
    rw [show (h₁, h₂) = ((h₁, (0 : E(P.Nue' e))) + ((0 : E(P.Nue e)), h₂)) by ext <;> simp,
      map_add, ← h₁', ← h₂']; simp
  refine (((matToCLM (romElemBasis P Phi e)ᵀ).hasFDerivAt.comp y hcomp).const_smul
    (ρ e)).congr_fderiv (by rw [show fderiv ℝ (fun p : E(P.Nue e) × E(P.Nue' e) ↦
      P.re e p.1 p.2 μ) (ye, ye') = fderiv ℝ F (ye, ye') from rfl, hsplit]; ext v; simp)

private lemma hasGradientAt_weighted_elem_je_y (y : E(n)) (μ : E(P.Nμ)) (ρ : Fin P.Ne → ℝ)
    (hje : ∀ e, DifferentiableAt ℝ (fun v ↦ P.je e v μ) (matToCLM (romElemBasis P Phi e) y)) :
    HasGradientAt (fun w ↦ ∑ e : Fin P.Ne, ρ e * P.je e (matToCLM (romElemBasis P Phi e) w) μ)
      (∑ e : Fin P.Ne, ρ e • matToCLM (romElemBasis P Phi e)ᵀ
        (gradient (fun v ↦ P.je e v μ) (matToCLM (romElemBasis P Phi e) y))) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun e _ ↦ (((hje e).hasGradientAt.hasFDerivAt.comp y
    (matToCLM (romElemBasis P Phi e)).hasFDerivAt).const_mul (ρ e)).congr_fderiv (by
      ext h; simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, real_inner_smul_left, inner_matToCLM_right])

private lemma hasFDerivAt_weighted_elem_ce_y (y : E(n)) (μ : E(P.Nμ)) (ρ : Fin P.Ne → ℝ)
    (hce : ∀ e, DifferentiableAt ℝ (fun v ↦ P.ce e v μ) (matToCLM (romElemBasis P Phi e) y)) :
    HasFDerivAt (fun w ↦ ∑ e : Fin P.Ne, ρ e • P.ce e (matToCLM (romElemBasis P Phi e) w) μ)
      (∑ e : Fin P.Ne, ρ e • ((fderiv ℝ (fun v ↦ P.ce e v μ)
        (matToCLM (romElemBasis P Phi e) y)).comp (matToCLM (romElemBasis P Phi e)))) y :=
  HasFDerivAt.fun_sum fun e _ ↦
    ((hce e).hasFDerivAt.comp y (matToCLM (romElemBasis P Phi e)).hasFDerivAt).const_smul (ρ e)

/-! ### 2. Galerkin reduced-order model (Section 3.1) -/

/-- Galerkin ROM residual `r̂_Φ(y, μ) = Φᵀ r(Φ y, μ)`. -/
def romResidual (y : E(n)) (μ : E(P.Nμ)) : E(n) := matToCLM Phiᵀ (residual P (matToCLM Phi y) μ)
lemma romResidual_def (y : E(n)) (μ : E(P.Nμ)) :
    romResidual P Phi y μ = matToCLM Phiᵀ (residual P (matToCLM Phi y) μ) := by rfl
/-- Unassembled form of the Galerkin ROM residual (`eqn:rom_res_elem`). -/
theorem romResidual_eq_unassembled (y : E(n)) (μ : E(P.Nμ)) :
    romResidual P Phi y μ = ∑ e : Fin P.Ne, matToCLM (romElemBasis P Phi e)ᵀ
      (P.re e (matToCLM (romElemBasis P Phi e) y) (matToCLM (romNeighborBasis P Phi e) y) μ) := by
  rw [romResidual_def, residual_def, map_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [matToCLM_romElemBasis, matToCLM_romNeighborBasis, romElemBasis, Matrix.transpose_mul,
    Matrix.transpose_transpose, ← matToCLM_comp, ContinuousLinearMap.comp_apply]
/-- Unique ROM primal solution predicate on `P.Dcal`. -/
def IsUniqueRomPrimalSol (yStar : E(P.Nμ) → E(n)) : Prop :=
  ∀ μ ∈ P.Dcal, romResidual P Phi (yStar μ) μ = 0 ∧ ∀ y, romResidual P Phi y μ = 0 → y = yStar μ
@[grind =] lemma isUniqueRomPrimalSol_iff {yStar : E(P.Nμ) → E(n)} :
    IsUniqueRomPrimalSol P Phi yStar ↔ ∀ μ ∈ P.Dcal,
      romResidual P Phi (yStar μ) μ = 0 ∧ ∀ y, romResidual P Phi y μ = 0 → y = yStar μ := Iff.rfl
/-- ROM quantity of interest `ĵ_Φ(y, μ) = j(Φ y, μ)`. -/
def romQoi (y : E(n)) (μ : E(P.Nμ)) : ℝ := qoi P (matToCLM Phi y) μ
lemma romQoi_def (y : E(n)) (μ : E(P.Nμ)) : romQoi P Phi y μ = qoi P (matToCLM Phi y) μ := by rfl
/-- Unassembled elemental form of `romQoi`. -/
theorem romQoi_eq_unassembled (y : E(n)) (μ : E(P.Nμ)) :
    romQoi P Phi y μ = ∑ e : Fin P.Ne, P.je e (matToCLM (romElemBasis P Phi e) y) μ := by
  rw [romQoi_def, qoi_def]; exact Finset.sum_congr rfl fun e _ ↦ by rw [matToCLM_romElemBasis]
/-- ROM side constraint vector `ĉ_Φ(y, μ) = c(Φ y, μ)`. -/
def romSideConstraint (y : E(n)) (μ : E(P.Nμ)) : E(P.Nc) := sideConstraint P (matToCLM Phi y) μ
lemma romSideConstraint_def (y : E(n)) (μ : E(P.Nμ)) :
    romSideConstraint P Phi y μ = sideConstraint P (matToCLM Phi y) μ := by rfl
/-- Unassembled elemental form of `romSideConstraint`. -/
theorem romSideConstraint_eq_unassembled (y : E(n)) (μ : E(P.Nμ)) :
    romSideConstraint P Phi y μ =
      ∑ e : Fin P.Ne, P.ce e (matToCLM (romElemBasis P Phi e) y) μ := by
  rw [romSideConstraint_def, sideConstraint_def]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [matToCLM_romElemBasis]
/-- Lagrangian part of the ROM augmented Lagrangian `ℓ̂_Φ^L(y, μ; θ)`. -/
def romAugLagLagrangian (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) : ℝ :=
  augLagLagrangian P (matToCLM Phi y) μ θ
lemma romAugLagLagrangian_def (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) :
    romAugLagLagrangian P Phi y μ θ = augLagLagrangian P (matToCLM Phi y) μ θ := by rfl
/-- ROM augmented Lagrangian `ℓ̂_Φ(y, μ; θ, τ)`. -/
def romAugLag (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) : ℝ :=
  augLag P (matToCLM Phi y) μ θ τ
lemma romAugLag_def (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    romAugLag P Phi y μ θ τ = augLag P (matToCLM Phi y) μ θ τ := by rfl
/-- Reduced-space ROM augmented Lagrangian `f̂_Φ(μ; θ, τ)`. -/
def romReducedAugLag (yStar : E(P.Nμ) → E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) : ℝ :=
  romAugLag P Phi (yStar μ) μ θ τ
lemma romReducedAugLag_def (yStar : E(P.Nμ) → E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    romReducedAugLag P Phi yStar μ θ τ = romAugLag P Phi (yStar μ) μ θ τ := by rfl
/-- Elemental contribution to the ROM Lagrangian augmented Lagrangian. -/
def romAugLagElemLagrangian (e : Fin P.Ne) (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) : ℝ :=
  P.je e (matToCLM (romElemBasis P Phi e) y) μ -
    ⟪θ, P.ce e (matToCLM (romElemBasis P Phi e) y) μ⟫_ℝ
/-- Unassembled elemental form of `romAugLag` (`eqn:rom_elem_f`). -/
theorem romAugLag_eq_unassembled (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    romAugLag P Phi y μ θ τ = ∑ e : Fin P.Ne, romAugLagElemLagrangian P Phi e y μ θ +
      (τ / 2) * ‖∑ e : Fin P.Ne, P.ce e (matToCLM (romElemBasis P Phi e) y) μ‖ ^ 2 := by
  rw [romAugLag, augLag_eq_unassembled]; refine congrArg₂ (· + ·) (Finset.sum_congr rfl
    fun e _ ↦ by rw [romAugLagElemLagrangian, augLagElemLagrangian_def, matToCLM_romElemBasis])
    (congrArg (fun x ↦ (τ / 2) * ‖x‖ ^ 2)
      (Finset.sum_congr rfl fun e _ ↦ by rw [matToCLM_romElemBasis]))
/-- ROM adjoint residual `r̂_Φ^λ(z, y, μ; θ, τ)`. -/
def romAdjointResidual (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) : E(n) :=
  (fderiv ℝ (fun w ↦ romResidual P Phi w μ) y).adjoint z -
    gradient (fun w ↦ romAugLag P Phi w μ θ τ) y
lemma romAdjointResidual_def (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    romAdjointResidual P Phi z y μ θ τ =
      (fderiv ℝ (fun w ↦ romResidual P Phi w μ) y).adjoint z -
        gradient (fun w ↦ romAugLag P Phi w μ θ τ) y := by rfl
/-- Projection identity `r̂_Φ^λ = Φᵀ r^λ` (`eqn:rom_adj_res`). -/
theorem romAdjointResidual_eq_proj (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ)
    (hr : DifferentiableAt ℝ (fun u ↦ residual P u μ) (matToCLM Phi y))
    (hℓ : DifferentiableAt ℝ (fun u ↦ augLag P u μ θ τ) (matToCLM Phi y)) :
    romAdjointResidual P Phi z y μ θ τ =
      matToCLM Phiᵀ (adjointResidual P (matToCLM Phi z) (matToCLM Phi y) μ θ τ) := by
  have hc : HasFDerivAt (fun w ↦ romResidual P Phi w μ) _ y :=
    (matToCLM Phiᵀ).hasFDerivAt.comp y (hr.hasFDerivAt.comp y (matToCLM Phi).hasFDerivAt)
  rw [romAdjointResidual, adjointResidual_def, hc.fderiv,
    show (fun w ↦ romAugLag P Phi w μ θ τ) = fun w ↦ augLag P (matToCLM Phi w) μ θ τ from rfl,
    gradient_comp_matToCLM Phi (fun u ↦ augLag P u μ θ τ) y hℓ]
  simp [ContinuousLinearMap.adjoint_comp, adjoint_matToCLM]
/-- Lagrangian part of the ROM adjoint residual `r̂_Φ^{L,λ}(z, y, μ; θ)`. -/
def romAdjointLagrangian (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) : E(n) :=
  (fderiv ℝ (fun w ↦ romResidual P Phi w μ) y).adjoint z - gradient (fun w ↦ romQoi P Phi w μ) y +
    (fderiv ℝ (fun w ↦ romSideConstraint P Phi w μ) y).adjoint θ
lemma romAdjointLagrangian_def (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) :
    romAdjointLagrangian P Phi z y μ θ =
      (fderiv ℝ (fun w ↦ romResidual P Phi w μ) y).adjoint z -
        gradient (fun w ↦ romQoi P Phi w μ) y +
        (fderiv ℝ (fun w ↦ romSideConstraint P Phi w μ) y).adjoint θ := by rfl
/-- Projection identity `r̂_Φ^{L,λ}(z, y, μ; θ) = Φᵀ r^{L,λ}(Φ z, Φ y, μ; θ)`. -/
theorem romAdjointLagrangian_eq_proj (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc))
    (hr : DifferentiableAt ℝ (fun u ↦ residual P u μ) (matToCLM Phi y))
    (hj : DifferentiableAt ℝ (fun u ↦ qoi P u μ) (matToCLM Phi y))
    (hc : DifferentiableAt ℝ (fun u ↦ sideConstraint P u μ) (matToCLM Phi y)) :
    romAdjointLagrangian P Phi z y μ θ =
      matToCLM Phiᵀ (adjointLagrangian P (matToCLM Phi z) (matToCLM Phi y) μ θ) := by
  have hrc : HasFDerivAt (fun w ↦ romResidual P Phi w μ) _ y :=
    (matToCLM Phiᵀ).hasFDerivAt.comp y (hr.hasFDerivAt.comp y (matToCLM Phi).hasFDerivAt)
  rw [romAdjointLagrangian, adjointLagrangian_def, hrc.fderiv,
    show (fun w ↦ romQoi P Phi w μ) = fun w ↦ qoi P (matToCLM Phi w) μ from rfl,
    show (fun w ↦ romSideConstraint P Phi w μ) = fun w ↦
      sideConstraint P (matToCLM Phi w) μ from rfl,
    gradient_comp_matToCLM Phi (fun u ↦ qoi P u μ) y hj,
    adjoint_fderiv_proj_comp Phi (fun u ↦ sideConstraint P u μ) y hc θ]
  simp [ContinuousLinearMap.adjoint_comp, adjoint_matToCLM]
/-- Regrouped form of the ROM adjoint residual. -/
theorem romAdjointResidual_eq_regroup (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ)
    (hj : DifferentiableAt ℝ (fun w ↦ romQoi P Phi w μ) y)
    (hc : DifferentiableAt ℝ (fun w ↦ romSideConstraint P Phi w μ) y) :
    romAdjointResidual P Phi z y μ θ τ = romAdjointLagrangian P Phi z y μ θ -
      τ • (fderiv ℝ (fun w ↦ romSideConstraint P Phi w μ) y).adjoint
        (romSideConstraint P Phi y μ) := by
  rw [romAdjointResidual, romAdjointLagrangian, show (fun w ↦ romAugLag P Phi w μ θ τ) = fun w ↦
    (romQoi P Phi w μ - ⟪θ, romSideConstraint P Phi w μ⟫_ℝ) + (τ / 2) *
      ‖romSideConstraint P Phi w μ‖ ^ 2 from funext fun w ↦ by simp [romAugLag, augLag_def,
        augLagLagrangian_def, romQoi_def, romSideConstraint_def]]
  exact adjointResidual_regroup_aux (fun w ↦ romResidual P Phi w μ) (fun w ↦ romQoi P Phi w μ)
    (fun w ↦ romSideConstraint P Phi w μ) z y θ τ hj hc
/-- Elemental Lagrangian ROM adjoint residual `r̂_{Φ,e}^{L,λ}(z, y, μ; θ)`. -/
def romAdjointElemLagrangian (e : Fin P.Ne) (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) : E(n) :=
  -(matToCLM (romElemBasis P Phi e)ᵀ (gradient (fun v ↦ P.je e v μ)
      (matToCLM (romElemBasis P Phi e) y))) + matToCLM (romElemBasis P Phi e)ᵀ
    ((fderiv ℝ (fun v ↦ P.ce e v μ) (matToCLM (romElemBasis P Phi e) y)).adjoint θ) +
    matToCLM (romElemBasis P Phi e)ᵀ ((fderiv ℝ (fun v ↦ P.re e v
      (matToCLM (romNeighborBasis P Phi e) y) μ) (matToCLM (romElemBasis P Phi e) y)).adjoint
        (matToCLM (romElemBasis P Phi e) z)) + matToCLM (romNeighborBasis P Phi e)ᵀ
    ((fderiv ℝ (fun v' ↦ P.re e (matToCLM (romElemBasis P Phi e) y) v' μ)
      (matToCLM (romNeighborBasis P Phi e) y)).adjoint (matToCLM (romElemBasis P Phi e) z))
/-- Unique ROM adjoint solution under invertibility of the ROM residual Jacobian. -/
def romAdjointSolOfInvertible (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) : E(n) :=
  (fderiv ℝ (fun w ↦ romResidual P Phi w μ) y).adjoint.inverse
    (gradient (fun w ↦ romAugLag P Phi w μ θ τ) y)
/-- Characterization of solutions to `romAdjointResidual = 0` under invertibility. -/
theorem romAdjointResidual_eq_zero_iff_of_isInvertible {y : E(n)} {μ : E(P.Nμ)} {θ : E(P.Nc)}
    {τ : ℝ} (hinv : ((fderiv ℝ (fun w ↦ romResidual P Phi w μ) y).adjoint).IsInvertible)
    (z : E(n)) :
    romAdjointResidual P Phi z y μ θ τ = 0 ↔ z = romAdjointSolOfInvertible P Phi y μ θ τ :=
  adjoint_sub_gradient_eq_zero_iff _ _ hinv z
/-- Row-functional ROM gradient reconstruction operator `ĝ_Φ^λ(z, y, μ; θ, τ)`. -/
def romGradReconstruct (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) : StrongDual ℝ E(P.Nμ) :=
  fderiv ℝ (fun ν ↦ romAugLag P Phi y ν θ τ) μ -
    (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ romResidual P Phi y ν) μ)
lemma romGradReconstruct_def (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    romGradReconstruct P Phi z y μ θ τ =
      fderiv ℝ (fun ν ↦ romAugLag P Phi y ν θ τ) μ -
        (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ romResidual P Phi y ν) μ) := by rfl
/-- Column-vector form `(ĝ_Φ^λ)ᵀ` in `ℝ^{N_μ}`. -/
def romGradReconstructVec (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) : E(P.Nμ) :=
  gradient (fun ν ↦ romAugLag P Phi y ν θ τ) μ -
    (fderiv ℝ (fun ν ↦ romResidual P Phi y ν) μ).adjoint z
/-- `InnerProductSpace.toDual` maps `romGradReconstructVec` to `romGradReconstruct`. -/
theorem toDual_romGradReconstructVec (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ)
    (hℓ : DifferentiableAt ℝ (fun ν ↦ romAugLag P Phi y ν θ τ) μ) :
    InnerProductSpace.toDual ℝ E(P.Nμ) (romGradReconstructVec P Phi z y μ θ τ) =
      romGradReconstruct P Phi z y μ θ τ :=
  toDual_gradReconstructVec_aux (fun ν ↦ romAugLag P Phi y ν θ τ)
    (fun ν ↦ romResidual P Phi y ν) z μ hℓ
/-- Projection identity `ĝ_Φ^λ(z, y, μ; θ, τ) = g^λ(Φ z, Φ y, μ; θ, τ)`. -/
theorem romGradReconstruct_eq_proj (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ)
    (hr : DifferentiableAt ℝ (fun ν ↦ residual P (matToCLM Phi y) ν) μ) :
    romGradReconstruct P Phi z y μ θ τ =
      gradReconstruct P (matToCLM Phi z) (matToCLM Phi y) μ θ τ := by
  have hc : HasFDerivAt (fun ν ↦ romResidual P Phi y ν) _ μ :=
    (matToCLM Phiᵀ).hasFDerivAt.comp μ hr.hasFDerivAt
  rw [romGradReconstruct, gradReconstruct_def, hc.fderiv]; ext v
  simp only [romAugLag, sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [inner_matToCLM_right, Matrix.transpose_transpose]
/-- Lagrangian part of the ROM gradient reconstruction operator `ĝ_Φ^{L,λ}`. -/
def romGradReconstructLagrangian (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) :
    StrongDual ℝ E(P.Nμ) :=
  fderiv ℝ (fun ν ↦ romQoi P Phi y ν) μ -
    (innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ romSideConstraint P Phi y ν) μ) -
    (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ romResidual P Phi y ν) μ)
lemma romGradReconstructLagrangian_def (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) :
    romGradReconstructLagrangian P Phi z y μ θ =
      fderiv ℝ (fun ν ↦ romQoi P Phi y ν) μ -
        (innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ romSideConstraint P Phi y ν) μ) -
        (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ romResidual P Phi y ν) μ) := by rfl
/-- Regrouped form of the ROM gradient reconstruction operator (`eqn:rom_grad_regroup`). -/
theorem romGradReconstruct_eq_regroup (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ)
    (hj : DifferentiableAt ℝ (fun ν ↦ romQoi P Phi y ν) μ)
    (hc : DifferentiableAt ℝ (fun ν ↦ romSideConstraint P Phi y ν) μ) :
    romGradReconstruct P Phi z y μ θ τ = romGradReconstructLagrangian P Phi z y μ θ +
      τ • (innerSL ℝ (romSideConstraint P Phi y μ)).comp
        (fderiv ℝ (fun ν ↦ romSideConstraint P Phi y ν) μ) := by
  rw [romGradReconstruct, romGradReconstructLagrangian, show (fun ν ↦ romAugLag P Phi y ν θ τ) =
    fun ν ↦ (romQoi P Phi y ν - ⟪θ, romSideConstraint P Phi y ν⟫_ℝ) + (τ / 2) *
      ‖romSideConstraint P Phi y ν‖ ^ 2 from funext fun ν ↦ by simp [romAugLag, augLag_def,
        augLagLagrangian_def, romQoi_def, romSideConstraint_def], gradReconstruct_regroup_aux
    (fun ν ↦ romQoi P Phi y ν) (fun ν ↦ romSideConstraint P Phi y ν) μ θ τ hj hc]; abel
/-- Elemental Lagrangian contribution to ROM gradient reconstruction. -/
def romGradReconstructElemLagrangian (e : Fin P.Ne) (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) :
    StrongDual ℝ E(P.Nμ) := fderiv ℝ (fun ν ↦ P.je e (matToCLM (romElemBasis P Phi e) y) ν) μ -
  (innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ P.ce e (matToCLM (romElemBasis P Phi e) y) ν) μ) -
  (innerSL ℝ (matToCLM (romElemBasis P Phi e) z)).comp (fderiv ℝ (fun ν ↦ P.re e
    (matToCLM (romElemBasis P Phi e) y) (matToCLM (romNeighborBasis P Phi e) y) ν) μ)
/-- **ROM adjoint gradient identity**: gradient of `romReducedAugLag` at `μ`. -/
theorem hasGradientAt_romReducedAugLag {yStar : E(P.Nμ) → E(n)} {μ : E(P.Nμ)} {θ : E(P.Nc)}
    {τ : ℝ} {dyStar : E(P.Nμ) →L[ℝ] E(n)} (hyStar : HasFDerivAt yStar dyStar μ)
    {drY : E(n) →L[ℝ] E(n)} {drMu : E(P.Nμ) →L[ℝ] E(n)} (hr : HasFDerivAt
      (fun p : E(n) × E(P.Nμ) ↦ romResidual P Phi p.1 p.2) (drY.comp (fst ℝ _ _) +
        drMu.comp (snd ℝ _ _)) (yStar μ, μ)) {dℓY : StrongDual ℝ E(n)}
    {dℓMu : StrongDual ℝ E(P.Nμ)} (hℓ : HasFDerivAt (fun p : E(n) × E(P.Nμ) ↦
      romAugLag P Phi p.1 p.2 θ τ) (dℓY.comp (fst ℝ _ _) + dℓMu.comp (snd ℝ _ _)) (yStar μ, μ))
    (hr_zero : ∀ᶠ ν in nhds μ, romResidual P Phi (yStar ν) ν = 0) {lamStar : E(n)}
    (hadj : romAdjointResidual P Phi lamStar (yStar μ) μ θ τ = 0) :
    HasGradientAt (fun ν ↦ romReducedAugLag P Phi yStar ν θ τ)
      (romGradReconstructVec P Phi lamStar (yStar μ) μ θ τ) μ :=
  hasGradientAt_adjoint_system (romResidual P Phi) (fun y ν ↦ romAugLag P Phi y ν θ τ)
    hyStar hr hℓ hr_zero hadj
/-- Equality form of the ROM adjoint gradient identity. -/
theorem gradient_romReducedAugLag {yStar : E(P.Nμ) → E(n)} {μ : E(P.Nμ)} {θ : E(P.Nc)} {τ : ℝ}
    {dyStar : E(P.Nμ) →L[ℝ] E(n)} (hyStar : HasFDerivAt yStar dyStar μ)
    {drY : E(n) →L[ℝ] E(n)} {drMu : E(P.Nμ) →L[ℝ] E(n)} (hr : HasFDerivAt
      (fun p : E(n) × E(P.Nμ) ↦ romResidual P Phi p.1 p.2) (drY.comp (fst ℝ _ _) +
        drMu.comp (snd ℝ _ _)) (yStar μ, μ)) {dℓY : StrongDual ℝ E(n)}
    {dℓMu : StrongDual ℝ E(P.Nμ)} (hℓ : HasFDerivAt (fun p : E(n) × E(P.Nμ) ↦
      romAugLag P Phi p.1 p.2 θ τ) (dℓY.comp (fst ℝ _ _) + dℓMu.comp (snd ℝ _ _)) (yStar μ, μ))
    (hr_zero : ∀ᶠ ν in nhds μ, romResidual P Phi (yStar ν) ν = 0) {lamStar : E(n)}
    (hadj : romAdjointResidual P Phi lamStar (yStar μ) μ θ τ = 0) :
    gradient (fun ν ↦ romReducedAugLag P Phi yStar ν θ τ) μ =
      romGradReconstructVec P Phi lamStar (yStar μ) μ θ τ :=
  (hasGradientAt_romReducedAugLag P Phi hyStar hr hℓ hr_zero hadj).gradient
/-- ROM sensitivity residual `r̂_Φ^∂(w, y, μ) = ∂_y r̂_Φ(y, μ) w + ∂_μ r̂_Φ(y, μ)`. -/
def romSensResidual (w : E(P.Nμ) →L[ℝ] E(n)) (y : E(n)) (μ : E(P.Nμ)) : E(P.Nμ) →L[ℝ] E(n) :=
  (fderiv ℝ (fun v ↦ romResidual P Phi v μ) y).comp w + fderiv ℝ (fun ν ↦ romResidual P Phi y ν) μ
lemma romSensResidual_def (w : E(P.Nμ) →L[ℝ] E(n)) (y : E(n)) (μ : E(P.Nμ)) :
    romSensResidual P Phi w y μ = (fderiv ℝ (fun v ↦ romResidual P Phi v μ) y).comp w +
      fderiv ℝ (fun ν ↦ romResidual P Phi y ν) μ := by rfl

/-! ### 3. Empirical quadrature procedure (EQP) hyperreduction (Section 3.2.1) -/

/-- Unit EQP weight vector `1 ∈ ℝ^{N_e}` (`\onebold`). -/
def allOnesWeights (Ne : ℕ) : E(Ne) := WithLp.toLp 2 (fun _ ↦ 1)
@[simp] lemma allOnesWeights_apply (Ne : ℕ) (e : Fin Ne) : allOnesWeights Ne e = 1 := by rfl
/-- Hyperreduced EQP residual `r̃_Φ(y, μ; ρ)` (`eqn:eqp_elem_res`). -/
def eqpResidual (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) : E(n) :=
  ∑ e : Fin P.Ne, ρ e • matToCLM (romElemBasis P Phi e)ᵀ
    (P.re e (matToCLM (romElemBasis P Phi e) y) (matToCLM (romNeighborBasis P Phi e) y) μ)
lemma eqpResidual_def (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) :
    eqpResidual P Phi y μ ρ = ∑ e : Fin P.Ne, ρ e • matToCLM (romElemBasis P Phi e)ᵀ
      (P.re e (matToCLM (romElemBasis P Phi e) y) (matToCLM (romNeighborBasis P Phi e) y) μ) := by
  rfl
/-- Unique EQP primal solution predicate on `P.Dcal` for weights `ρ`. -/
def IsUniqueEqpPrimalSol (ρ : E(P.Ne)) (yStar : E(P.Nμ) → E(n)) : Prop := ∀ μ ∈ P.Dcal,
  eqpResidual P Phi (yStar μ) μ ρ = 0 ∧ ∀ y, eqpResidual P Phi y μ ρ = 0 → y = yStar μ
lemma isUniqueEqpPrimalSol_iff (ρ : E(P.Ne)) (yStar : E(P.Nμ) → E(n)) :
    IsUniqueEqpPrimalSol P Phi ρ yStar ↔ ∀ μ ∈ P.Dcal,
      eqpResidual P Phi (yStar μ) μ ρ = 0 ∧ ∀ y, eqpResidual P Phi y μ ρ = 0 → y = yStar μ :=
  Iff.rfl
/-- Hyperreduced EQP quantity of interest `j̃_Φ(y, μ; ρ)`. -/
def eqpQoi (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) : ℝ :=
  ∑ e : Fin P.Ne, ρ e * P.je e (matToCLM (romElemBasis P Phi e) y) μ
lemma eqpQoi_def (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) :
    eqpQoi P Phi y μ ρ = ∑ e : Fin P.Ne, ρ e * P.je e (matToCLM (romElemBasis P Phi e) y) μ := by
  rfl
/-- Hyperreduced EQP side constraint vector `c̃_Φ(y, μ; ρ)`. -/
def eqpSideConstraint (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) : E(P.Nc) :=
  ∑ e : Fin P.Ne, ρ e • P.ce e (matToCLM (romElemBasis P Phi e) y) μ
lemma eqpSideConstraint_def (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) :
    eqpSideConstraint P Phi y μ ρ =
      ∑ e : Fin P.Ne, ρ e • P.ce e (matToCLM (romElemBasis P Phi e) y) μ := by rfl
/-- Lagrangian part of the EQP augmented Lagrangian `ℓ̃_Φ^L(y, μ; ρ, θ)`. -/
def eqpAugLagLagrangian (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) : ℝ :=
  eqpQoi P Phi y μ ρ - ⟪θ, eqpSideConstraint P Phi y μ ρ⟫_ℝ
lemma eqpAugLagLagrangian_def (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) :
    eqpAugLagLagrangian P Phi y μ ρ θ =
      eqpQoi P Phi y μ ρ - ⟪θ, eqpSideConstraint P Phi y μ ρ⟫_ℝ := by rfl
/-- Hyperreduced EQP augmented Lagrangian `ℓ̃_Φ(y, μ; ρ, θ, τ)` (`eqn:eqp_elem_f`). -/
def eqpAugLag (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) : ℝ :=
  eqpAugLagLagrangian P Phi y μ ρ θ + (τ / 2) * ‖eqpSideConstraint P Phi y μ ρ‖ ^ 2
lemma eqpAugLag_def (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    eqpAugLag P Phi y μ ρ θ τ =
      eqpAugLagLagrangian P Phi y μ ρ θ + (τ / 2) * ‖eqpSideConstraint P Phi y μ ρ‖ ^ 2 := by
  rfl
/-- Reduced-space EQP augmented Lagrangian `f̃_Φ(μ; ρ, θ, τ)`. -/
def eqpReducedAugLag (yStar : E(P.Nμ) → E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc))
    (τ : ℝ) : ℝ := eqpAugLag P Phi (yStar μ) μ ρ θ τ
lemma eqpReducedAugLag_def (yStar : E(P.Nμ) → E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc))
    (τ : ℝ) : eqpReducedAugLag P Phi yStar μ ρ θ τ = eqpAugLag P Phi (yStar μ) μ ρ θ τ := by rfl
/-- EQP adjoint residual `r̃_Φ^λ(z, y, μ; ρ, θ, τ)` (`eqn:eqp:res_adj`). -/
def eqpAdjointResidual (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) : E(n) :=
  (fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y).adjoint z -
    gradient (fun w ↦ eqpAugLag P Phi w μ ρ θ τ) y
lemma eqpAdjointResidual_def (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    eqpAdjointResidual P Phi z y μ ρ θ τ =
      (fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y).adjoint z -
        gradient (fun w ↦ eqpAugLag P Phi w μ ρ θ τ) y := by rfl
/-- Lagrangian part of the EQP adjoint residual `r̃_Φ^{L,λ}(z, y, μ; ρ, θ)`. -/
def eqpAdjointLagrangian (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) : E(n) :=
  (fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y).adjoint z -
    gradient (fun w ↦ eqpQoi P Phi w μ ρ) y +
    (fderiv ℝ (fun w ↦ eqpSideConstraint P Phi w μ ρ) y).adjoint θ
lemma eqpAdjointLagrangian_def (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) :
    eqpAdjointLagrangian P Phi z y μ ρ θ =
      (fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y).adjoint z -
        gradient (fun w ↦ eqpQoi P Phi w μ ρ) y +
        (fderiv ℝ (fun w ↦ eqpSideConstraint P Phi w μ ρ) y).adjoint θ := by rfl
/-- Regrouped form of the EQP adjoint residual. -/
theorem eqpAdjointResidual_eq_regroup (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc))
    (τ : ℝ) (hj : DifferentiableAt ℝ (fun w ↦ eqpQoi P Phi w μ ρ) y)
    (hc : DifferentiableAt ℝ (fun w ↦ eqpSideConstraint P Phi w μ ρ) y) :
    eqpAdjointResidual P Phi z y μ ρ θ τ = eqpAdjointLagrangian P Phi z y μ ρ θ -
      τ • (fderiv ℝ (fun w ↦ eqpSideConstraint P Phi w μ ρ) y).adjoint
        (eqpSideConstraint P Phi y μ ρ) :=
  adjointResidual_regroup_aux (fun w ↦ eqpResidual P Phi w μ ρ) (fun w ↦ eqpQoi P Phi w μ ρ)
    (fun w ↦ eqpSideConstraint P Phi w μ ρ) z y θ τ hj hc
/-- Unassembled elemental decomposition of `eqpAdjointResidual` (`eqn:eqp_elem_rlam`). -/
theorem eqpAdjointResidual_eq_unassembled (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne))
    (θ : E(P.Nc)) (τ : ℝ)
    (hre : ∀ e, DifferentiableAt ℝ (fun p : E(P.Nue e) × E(P.Nue' e) ↦ P.re e p.1 p.2 μ)
      (matToCLM (romElemBasis P Phi e) y, matToCLM (romNeighborBasis P Phi e) y))
    (hje : ∀ e, DifferentiableAt ℝ (fun v ↦ P.je e v μ) (matToCLM (romElemBasis P Phi e) y))
    (hce : ∀ e, DifferentiableAt ℝ (fun v ↦ P.ce e v μ) (matToCLM (romElemBasis P Phi e) y)) :
    eqpAdjointResidual P Phi z y μ ρ θ τ =
      ∑ e : Fin P.Ne, ρ e • romAdjointElemLagrangian P Phi e z y μ θ -
        τ • (∑ e : Fin P.Ne, ρ e • matToCLM (romElemBasis P Phi e)ᵀ
          ((fderiv ℝ (fun v ↦ P.ce e v μ) (matToCLM (romElemBasis P Phi e) y)).adjoint
            (∑ e' : Fin P.Ne, ρ e' • P.ce e' (matToCLM (romElemBasis P Phi e') y) μ))) := by
  have hr_f : HasFDerivAt (fun w ↦ eqpResidual P Phi w μ ρ) _ y :=
    hasFDerivAt_weighted_elem_res_y P Phi y μ ρ hre
  have hj_g : HasGradientAt (fun w ↦ eqpQoi P Phi w μ ρ) _ y :=
    hasGradientAt_weighted_elem_je_y P Phi y μ ρ hje
  have hc_f : HasFDerivAt (fun w ↦ eqpSideConstraint P Phi w μ ρ) _ y :=
    hasFDerivAt_weighted_elem_ce_y P Phi y μ ρ hce
  have hc_adj (v : E(P.Nc)) :
      (∑ e : Fin P.Ne, ρ e • ((fderiv ℝ (fun u ↦ P.ce e u μ) (matToCLM (romElemBasis P Phi e)
        y)).comp (matToCLM (romElemBasis P Phi e)))).adjoint v = ∑ e : Fin P.Ne, ρ e • matToCLM
        (romElemBasis P Phi e)ᵀ ((fderiv ℝ (fun u ↦ P.ce e u μ) (matToCLM
          (romElemBasis P Phi e) y)).adjoint v) := by
    simp [map_sum, ContinuousLinearMap.adjoint_comp, adjoint_matToCLM]
  rw [eqpAdjointResidual_eq_regroup P Phi z y μ ρ θ τ hj_g.differentiableAt hc_f.differentiableAt,
    eqpAdjointLagrangian, hr_f.fderiv, hj_g.gradient, hc_f.fderiv, hc_adj θ, hc_adj _]
  simp only [map_sum, map_add, map_smul, add_apply, ContinuousLinearMap.adjoint_comp,
    adjoint_matToCLM, Matrix.transpose_transpose, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, romAdjointElemLagrangian, eqpSideConstraint, smul_add,
    smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]; abel
/-- Unique EQP adjoint solution under invertibility of the EQP residual Jacobian. -/
def eqpAdjointSolOfInvertible (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc))
    (τ : ℝ) : E(n) := (fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y).adjoint.inverse
  (gradient (fun w ↦ eqpAugLag P Phi w μ ρ θ τ) y)
/-- Characterization of solutions to `eqpAdjointResidual = 0` under invertibility. -/
theorem eqpAdjointResidual_eq_zero_iff_of_isInvertible {y : E(n)} {μ : E(P.Nμ)} {ρ : E(P.Ne)}
    {θ : E(P.Nc)} {τ : ℝ}
    (hinv : ((fderiv ℝ (fun w ↦ eqpResidual P Phi w μ ρ) y).adjoint).IsInvertible) (z : E(n)) :
    eqpAdjointResidual P Phi z y μ ρ θ τ = 0 ↔ z = eqpAdjointSolOfInvertible P Phi y μ ρ θ τ :=
  adjoint_sub_gradient_eq_zero_iff _ _ hinv z
/-- Row-functional EQP gradient reconstruction operator `g̃_Φ^λ(z, y, μ; ρ, θ, τ)`. -/
def eqpGradReconstruct (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    StrongDual ℝ E(P.Nμ) := fderiv ℝ (fun ν ↦ eqpAugLag P Phi y ν ρ θ τ) μ -
  (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ)
lemma eqpGradReconstruct_def (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    eqpGradReconstruct P Phi z y μ ρ θ τ = fderiv ℝ (fun ν ↦ eqpAugLag P Phi y ν ρ θ τ) μ -
      (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ) := by rfl
/-- Column-vector form `(g̃_Φ^λ)ᵀ` in `ℝ^{N_μ}`. -/
def eqpGradReconstructVec (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    E(P.Nμ) := gradient (fun ν ↦ eqpAugLag P Phi y ν ρ θ τ) μ -
  (fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ).adjoint z
/-- `InnerProductSpace.toDual` maps `eqpGradReconstructVec` to `eqpGradReconstruct`. -/
theorem toDual_eqpGradReconstructVec (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc))
    (τ : ℝ) (hℓ : DifferentiableAt ℝ (fun ν ↦ eqpAugLag P Phi y ν ρ θ τ) μ) :
    InnerProductSpace.toDual ℝ E(P.Nμ) (eqpGradReconstructVec P Phi z y μ ρ θ τ) =
      eqpGradReconstruct P Phi z y μ ρ θ τ :=
  toDual_gradReconstructVec_aux (fun ν ↦ eqpAugLag P Phi y ν ρ θ τ)
    (fun ν ↦ eqpResidual P Phi y ν ρ) z μ hℓ
/-- Lagrangian part of the EQP gradient reconstruction operator `g̃_Φ^{L,λ}`. -/
def eqpGradReconstructLagrangian (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) :
    StrongDual ℝ E(P.Nμ) := fderiv ℝ (fun ν ↦ eqpQoi P Phi y ν ρ) μ -
  (innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ eqpSideConstraint P Phi y ν ρ) μ) -
  (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ)
lemma eqpGradReconstructLagrangian_def (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) :
    eqpGradReconstructLagrangian P Phi z y μ ρ θ = fderiv ℝ (fun ν ↦ eqpQoi P Phi y ν ρ) μ -
      (innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ eqpSideConstraint P Phi y ν ρ) μ) -
      (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ) := by rfl
/-- Regrouped form of `eqpGradReconstruct`. -/
theorem eqpGradReconstruct_eq_regroup (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc))
    (τ : ℝ) (hj : DifferentiableAt ℝ (fun ν ↦ eqpQoi P Phi y ν ρ) μ)
    (hc : DifferentiableAt ℝ (fun ν ↦ eqpSideConstraint P Phi y ν ρ) μ) :
    eqpGradReconstruct P Phi z y μ ρ θ τ = eqpGradReconstructLagrangian P Phi z y μ ρ θ +
      τ • (innerSL ℝ (eqpSideConstraint P Phi y μ ρ)).comp
        (fderiv ℝ (fun ν ↦ eqpSideConstraint P Phi y ν ρ) μ) := by
  rw [eqpGradReconstruct, eqpGradReconstructLagrangian, show (fun ν ↦ eqpAugLag P Phi y ν ρ θ τ) =
    fun ν ↦ (eqpQoi P Phi y ν ρ - ⟪θ, eqpSideConstraint P Phi y ν ρ⟫_ℝ) +
      (τ / 2) * ‖eqpSideConstraint P Phi y ν ρ‖ ^ 2 from rfl, gradReconstruct_regroup_aux
    (fun ν ↦ eqpQoi P Phi y ν ρ) (fun ν ↦ eqpSideConstraint P Phi y ν ρ) μ θ τ hj hc]; abel
/-- Unassembled elemental decomposition of `eqpGradReconstruct` (`eqn:eqp_elem_glam`). -/
theorem eqpGradReconstruct_eq_unassembled (z y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc))
    (τ : ℝ)
    (hre : ∀ e, DifferentiableAt ℝ (fun ν ↦ P.re e (matToCLM (romElemBasis P Phi e) y)
      (matToCLM (romNeighborBasis P Phi e) y) ν) μ)
    (hje : ∀ e, DifferentiableAt ℝ (fun ν ↦ P.je e (matToCLM (romElemBasis P Phi e) y) ν) μ)
    (hce : ∀ e, DifferentiableAt ℝ (fun ν ↦ P.ce e (matToCLM (romElemBasis P Phi e) y) ν) μ) :
    eqpGradReconstruct P Phi z y μ ρ θ τ =
      ∑ e : Fin P.Ne, ρ e • romGradReconstructElemLagrangian P Phi e z y μ θ +
        τ • (innerSL ℝ (∑ e : Fin P.Ne,
          ρ e • P.ce e (matToCLM (romElemBasis P Phi e) y) μ)).comp (∑ e : Fin P.Ne,
            ρ e • fderiv ℝ (fun ν ↦ P.ce e (matToCLM (romElemBasis P Phi e) y) ν) μ) := by
  have hj_f : HasFDerivAt (fun ν ↦ eqpQoi P Phi y ν ρ) _ μ :=
    HasFDerivAt.fun_sum fun e _ ↦ (hje e).hasFDerivAt.const_smul (ρ e)
  have hc_f : HasFDerivAt (fun ν ↦ eqpSideConstraint P Phi y ν ρ) _ μ :=
    HasFDerivAt.fun_sum fun e _ ↦ (hce e).hasFDerivAt.const_smul (ρ e)
  have hr_f : HasFDerivAt (fun ν ↦ eqpResidual P Phi y ν ρ) _ μ :=
    HasFDerivAt.fun_sum fun e _ ↦ ((matToCLM (romElemBasis P Phi e)ᵀ).hasFDerivAt.comp μ
      (hre e).hasFDerivAt).const_smul (ρ e)
  rw [eqpGradReconstruct_eq_regroup P Phi z y μ ρ θ τ hj_f.differentiableAt hc_f.differentiableAt,
    eqpGradReconstructLagrangian, hj_f.fderiv, hc_f.fderiv, hr_f.fderiv]
  refine congrArg₂ (· + τ • ·) ?_ rfl
  ext v; simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, romGradReconstructElemLagrangian,
    smul_eq_mul, inner_sum, inner_smul_right, inner_matToCLM_right, Matrix.transpose_transpose,
    Finset.sum_sub_distrib, mul_sub]
/-- **EQP adjoint gradient identity**: gradient of `eqpReducedAugLag` at `μ`. -/
theorem hasGradientAt_eqpReducedAugLag {yStar : E(P.Nμ) → E(n)} {μ : E(P.Nμ)} {ρ : E(P.Ne)}
    {θ : E(P.Nc)} {τ : ℝ} {dyStar : E(P.Nμ) →L[ℝ] E(n)} (hyStar : HasFDerivAt yStar dyStar μ)
    {drY : E(n) →L[ℝ] E(n)} {drMu : E(P.Nμ) →L[ℝ] E(n)} (hr : HasFDerivAt
      (fun p : E(n) × E(P.Nμ) ↦ eqpResidual P Phi p.1 p.2 ρ) (drY.comp (fst ℝ _ _) +
        drMu.comp (snd ℝ _ _)) (yStar μ, μ)) {dℓY : StrongDual ℝ E(n)}
    {dℓMu : StrongDual ℝ E(P.Nμ)} (hℓ : HasFDerivAt (fun p : E(n) × E(P.Nμ) ↦
      eqpAugLag P Phi p.1 p.2 ρ θ τ) (dℓY.comp (fst ℝ _ _) + dℓMu.comp (snd ℝ _ _)) (yStar μ, μ))
    (hr_zero : ∀ᶠ ν in nhds μ, eqpResidual P Phi (yStar ν) ν ρ = 0) {lamStar : E(n)}
    (hadj : eqpAdjointResidual P Phi lamStar (yStar μ) μ ρ θ τ = 0) :
    HasGradientAt (fun ν ↦ eqpReducedAugLag P Phi yStar ν ρ θ τ)
      (eqpGradReconstructVec P Phi lamStar (yStar μ) μ ρ θ τ) μ :=
  hasGradientAt_adjoint_system (fun w ν ↦ eqpResidual P Phi w ν ρ)
    (fun w ν ↦ eqpAugLag P Phi w ν ρ θ τ) hyStar hr hℓ hr_zero hadj
/-- Equality form of the EQP adjoint gradient identity. -/
theorem gradient_eqpReducedAugLag {yStar : E(P.Nμ) → E(n)} {μ : E(P.Nμ)} {ρ : E(P.Ne)}
    {θ : E(P.Nc)} {τ : ℝ} {dyStar : E(P.Nμ) →L[ℝ] E(n)} (hyStar : HasFDerivAt yStar dyStar μ)
    {drY : E(n) →L[ℝ] E(n)} {drMu : E(P.Nμ) →L[ℝ] E(n)} (hr : HasFDerivAt
      (fun p : E(n) × E(P.Nμ) ↦ eqpResidual P Phi p.1 p.2 ρ) (drY.comp (fst ℝ _ _) +
        drMu.comp (snd ℝ _ _)) (yStar μ, μ)) {dℓY : StrongDual ℝ E(n)}
    {dℓMu : StrongDual ℝ E(P.Nμ)} (hℓ : HasFDerivAt (fun p : E(n) × E(P.Nμ) ↦
      eqpAugLag P Phi p.1 p.2 ρ θ τ) (dℓY.comp (fst ℝ _ _) + dℓMu.comp (snd ℝ _ _)) (yStar μ, μ))
    (hr_zero : ∀ᶠ ν in nhds μ, eqpResidual P Phi (yStar ν) ν ρ = 0) {lamStar : E(n)}
    (hadj : eqpAdjointResidual P Phi lamStar (yStar μ) μ ρ θ τ = 0) :
    gradient (fun ν ↦ eqpReducedAugLag P Phi yStar ν ρ θ τ) μ =
      eqpGradReconstructVec P Phi lamStar (yStar μ) μ ρ θ τ :=
  (hasGradientAt_eqpReducedAugLag P Phi hyStar hr hℓ hr_zero hadj).gradient
/-- EQP sensitivity residual `r̃_Φ^∂(w, y, μ; ρ)` (`eqn:eqp:res_sens`). -/
def eqpSensResidual (w : E(P.Nμ) →L[ℝ] E(n)) (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) :
    E(P.Nμ) →L[ℝ] E(n) := (fderiv ℝ (fun v ↦ eqpResidual P Phi v μ ρ) y).comp w +
  fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ
lemma eqpSensResidual_def (w : E(P.Nμ) →L[ℝ] E(n)) (y : E(n)) (μ : E(P.Nμ)) (ρ : E(P.Ne)) :
    eqpSensResidual P Phi w y μ ρ = (fderiv ℝ (fun v ↦ eqpResidual P Phi v μ ρ) y).comp w +
      fderiv ℝ (fun ν ↦ eqpResidual P Phi y ν ρ) μ := by rfl
/-- Unassembled elemental decomposition of `eqpSensResidual` (`eqn:eqp:res_sens_elem`). -/
theorem eqpSensResidual_eq_unassembled (w : E(P.Nμ) →L[ℝ] E(n)) (y : E(n)) (μ : E(P.Nμ))
    (ρ : E(P.Ne))
    (hre_u : ∀ e, DifferentiableAt ℝ (fun p : E(P.Nue e) × E(P.Nue' e) ↦ P.re e p.1 p.2 μ)
      (matToCLM (romElemBasis P Phi e) y, matToCLM (romNeighborBasis P Phi e) y))
    (hre_mu : ∀ e, DifferentiableAt ℝ (fun ν ↦ P.re e (matToCLM (romElemBasis P Phi e) y)
      (matToCLM (romNeighborBasis P Phi e) y) ν) μ) :
    eqpSensResidual P Phi w y μ ρ = ∑ e : Fin P.Ne, ρ e • ((matToCLM (romElemBasis P Phi e)ᵀ).comp
      ((fderiv ℝ (fun v ↦ P.re e v (matToCLM (romNeighborBasis P Phi e) y) μ)
        (matToCLM (romElemBasis P Phi e) y)).comp ((matToCLM (romElemBasis P Phi e)).comp w)) +
      (matToCLM (romElemBasis P Phi e)ᵀ).comp ((fderiv ℝ (fun v' ↦ P.re e
        (matToCLM (romElemBasis P Phi e) y) v' μ) (matToCLM (romNeighborBasis P Phi e) y)).comp
        ((matToCLM (romNeighborBasis P Phi e)).comp w)) +
      (matToCLM (romElemBasis P Phi e)ᵀ).comp (fderiv ℝ (fun ν ↦ P.re e
        (matToCLM (romElemBasis P Phi e) y) (matToCLM (romNeighborBasis P Phi e) y) ν) μ)) := by
  have hfd_u : HasFDerivAt (fun v ↦ eqpResidual P Phi v μ ρ) _ y :=
    hasFDerivAt_weighted_elem_res_y P Phi y μ ρ hre_u
  have hfd_mu : HasFDerivAt (fun ν ↦ eqpResidual P Phi y ν ρ) _ μ :=
    HasFDerivAt.fun_sum fun e _ ↦ ((matToCLM (romElemBasis P Phi e)ᵀ).hasFDerivAt.comp μ
      (hre_mu e).hasFDerivAt).const_smul (ρ e)
  rw [eqpSensResidual, hfd_u.fderiv, hfd_mu.fderiv]
  ext x i; simp [ContinuousLinearMap.comp_apply, Finset.sum_apply, Finset.sum_add_distrib]

/-! #### Consistency at unit weights (`rem:rho_one`) and ROM unassembled corollaries -/

/-- At `ρ = 1`, `eqpResidual` agrees with `romResidual` (`rem:rho_one`). -/
@[simp] theorem eqpResidual_allOnes (y : E(n)) (μ : E(P.Nμ)) :
    eqpResidual P Phi y μ (allOnesWeights P.Ne) = romResidual P Phi y μ := by
  simp [eqpResidual, romResidual_eq_unassembled]
/-- At `ρ = 1`, `eqpQoi` agrees with `romQoi`. -/
@[simp] theorem eqpQoi_allOnes (y : E(n)) (μ : E(P.Nμ)) :
    eqpQoi P Phi y μ (allOnesWeights P.Ne) = romQoi P Phi y μ := by
  simp [eqpQoi, romQoi_eq_unassembled]
/-- At `ρ = 1`, `eqpSideConstraint` agrees with `romSideConstraint`. -/
@[simp] theorem eqpSideConstraint_allOnes (y : E(n)) (μ : E(P.Nμ)) :
    eqpSideConstraint P Phi y μ (allOnesWeights P.Ne) = romSideConstraint P Phi y μ := by
  simp [eqpSideConstraint, romSideConstraint_eq_unassembled]
/-- At `ρ = 1`, `eqpAugLagLagrangian` agrees with `romAugLagLagrangian`. -/
@[simp] theorem eqpAugLagLagrangian_allOnes (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) :
    eqpAugLagLagrangian P Phi y μ (allOnesWeights P.Ne) θ = romAugLagLagrangian P Phi y μ θ := by
  simp [eqpAugLagLagrangian, romAugLagLagrangian, augLagLagrangian_def, romQoi_def,
    romSideConstraint_def]
/-- At `ρ = 1`, `eqpAugLag` agrees with `romAugLag`. -/
@[simp] theorem eqpAugLag_allOnes (y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    eqpAugLag P Phi y μ (allOnesWeights P.Ne) θ τ = romAugLag P Phi y μ θ τ := by
  simp [eqpAugLag, romAugLag, augLag_def, augLagLagrangian_def, romAugLagLagrangian,
    romSideConstraint_def]
/-- At `ρ = 1`, `∂_y c̃_Φ` agrees with `∂_y ĉ_Φ`. -/
theorem fderiv_eqpSideConstraint_y_allOnes (y : E(n)) (μ : E(P.Nμ)) :
    fderiv ℝ (fun w ↦ eqpSideConstraint P Phi w μ (allOnesWeights P.Ne)) y =
      fderiv ℝ (fun w ↦ romSideConstraint P Phi w μ) y :=
  congrArg (fun f ↦ fderiv ℝ f y) (funext (eqpSideConstraint_allOnes P Phi · μ))
/-- At `ρ = 1`, `∂_μ c̃_Φ` agrees with `∂_μ ĉ_Φ`. -/
theorem fderiv_eqpSideConstraint_mu_allOnes (y : E(n)) (μ : E(P.Nμ)) :
    fderiv ℝ (fun ν ↦ eqpSideConstraint P Phi y ν (allOnesWeights P.Ne)) μ =
      fderiv ℝ (fun ν ↦ romSideConstraint P Phi y ν) μ :=
  congrArg (fun f ↦ fderiv ℝ f μ) (funext (eqpSideConstraint_allOnes P Phi y ·))
/-- At `ρ = 1`, `eqpAdjointLagrangian` agrees with `romAdjointLagrangian`. -/
@[simp] theorem eqpAdjointLagrangian_allOnes (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) :
    eqpAdjointLagrangian P Phi z y μ (allOnesWeights P.Ne) θ =
      romAdjointLagrangian P Phi z y μ θ := by
  simp only [eqpAdjointLagrangian, romAdjointLagrangian, funext (eqpResidual_allOnes P Phi · μ),
    funext (eqpQoi_allOnes P Phi · μ), fderiv_eqpSideConstraint_y_allOnes]
/-- At `ρ = 1`, `eqpAdjointResidual` agrees with `romAdjointResidual` (`rem:rho_one`). -/
@[simp] theorem eqpAdjointResidual_allOnes (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    eqpAdjointResidual P Phi z y μ (allOnesWeights P.Ne) θ τ =
      romAdjointResidual P Phi z y μ θ τ := by
  simp only [eqpAdjointResidual, romAdjointResidual, funext (eqpResidual_allOnes P Phi · μ),
    funext (eqpAugLag_allOnes P Phi · μ θ τ)]
/-- At `ρ = 1`, `eqpGradReconstructLagrangian` agrees with `romGradReconstructLagrangian`. -/
@[simp] theorem eqpGradReconstructLagrangian_allOnes (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) :
    eqpGradReconstructLagrangian P Phi z y μ (allOnesWeights P.Ne) θ =
      romGradReconstructLagrangian P Phi z y μ θ := by
  simp only [eqpGradReconstructLagrangian, romGradReconstructLagrangian,
    funext (eqpQoi_allOnes P Phi y ·), funext (eqpResidual_allOnes P Phi y ·),
    fderiv_eqpSideConstraint_mu_allOnes]
/-- At `ρ = 1`, `eqpGradReconstruct` agrees with `romGradReconstruct` (`rem:rho_one`). -/
@[simp] theorem eqpGradReconstruct_allOnes (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    eqpGradReconstruct P Phi z y μ (allOnesWeights P.Ne) θ τ =
      romGradReconstruct P Phi z y μ θ τ := by
  simp only [eqpGradReconstruct, romGradReconstruct, funext (eqpAugLag_allOnes P Phi y · θ τ),
    funext (eqpResidual_allOnes P Phi y ·)]
/-- At `ρ = 1`, `eqpGradReconstructVec` agrees with `romGradReconstructVec`. -/
@[simp] theorem eqpGradReconstructVec_allOnes (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) :
    eqpGradReconstructVec P Phi z y μ (allOnesWeights P.Ne) θ τ =
      romGradReconstructVec P Phi z y μ θ τ := by
  simp only [eqpGradReconstructVec, romGradReconstructVec,
    funext (eqpAugLag_allOnes P Phi y · θ τ), funext (eqpResidual_allOnes P Phi y ·)]
/-- At `ρ = 1`, `eqpSensResidual` agrees with `romSensResidual` (`rem:rho_one`). -/
@[simp] theorem eqpSensResidual_allOnes (w : E(P.Nμ) →L[ℝ] E(n)) (y : E(n)) (μ : E(P.Nμ)) :
    eqpSensResidual P Phi w y μ (allOnesWeights P.Ne) = romSensResidual P Phi w y μ := by
  simp only [eqpSensResidual, romSensResidual, funext (eqpResidual_allOnes P Phi · μ),
    funext (eqpResidual_allOnes P Phi y ·)]
/-- Unassembled elemental decomposition of `romAdjointResidual` (`eqn:rom_elem_adj_res`). -/
theorem romAdjointResidual_eq_unassembled (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ)
    (hre : ∀ e, DifferentiableAt ℝ (fun p : E(P.Nue e) × E(P.Nue' e) ↦ P.re e p.1 p.2 μ)
      (matToCLM (romElemBasis P Phi e) y, matToCLM (romNeighborBasis P Phi e) y))
    (hje : ∀ e, DifferentiableAt ℝ (fun v ↦ P.je e v μ) (matToCLM (romElemBasis P Phi e) y))
    (hce : ∀ e, DifferentiableAt ℝ (fun v ↦ P.ce e v μ) (matToCLM (romElemBasis P Phi e) y)) :
    romAdjointResidual P Phi z y μ θ τ =
      ∑ e : Fin P.Ne, romAdjointElemLagrangian P Phi e z y μ θ -
        τ • (∑ e : Fin P.Ne, matToCLM (romElemBasis P Phi e)ᵀ
          ((fderiv ℝ (fun v ↦ P.ce e v μ) (matToCLM (romElemBasis P Phi e) y)).adjoint
            (∑ e' : Fin P.Ne, P.ce e' (matToCLM (romElemBasis P Phi e') y) μ))) := by
  rw [← eqpAdjointResidual_allOnes,
    eqpAdjointResidual_eq_unassembled P Phi z y μ (allOnesWeights P.Ne) θ τ hre hje hce]; simp
/-- Unassembled elemental decomposition of `romGradReconstruct` (`eqn:rom_elem_grad`). -/
theorem romGradReconstruct_eq_unassembled (z y : E(n)) (μ : E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ)
    (hre : ∀ e, DifferentiableAt ℝ (fun ν ↦ P.re e (matToCLM (romElemBasis P Phi e) y)
      (matToCLM (romNeighborBasis P Phi e) y) ν) μ)
    (hje : ∀ e, DifferentiableAt ℝ (fun ν ↦ P.je e (matToCLM (romElemBasis P Phi e) y) ν) μ)
    (hce : ∀ e, DifferentiableAt ℝ (fun ν ↦ P.ce e (matToCLM (romElemBasis P Phi e) y) ν) μ) :
    romGradReconstruct P Phi z y μ θ τ =
      ∑ e : Fin P.Ne, romGradReconstructElemLagrangian P Phi e z y μ θ +
        τ • (innerSL ℝ (∑ e : Fin P.Ne, P.ce e (matToCLM (romElemBasis P Phi e) y) μ)).comp
          (∑ e : Fin P.Ne,
            fderiv ℝ (fun ν ↦ P.ce e (matToCLM (romElemBasis P Phi e) y) ν) μ) := by
  rw [← eqpGradReconstruct_allOnes,
    eqpGradReconstruct_eq_unassembled P Phi z y μ (allOnesWeights P.Ne) θ τ hre hje hce]; simp
/-- Unassembled elemental decomposition of `romSensResidual` (`eqn:rom_sens_elem`). -/
theorem romSensResidual_eq_unassembled (w : E(P.Nμ) →L[ℝ] E(n)) (y : E(n)) (μ : E(P.Nμ))
    (hre_u : ∀ e, DifferentiableAt ℝ (fun p : E(P.Nue e) × E(P.Nue' e) ↦ P.re e p.1 p.2 μ)
      (matToCLM (romElemBasis P Phi e) y, matToCLM (romNeighborBasis P Phi e) y))
    (hre_mu : ∀ e, DifferentiableAt ℝ (fun ν ↦ P.re e (matToCLM (romElemBasis P Phi e) y)
      (matToCLM (romNeighborBasis P Phi e) y) ν) μ) :
    romSensResidual P Phi w y μ = ∑ e : Fin P.Ne, ((matToCLM (romElemBasis P Phi e)ᵀ).comp
      ((fderiv ℝ (fun v ↦ P.re e v (matToCLM (romNeighborBasis P Phi e) y) μ)
        (matToCLM (romElemBasis P Phi e) y)).comp ((matToCLM (romElemBasis P Phi e)).comp w)) +
      (matToCLM (romElemBasis P Phi e)ᵀ).comp ((fderiv ℝ (fun v' ↦ P.re e
        (matToCLM (romElemBasis P Phi e) y) v' μ) (matToCLM (romNeighborBasis P Phi e) y)).comp
        ((matToCLM (romNeighborBasis P Phi e)).comp w)) +
      (matToCLM (romElemBasis P Phi e)ᵀ).comp (fderiv ℝ (fun ν ↦ P.re e
        (matToCLM (romElemBasis P Phi e) y) (matToCLM (romNeighborBasis P Phi e) y) ν) μ)) := by
  rw [← eqpSensResidual_allOnes,
    eqpSensResidual_eq_unassembled P Phi w y μ (allOnesWeights P.Ne) hre_u hre_mu]; simp

end RomEqp

/-! ### 4. EQP norms, training linear program, and feasibility (Section 3.2.2) -/

/-- Vector `ℓ^∞` norm `‖v‖_∞ = max_i |v_i|` on `EuclideanSpace ℝ (Fin d)`. -/
def linfVecNorm {d : ℕ} (v : E(d)) : ℝ := ((Finset.univ.sup fun i ↦ ‖v i‖₊ : NNReal) : ℝ)
lemma linfVecNorm_nonneg {d : ℕ} (v : E(d)) : 0 ≤ linfVecNorm v := NNReal.coe_nonneg _
@[simp] lemma linfVecNorm_zero {d : ℕ} : linfVecNorm (0 : E(d)) = 0 := by simp [linfVecNorm]
lemma linfVecNorm_le_iff {d : ℕ} {v : E(d)} {r : ℝ} (hr : 0 ≤ r) :
    linfVecNorm v ≤ r ↔ ∀ i, ‖v i‖ ≤ r := by
  lift r to NNReal using hr
  simp only [linfVecNorm, NNReal.coe_le_coe, Finset.sup_le_iff, Finset.mem_univ,
    forall_true_left, ← coe_nnNorm]
lemma linfVecNorm_le_norm {d : ℕ} (v : E(d)) : linfVecNorm v ≤ ‖v‖ :=
  (linfVecNorm_le_iff (norm_nonneg v)).mpr fun i ↦ PiLp.norm_apply_le v i
/-- Euclidean-to-`ℓ^∞` norm bound `‖v‖_2 ≤ √d ‖v‖_∞`. -/
theorem norm_le_sqrt_mul_linfVecNorm {d : ℕ} (v : E(d)) :
    ‖v‖ ≤ Real.sqrt d * linfVecNorm v := by
  have hle := (linfVecNorm_le_iff (linfVecNorm_nonneg v)).mp le_rfl
  have hsq : ‖v‖ ^ 2 ≤ d * linfVecNorm v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (Finset.sum_le_sum fun i _ ↦ sq_le_sq'
      (by linarith [norm_nonneg (v i), hle i]) (hle i)).trans_eq (by simp)
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (linfVecNorm_nonneg v),
    ← Real.sqrt_mul (Nat.cast_nonneg d)]; exact Real.sqrt_le_sqrt hsq
/-- Operator `ℓ^∞` norm `‖A‖_∞ = max_i ∑_j |A_{ij}|` for continuous linear maps. -/
def linfMapNorm {d₁ d₂ : ℕ} (A : E(d₂) →L[ℝ] E(d₁)) : ℝ :=
  ((Finset.univ.sup fun i : Fin d₁ ↦ ∑ j : Fin d₂, ‖A (EuclideanSpace.single j 1) i‖₊ : NNReal) :
    ℝ)
lemma linfMapNorm_nonneg {d₁ d₂ : ℕ} (A : E(d₂) →L[ℝ] E(d₁)) : 0 ≤ linfMapNorm A :=
  NNReal.coe_nonneg _
@[simp] lemma linfMapNorm_zero {d₁ d₂ : ℕ} : linfMapNorm (0 : E(d₂) →L[ℝ] E(d₁)) = 0 := by
  simp [linfMapNorm]
/-- Operator-to-`ℓ^∞` norm bound `‖A‖ ≤ √d₁ ‖A‖_∞`. -/
theorem norm_le_sqrt_mul_linfMapNorm {d₁ d₂ : ℕ} (A : E(d₂) →L[ℝ] E(d₁)) :
    ‖A‖ ≤ Real.sqrt d₁ * linfMapNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg d₁) (linfMapNorm_nonneg A)) fun v ↦ ?_
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hlinf : linfVecNorm (A v) ≤ linfMapNorm A * ‖v‖ := by
    refine (linfVecNorm_le_iff (mul_nonneg (linfMapNorm_nonneg A) (norm_nonneg v))).mpr
      fun i ↦ ?_
    have hAv : (A v) i = ∑ j, v j * A (EuclideanSpace.single j 1) i := by
      conv_lhs => rw [hv, map_sum]; simp [map_smul, smul_eq_mul]
    have hrow0 : (∑ j, ‖A (EuclideanSpace.single j 1) i‖₊ : ℝ) ≤ linfMapNorm A := by
      exact_mod_cast Finset.le_sup (f := fun i' : Fin d₁ ↦
        ∑ j : Fin d₂, ‖A (EuclideanSpace.single j 1) i'‖₊) (Finset.mem_univ i)
    have hrow : ∑ j, ‖A (EuclideanSpace.single j 1) i‖ ≤ linfMapNorm A := by
      simpa [NNReal.coe_sum, coe_nnNorm] using hrow0
    rw [hAv]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v j)
        (norm_nonneg _)))).trans ?_
    rw [← Finset.mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right hrow (norm_nonneg v)
  exact (norm_le_sqrt_mul_linfVecNorm (A v)).trans
    ((mul_le_mul_of_nonneg_left hlinf (Real.sqrt_nonneg d₁)).trans_eq (by ring))

/-- Collection of the nine tolerances `δ` in the EQP training linear program (`eqn:linprog`). -/
structure EqpTolerances where
  /-- Domain volume tolerance `δ_dv`. -/ δdv : ℝ
  /-- Primal residual tolerance `δ_rp`. -/ δrp : ℝ
  /-- Lagrangian adjoint residual tolerance `δ_lra`. -/ δlra : ℝ
  /-- Lagrangian gradient reconstruction tolerance `δ_lga`. -/ δlga : ℝ
  /-- Side constraint tolerance `δ_c`. -/ δc : ℝ
  /-- Constraint parameter-derivative tolerance `δ_dcμ`. -/ δdcμ : ℝ
  /-- Constraint reduced-state-derivative tolerance `δ_dcy`. -/ δdcy : ℝ
  /-- Sensitivity residual tolerance `δ_rs`. -/ δrs : ℝ
  /-- Lagrangian quantity-of-interest tolerance `δ_lq`. -/ δlq : ℝ

/-- Nonnegativity predicate on all nine EQP tolerances. -/
def EqpTolerances.Nonneg (δ : EqpTolerances) : Prop :=
  0 ≤ δ.δdv ∧ 0 ≤ δ.δrp ∧ 0 ≤ δ.δlra ∧ 0 ≤ δ.δlga ∧ 0 ≤ δ.δc ∧
    0 ≤ δ.δdcμ ∧ 0 ≤ δ.δdcy ∧ 0 ≤ δ.δrs ∧ 0 ≤ δ.δlq
/-- Definitional characterization of `EqpTolerances.Nonneg`. -/
theorem EqpTolerances.nonneg_iff (δ : EqpTolerances) :
    δ.Nonneg ↔ 0 ≤ δ.δdv ∧ 0 ≤ δ.δrp ∧ 0 ≤ δ.δlra ∧ 0 ≤ δ.δlga ∧ 0 ≤ δ.δc ∧
      0 ≤ δ.δdcμ ∧ 0 ≤ δ.δdcy ∧ 0 ≤ δ.δrs ∧ 0 ≤ δ.δlq := Iff.rfl
/-- Nonnegative EQP weights `C^{nn} = {ρ ∈ ℝ^{N_e} | ∀ e, 0 ≤ ρ e}`. -/
def eqpNonnegSet (Ne : ℕ) : Set E(Ne) := {ρ | ∀ e, 0 ≤ ρ e}
@[grind =] lemma mem_eqpNonnegSet_iff {Ne : ℕ} {ρ : E(Ne)} :
    ρ ∈ eqpNonnegSet Ne ↔ ∀ e, 0 ≤ ρ e := Iff.rfl
/-- Domain-volume constraint set `C^{dv}_δ` (`eqn:eqp:rescon`). -/
def eqpDomainVolSet {Ne : ℕ} (domainVol : ℝ) (elemVol : Fin Ne → ℝ) (δ : ℝ) : Set E(Ne) :=
  {ρ | |domainVol - ∑ e : Fin Ne, ρ e * elemVol e| ≤ δ}
@[simp, grind =] lemma mem_eqpDomainVolSet_iff {Ne : ℕ} {domainVol : ℝ}
    {elemVol : Fin Ne → ℝ} {δ : ℝ} {ρ : E(Ne)} : ρ ∈ eqpDomainVolSet domainVol elemVol δ ↔
      |domainVol - ∑ e : Fin Ne, ρ e * elemVol e| ≤ δ := Iff.rfl

section EqpTraining

variable (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
  (Xi : Set E(P.Nμ)) (yStar : E(P.Nμ) → E(n))

/-- Primal residual accuracy set `C^{rp}_{Φ,Ξ,δ}` (`eqn:eqp:rescon`). -/
def eqpPrimalResSet (δ : ℝ) : Set E(P.Ne) := {ρ | ∀ μ ∈ Xi,
  linfVecNorm (romResidual P Phi (yStar μ) μ - eqpResidual P Phi (yStar μ) μ ρ) ≤ δ}
@[grind =] lemma mem_eqpPrimalResSet_iff {δ : ℝ} {ρ : E(P.Ne)} :
    ρ ∈ eqpPrimalResSet P Phi Xi yStar δ ↔ ∀ μ ∈ Xi,
      linfVecNorm (romResidual P Phi (yStar μ) μ - eqpResidual P Phi (yStar μ) μ ρ) ≤ δ := Iff.rfl
/-- Lagrangian adjoint residual accuracy set `C^{lra}_{Φ,Ξ,δ}` (`eqn:eqp:rescon`). -/
def eqpLagAdjResSet (lamStar : E(P.Nμ) → E(n)) (θ : E(P.Nc)) (δ : ℝ) : Set E(P.Ne) :=
  {ρ | ∀ μ ∈ Xi, linfVecNorm (romAdjointLagrangian P Phi (lamStar μ) (yStar μ) μ θ -
    eqpAdjointLagrangian P Phi (lamStar μ) (yStar μ) μ ρ θ) ≤ δ}
@[grind =] lemma mem_eqpLagAdjResSet_iff {lamStar : E(P.Nμ) → E(n)} {θ : E(P.Nc)} {δ : ℝ}
    {ρ : E(P.Ne)} : ρ ∈ eqpLagAdjResSet P Phi Xi yStar lamStar θ δ ↔ ∀ μ ∈ Xi,
      linfVecNorm (romAdjointLagrangian P Phi (lamStar μ) (yStar μ) μ θ -
        eqpAdjointLagrangian P Phi (lamStar μ) (yStar μ) μ ρ θ) ≤ δ := Iff.rfl
/-- Lagrangian gradient reconstruction accuracy set `C^{lga}_{Φ,Ξ,δ}` (`eqn:eqp:rescon`). -/
def eqpLagGradSet (lamStar : E(P.Nμ) → E(n)) (θ : E(P.Nc)) (δ : ℝ) : Set E(P.Ne) :=
  {ρ | ∀ μ ∈ Xi, linfVecNorm ((InnerProductSpace.toDual ℝ E(P.Nμ)).symm
    (romGradReconstructLagrangian P Phi (lamStar μ) (yStar μ) μ θ -
      eqpGradReconstructLagrangian P Phi (lamStar μ) (yStar μ) μ ρ θ)) ≤ δ}
@[grind =] lemma mem_eqpLagGradSet_iff {lamStar : E(P.Nμ) → E(n)} {θ : E(P.Nc)} {δ : ℝ}
    {ρ : E(P.Ne)} : ρ ∈ eqpLagGradSet P Phi Xi yStar lamStar θ δ ↔ ∀ μ ∈ Xi,
      linfVecNorm ((InnerProductSpace.toDual ℝ E(P.Nμ)).symm
        (romGradReconstructLagrangian P Phi (lamStar μ) (yStar μ) μ θ -
          eqpGradReconstructLagrangian P Phi (lamStar μ) (yStar μ) μ ρ θ)) ≤ δ := Iff.rfl
/-- Side constraint accuracy set `C^{c}_{Φ,Ξ,δ}` (`eqn:eqp:rescon`). -/
def eqpConstraintSet (τ δ : ℝ) : Set E(P.Ne) := {ρ | ∀ μ ∈ Xi,
  linfVecNorm (romSideConstraint P Phi (yStar μ) μ - eqpSideConstraint P Phi (yStar μ) μ ρ) ≤
    δ / τ}
@[grind =] lemma mem_eqpConstraintSet_iff {τ δ : ℝ} {ρ : E(P.Ne)} :
    ρ ∈ eqpConstraintSet P Phi Xi yStar τ δ ↔ ∀ μ ∈ Xi, linfVecNorm (romSideConstraint P Phi
      (yStar μ) μ - eqpSideConstraint P Phi (yStar μ) μ ρ) ≤ δ / τ := Iff.rfl
/-- Constraint parameter-derivative accuracy set `C^{dcμ}_{Φ,Ξ,δ}` (`eqn:eqp:rescon`). -/
def eqpDcdmuSet (τ δ : ℝ) : Set E(P.Ne) :=
  {ρ | ∀ μ ∈ Xi, linfMapNorm (fderiv ℝ (fun ν ↦ romSideConstraint P Phi (yStar μ) ν) μ -
    fderiv ℝ (fun ν ↦ eqpSideConstraint P Phi (yStar μ) ν ρ) μ) ≤ δ / τ}
@[grind =] lemma mem_eqpDcdmuSet_iff {τ δ : ℝ} {ρ : E(P.Ne)} :
    ρ ∈ eqpDcdmuSet P Phi Xi yStar τ δ ↔ ∀ μ ∈ Xi,
      linfMapNorm (fderiv ℝ (fun ν ↦ romSideConstraint P Phi (yStar μ) ν) μ -
        fderiv ℝ (fun ν ↦ eqpSideConstraint P Phi (yStar μ) ν ρ) μ) ≤ δ / τ := Iff.rfl
/-- Constraint state-derivative accuracy set `C^{dcy}_{Φ,Ξ,δ}` (`eqn:eqp:rescon`). -/
def eqpDcdySet (τ δ : ℝ) : Set E(P.Ne) :=
  {ρ | ∀ μ ∈ Xi, linfMapNorm (fderiv ℝ (fun w ↦ romSideConstraint P Phi w μ) (yStar μ) -
    fderiv ℝ (fun w ↦ eqpSideConstraint P Phi w μ ρ) (yStar μ)) ≤ δ / τ}
@[grind =] lemma mem_eqpDcdySet_iff {τ δ : ℝ} {ρ : E(P.Ne)} :
    ρ ∈ eqpDcdySet P Phi Xi yStar τ δ ↔ ∀ μ ∈ Xi,
      linfMapNorm (fderiv ℝ (fun w ↦ romSideConstraint P Phi w μ) (yStar μ) -
        fderiv ℝ (fun w ↦ eqpSideConstraint P Phi w μ ρ) (yStar μ)) ≤ δ / τ := Iff.rfl
/-- Sensitivity residual accuracy set `C^{rs}_{Φ,Ξ,δ}` (`eqn:eqp:rescon`). -/
def eqpSensResSet (dyStar : E(P.Nμ) → (E(P.Nμ) →L[ℝ] E(n))) (δ : ℝ) : Set E(P.Ne) :=
  {ρ | ∀ μ ∈ Xi, linfMapNorm (romSensResidual P Phi (dyStar μ) (yStar μ) μ -
    eqpSensResidual P Phi (dyStar μ) (yStar μ) μ ρ) ≤ δ}
@[grind =] lemma mem_eqpSensResSet_iff {dyStar : E(P.Nμ) → (E(P.Nμ) →L[ℝ] E(n))} {δ : ℝ}
    {ρ : E(P.Ne)} : ρ ∈ eqpSensResSet P Phi Xi yStar dyStar δ ↔ ∀ μ ∈ Xi,
      linfMapNorm (romSensResidual P Phi (dyStar μ) (yStar μ) μ -
        eqpSensResidual P Phi (dyStar μ) (yStar μ) μ ρ) ≤ δ := Iff.rfl
/-- Lagrangian quantity-of-interest accuracy set `C^{lq}_{Φ,Ξ,δ}` (`eqn:eqp:rescon`). -/
def eqpLagQoiSet (θ : E(P.Nc)) (δ : ℝ) : Set E(P.Ne) := {ρ | ∀ μ ∈ Xi,
  |romAugLagLagrangian P Phi (yStar μ) μ θ - eqpAugLagLagrangian P Phi (yStar μ) μ ρ θ| ≤ δ}
@[grind =] lemma mem_eqpLagQoiSet_iff {θ : E(P.Nc)} {δ : ℝ} {ρ : E(P.Ne)} :
    ρ ∈ eqpLagQoiSet P Phi Xi yStar θ δ ↔ ∀ μ ∈ Xi, |romAugLagLagrangian P Phi (yStar μ) μ θ -
      eqpAugLagLagrangian P Phi (yStar μ) μ ρ θ| ≤ δ := Iff.rfl

section
variable (lamStar : E(P.Nμ) → E(n)) (dyStar : E(P.Nμ) → (E(P.Nμ) →L[ℝ] E(n))) (θ : E(P.Nc))
/-- Intersection `C_{Φ,Ξ,δ}` of all nine EQP accuracy constraint sets (`eqn:eqp:rescon`). -/
def eqpConstraintIntersection (τ domainVol : ℝ) (elemVol : Fin P.Ne → ℝ) (δ : EqpTolerances) :
    Set E(P.Ne) :=
  eqpDomainVolSet domainVol elemVol δ.δdv ∩ eqpPrimalResSet P Phi Xi yStar δ.δrp ∩
    eqpLagAdjResSet P Phi Xi yStar lamStar θ δ.δlra ∩
    eqpLagGradSet P Phi Xi yStar lamStar θ δ.δlga ∩
    eqpConstraintSet P Phi Xi yStar τ δ.δc ∩ eqpDcdmuSet P Phi Xi yStar τ δ.δdcμ ∩
    eqpDcdySet P Phi Xi yStar τ δ.δdcy ∩ eqpSensResSet P Phi Xi yStar dyStar δ.δrs ∩
    eqpLagQoiSet P Phi Xi yStar θ δ.δlq
lemma eqpConstraintIntersection_def (τ domainVol : ℝ) (elemVol : Fin P.Ne → ℝ)
    (δ : EqpTolerances) :
    eqpConstraintIntersection P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ =
      eqpDomainVolSet domainVol elemVol δ.δdv ∩ eqpPrimalResSet P Phi Xi yStar δ.δrp ∩
        eqpLagAdjResSet P Phi Xi yStar lamStar θ δ.δlra ∩
        eqpLagGradSet P Phi Xi yStar lamStar θ δ.δlga ∩
        eqpConstraintSet P Phi Xi yStar τ δ.δc ∩ eqpDcdmuSet P Phi Xi yStar τ δ.δdcμ ∩
        eqpDcdySet P Phi Xi yStar τ δ.δdcy ∩ eqpSensResSet P Phi Xi yStar dyStar δ.δrs ∩
        eqpLagQoiSet P Phi Xi yStar θ δ.δlq := by rfl
/-- Feasible set `C^{nn} ∩ C_{Φ,Ξ,δ}` of the EQP training linear program (`eqn:linprog`). -/
def eqpFeasibleWeights (τ domainVol : ℝ) (elemVol : Fin P.Ne → ℝ) (δ : EqpTolerances) :
    Set E(P.Ne) := eqpNonnegSet P.Ne ∩
  eqpConstraintIntersection P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ
lemma eqpFeasibleWeights_def (τ domainVol : ℝ) (elemVol : Fin P.Ne → ℝ) (δ : EqpTolerances) :
    eqpFeasibleWeights P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ =
      eqpNonnegSet P.Ne ∩
        eqpConstraintIntersection P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ := by rfl
/-- LP optimality predicate for EQP weights `ρStar` minimizing `∑ e, ρ e` (`eqn:linprog`). -/
def IsEqpOptimalWeights (τ domainVol : ℝ) (elemVol : Fin P.Ne → ℝ) (δ : EqpTolerances)
    (ρStar : E(P.Ne)) : Prop :=
  let S := eqpFeasibleWeights P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ
  ρStar ∈ S ∧ IsMinOn (fun ρ ↦ ∑ e : Fin P.Ne, ρ e) S ρStar
lemma isEqpOptimalWeights_iff (τ domainVol : ℝ) (elemVol : Fin P.Ne → ℝ) (δ : EqpTolerances)
    (ρStar : E(P.Ne)) :
    IsEqpOptimalWeights P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ ρStar ↔
      let S := eqpFeasibleWeights P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ
      ρStar ∈ S ∧ IsMinOn (fun ρ ↦ ∑ e : Fin P.Ne, ρ e) S ρStar := Iff.rfl
/-- Unit weights `1` lie in `eqpConstraintIntersection` (`rem:eqp_props`). -/
theorem allOnesWeights_mem_eqpConstraintIntersection {τ domainVol : ℝ}
    {elemVol : Fin P.Ne → ℝ} {δ : EqpTolerances}
    (hvol : domainVol = ∑ e : Fin P.Ne, elemVol e) (hδ : δ.Nonneg) (hτ : 0 < τ) :
    allOnesWeights P.Ne ∈
      eqpConstraintIntersection P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ := by
  rcases hδ with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨by simp [hvol, h1], fun μ _ ↦ by simp [h2]⟩, fun μ _ ↦ by simp [h3]⟩,
    fun μ _ ↦ by simp [h4]⟩, fun μ _ ↦ by simp [div_nonneg h5 hτ.le]⟩,
    fun μ _ ↦ by simp [div_nonneg h6 hτ.le]⟩, fun μ _ ↦ by simp [div_nonneg h7 hτ.le]⟩,
    fun μ _ ↦ by simp [h8]⟩, fun μ _ ↦ by simp [h9]⟩
/-- Unit weights `1` are feasible for the EQP training LP (`rem:eqp_props`). -/
theorem allOnesWeights_mem_eqpFeasibleWeights {τ domainVol : ℝ}
    {elemVol : Fin P.Ne → ℝ} {δ : EqpTolerances}
    (hvol : domainVol = ∑ e : Fin P.Ne, elemVol e) (hδ : δ.Nonneg) (hτ : 0 < τ) :
    allOnesWeights P.Ne ∈
      eqpFeasibleWeights P Phi Xi yStar lamStar dyStar θ τ domainVol elemVol δ :=
  ⟨fun _ ↦ zero_le_one,
    allOnesWeights_mem_eqpConstraintIntersection P Phi Xi yStar lamStar dyStar θ hvol hδ hτ⟩
end

end EqpTraining

end

end Papers.arxiv_2405_14827
