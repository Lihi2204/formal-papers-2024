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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2405_13392.Defs
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion

/-!
# Examples of Differential Stackelberg and Differential Nash Equilibria on `ℝ^{d₁} × S^{d₂}`

Formalizes Section 2.2 (Examples 1, 2, 3) and Appendices D–F of `arXiv:2405.13392v1`:

* Canonical equilibrium base points `exPseudoInvVec` (`x* = A⁺ b`) and `exSphereVec`
  (`y* = (A x* - b) / ‖A x* - b‖`) on `ℝ^{d₁} × S^{d₂}`.
* **Example 1 (`prop:ex1dse_existence`)**: `ex1Payoff`, its partial gradients `ex1_gradX` and
  `ex1_gradY`, partial Hessians `ex1_hessX_eq_zero` and `ex1_neg_hessY_inner`, cross-gradient
  `ex1_gradXY`, DSE theorem `ex1_isDSE`, and non-DNE theorem `ex1_not_isDNE` for `0 < d₁`.
* **Example 2 (`prop:ex2dse_existence`)**: `ex2Payoff`, partial derivatives `ex2_gradX`,
  `ex2_gradY`, `ex2_hessX`, `ex2_neg_hessY_inner`, `ex2_norm_hessX`, and implicit-function
  DSE existence `ex2_isDSE`.
* **Example 3 (`prop:ex3dne_existence`)**: `ex3Payoff`, partial derivatives `ex3_gradX`,
  `ex3_gradY`, `ex3_hessX`, `ex3_neg_hessY_inner`, DNE theorem `ex3_isDNE`, and DSE corollary
  `ex3_isDSE`.

## Source correspondence

* Section 2.2 (`prop:ex1dse_existence`, `prop:ex2dse_existence`, `prop:ex3dne_existence`,
  lines 368–428), Appendix D (`prop:ex1dse_existencePROOF`), Appendix E
  (`prop:ex2dse_existencePROOF`), Appendix F (`prop:ex3dne_existencePROOF`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Metric Module Optimization.RiemannianNewton
open TauCeti TauCeti.Manifold
open scoped ContDiff Gradient InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2405_13392

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Canonical Equilibrium Base Points and Helper Calculus -/

section BasePoints

variable {d₁ d₂ : ℕ}

private lemma mul_toEuclideanLin {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin :=
  Matrix.toLpLin_mul_same 2 A B

/-- Minimum-norm least-squares base point `x₀ = A⁺ b ∈ ℝ^{d₁}`. -/
def exPseudoInvVec (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) : EuclideanSpace ℝ (Fin d₁) :=
  A.pinv.toEuclideanLin b

theorem exPseudoInvVec_def (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) :
    exPseudoInvVec A b = A.pinv.toEuclideanLin b := rfl

/-- Unit-sphere base point `y* = (A x - b) / ‖A x - b‖ ∈ S^{d₂}` associated with `x ∈ ℝ^{d₁}`,
guarded by `e₀` when `A x - b = 0` so the value always lies on `Metric.sphere 0 1`. -/
def exSphereVec (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (x : EuclideanSpace ℝ (Fin d₁)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 :=
  if h : A.toEuclideanLin x - b = 0 then
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [EuclideanSpace.single, PiLp.norm_single]⟩
  else
    ⟨‖A.toEuclideanLin x - b‖⁻¹ • (A.toEuclideanLin x - b), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem coe_exSphereVec_of_ne {A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ}
    {b : EuclideanSpace ℝ (Fin (d₂ + 1))} {x : EuclideanSpace ℝ (Fin d₁)}
    (h : A.toEuclideanLin x - b ≠ 0) :
    (exSphereVec A b x : EuclideanSpace ℝ (Fin (d₂ + 1))) =
      ‖A.toEuclideanLin x - b‖⁻¹ • (A.toEuclideanLin x - b) := by
  simp [exSphereVec, h]

/-- If `b ∉ Range(A)`, then `A x - b ≠ 0` for every `x : ℝ^{d₁}`. -/
theorem apply_sub_ne_zero {A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ}
    {b : EuclideanSpace ℝ (Fin (d₂ + 1))} (hb : b ∉ LinearMap.range A.toEuclideanLin)
    (x : EuclideanSpace ℝ (Fin d₁)) : A.toEuclideanLin x - b ≠ 0 :=
  fun h ↦ hb ⟨x, sub_eq_zero.mp h⟩

theorem coe_exSphereVec_of_notMem {A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ}
    {b : EuclideanSpace ℝ (Fin (d₂ + 1))} (hb : b ∉ LinearMap.range A.toEuclideanLin)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    (exSphereVec A b x : EuclideanSpace ℝ (Fin (d₂ + 1))) =
      ‖A.toEuclideanLin x - b‖⁻¹ • (A.toEuclideanLin x - b) :=
  coe_exSphereVec_of_ne (apply_sub_ne_zero hb x)

theorem inner_exSphereVec_sub_of_notMem {A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ}
    {b : EuclideanSpace ℝ (Fin (d₂ + 1))} (hb : b ∉ LinearMap.range A.toEuclideanLin)
    (x : EuclideanSpace ℝ (Fin d₁)) :
    ⟪(exSphereVec A b x : EuclideanSpace ℝ (Fin (d₂ + 1))), A.toEuclideanLin x - b⟫_ℝ =
      ‖A.toEuclideanLin x - b‖ := by
  have hne := apply_sub_ne_zero hb x
  rw [coe_exSphereVec_of_notMem hb x, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
    ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), one_mul]

/-- Normal-equation identity `Aᵀ (A (A⁺ b) - b) = 0`. -/
theorem transpose_toEuclideanLin_apply_sub_pinv (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) :
    Aᵀ.toEuclideanLin (A.toEuclideanLin (exPseudoInvVec A b) - b) = 0 := by
  have hpinv : Aᵀ * A * A.pinv = Aᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mul_pinv A
  rw [exPseudoInvVec_def, map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← mul_toEuclideanLin, ← mul_toEuclideanLin, hpinv, sub_self]

/-- Normal-equation identity `(Aᵀ * A) (A⁺ b) = Aᵀ b`. -/
theorem transpose_mul_self_toEuclideanLin_pinv (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) :
    (Aᵀ * A).toEuclideanLin (exPseudoInvVec A b) = Aᵀ.toEuclideanLin b := by
  have hpinv : Aᵀ * A * A.pinv = Aᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mul_pinv A
  rw [exPseudoInvVec_def, ← LinearMap.comp_apply, ← mul_toEuclideanLin, hpinv]

/-- When `b ∉ Range(A)`, `Aᵀ y* = 0` at `x* = A⁺ b`, `y* = (A x* - b) / ‖A x* - b‖`. -/
theorem transpose_toEuclideanLin_exSphereVec_pinv {A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ}
    {b : EuclideanSpace ℝ (Fin (d₂ + 1))} (hb : b ∉ LinearMap.range A.toEuclideanLin) :
    Aᵀ.toEuclideanLin
        (exSphereVec A b (exPseudoInvVec A b) : EuclideanSpace ℝ (Fin (d₂ + 1))) = 0 := by
  rw [coe_exSphereVec_of_notMem hb, map_smul, transpose_toEuclideanLin_apply_sub_pinv, smul_zero]

end BasePoints

section Helpers

private lemma toEuclideanLin_adjoint {d₁ d₂ : ℕ} (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) :
    A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm

private lemma inner_apply_toEuclideanLin {d₁ d₂ : ℕ} (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (y : EuclideanSpace ℝ (Fin (d₂ + 1))) (v : EuclideanSpace ℝ (Fin d₁)) :
    ⟪y, A.toEuclideanLin v⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, toEuclideanLin_adjoint]

private lemma gradX_euclidean_of_hasFDerivAt {d₁ d₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin d₁) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 → ℝ}
    {x g : EuclideanSpace ℝ (Fin d₁)}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1}
    (hf : HasFDerivAt (fun x' ↦ f (x', y)) (innerSL ℝ g) x) :
    NormedSpace.fromTangentSpace x (gradX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) f x y) = g := by
  rw [gradX_def]
  have heq : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (fun x' ↦ f (x', y)) x =
      (NormedSpace.fromTangentSpace x).symm g := by
    refine (eq_mgradient_iff.2 fun v ↦ ?_).symm
    rw [inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
      mvfderiv_eq_fderiv, hf.fderiv]
    rfl
  rw [heq, ContinuousLinearEquiv.apply_symm_apply]

private lemma hessX_euclidean_of_grad_eq {d₁ d₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin d₁) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 → ℝ}
    {x : EuclideanSpace ℝ (Fin d₁)}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1}
    {G : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₁)}
    {L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁)}
    (hG : ∀ x', NormedSpace.fromTangentSpace x'
      (gradX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) f x' y) = G x')
    (hL : HasFDerivAt G L x)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) x) :
    NormedSpace.fromTangentSpace x (hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) f x y u) =
      L (NormedSpace.fromTangentSpace x u) := by
  rw [hessX_def]
  have hgrad_eq : ∇ (fun x' ↦ f (x', y)) = G := by
    funext x'
    have hg := hG x'
    rw [gradX_def] at hg
    change NormedSpace.fromTangentSpace x' (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁))
      (fun z ↦ f (z, y)) x') = G x' at hg
    rwa [mgradient_eq_gradient] at hg
  rw [mhessianOp_model_space_apply (by rw [hgrad_eq]; exact hL.differentiableAt) u,
    hgrad_eq, hL.fderiv]

private lemma mgradient_add_const_sphere {d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin (d₂ + 1))) (c : ℝ)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    mgradient (𝓡 d₂) (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪a, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ + c) y =
      mgradient (𝓡 d₂) (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪a, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ) y := by
  have hd : MDifferentiableAt (𝓡 d₂) 𝓘(ℝ)
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪a, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ) y :=
    ((innerSL ℝ a).contDiff.contMDiff.comp (contMDiff_coe_sphere (m := 1)) y).mdifferentiableAt
      one_ne_zero
  refine (eq_mgradient_iff.2 fun v ↦ ?_).symm
  rw [inner_mgradient, mvfderiv_fun_add hd mdifferentiableAt_const, mvfderiv_const, add_zero]

private lemma mvfderiv_coe_mgradient_height_add_const {d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin (d₂ + 1))) (c : ℝ)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    mvfderiv (𝓡 d₂)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
          EuclideanSpace ℝ (Fin (d₂ + 1))) y
        (mgradient (𝓡 d₂) (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
          ⟪a, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ + c) y) =
      a - ⟪a, (y : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
        (y : EuclideanSpace ℝ (Fin (d₂ + 1))) := by
  rw [mgradient_add_const_sphere, mvfderiv_coe_mgradient_inner_coe_sphere]

private lemma mhessianOp_height_add_const {d₂ : ℕ}
    (a : EuclideanSpace ℝ (Fin (d₂ + 1))) (c : ℝ)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1)
    (η : TangentSpace (𝓡 d₂) y) :
    mhessianOp (𝓡 d₂) (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪a, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ + c) y η =
      -⟪a, (y : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ • η := by
  have hfun : mgradient (𝓡 d₂)
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪a, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ + c) =
      mgradient (𝓡 d₂) (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪a, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ) :=
    funext (mgradient_add_const_sphere a c)
  rw [mhessianOp_def, hfun]
  let h₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 → ℝ :=
    fun q ↦ ⟪a, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ
  let V : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1, TangentSpace (𝓡 d₂) q :=
    mgradient (𝓡 d₂) h₀
  let X : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1, TangentSpace (𝓡 d₂) q :=
    FiberBundle.extend (EuclideanSpace ℝ (Fin d₂)) η
  have hh₀ : ContMDiff (𝓡 d₂) 𝓘(ℝ) ω h₀ :=
    (innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hV : MDifferentiableAt (𝓡 d₂) (𝓡 d₂).tangent (T% V) y :=
    ((contMDiff_mgradient (n := ∞) (hh₀.of_le le_top)) y).mdifferentiableAt (by simp)
  have hX : MDifferentiableAt (𝓡 d₂) (𝓡 d₂).tangent (T% X) y :=
    FiberBundle.mdifferentiableAt_extend (𝓡 d₂) (EuclideanSpace ℝ (Fin d₂)) η
  have hX_self : X y = η := FiberBundle.extend_apply_self (EuclideanSpace ℝ (Fin d₂)) η
  have hι_c2 : ContMDiffAt (𝓡 d₂) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₂ + 1))) 2
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
        EuclideanSpace ℝ (Fin (d₂ + 1))) y := contMDiff_coe_sphere y
  have hι_md : MDifferentiableAt (𝓡 d₂) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₂ + 1)))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
        EuclideanSpace ℝ (Fin (d₂ + 1))) y :=
    (contMDiff_coe_sphere (m := 1) y).mdifferentiableAt one_ne_zero
  have hh₀_md : MDifferentiableAt (𝓡 d₂) 𝓘(ℝ) h₀ y := (hh₀ y).mdifferentiableAt (by simp)
  have hhι_md : MDifferentiableAt (𝓡 d₂) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₂ + 1)))
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        h₀ q • (q : EuclideanSpace ℝ (Fin (d₂ + 1)))) y :=
    hh₀_md.smul hι_md
  have heq : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        mvfderiv (𝓡 d₂) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
          EuclideanSpace ℝ (Fin (d₂ + 1))) q (V q)) =
      fun q ↦ a - h₀ q • (q : EuclideanSpace ℝ (Fin (d₂ + 1))) :=
    funext fun q ↦ mvfderiv_coe_mgradient_inner_coe_sphere a q
  have hdrv : mvfderiv (𝓡 d₂)
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
          mvfderiv (𝓡 d₂) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
            EuclideanSpace ℝ (Fin (d₂ + 1))) q (V q)) y η =
      -(mvfderiv (𝓡 d₂) h₀ y η • (y : EuclideanSpace ℝ (Fin (d₂ + 1))) +
        h₀ y • mvfderiv (𝓡 d₂) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
          EuclideanSpace ℝ (Fin (d₂ + 1))) y η) := by
    rw [heq, mvfderiv_fun_sub mdifferentiableAt_const hhι_md, mvfderiv_const,
      mvfderiv_fun_smul hh₀_md hι_md]
    simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    congr 1
    exact add_comm _ _
  refine ext_inner_right ℝ fun w ↦ ?_
  have hgauss :=
    (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 d₂)).inner_apply_eq_inner_mvfderiv
      hι_c2 inner_tangentSpace_sphere hX hV w
  rw [hX_self, hdrv] at hgauss
  rw [hgauss]
  simp only [inner_neg_left, inner_add_left, real_inner_smul_left,
    inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, zero_add, ← inner_tangentSpace_sphere,
    neg_smul]
  rfl

private lemma sphere_gradY_eq_zero_of_eq {d₁ d₂ : ℕ}
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hb : b ∉ LinearMap.range A.toEuclideanLin)
    {f : EuclideanSpace ℝ (Fin d₁) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 → ℝ}
    (x : EuclideanSpace ℝ (Fin d₁))
    (hgrad : mvfderiv (𝓡 d₂)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
          EuclideanSpace ℝ (Fin (d₂ + 1))) (exSphereVec A b x)
        (gradY (𝓡 d₂) f x (exSphereVec A b x)) =
      (A.toEuclideanLin x - b) -
        ⟪A.toEuclideanLin x - b,
          (exSphereVec A b x : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
            (exSphereVec A b x : EuclideanSpace ℝ (Fin (d₂ + 1)))) :
    gradY (𝓡 d₂) f x (exSphereVec A b x) = 0 := by
  apply injective_mvfderiv_subtypeVal_sphere (exSphereVec A b x)
  rw [map_zero, hgrad, real_inner_comm, inner_exSphereVec_sub_of_notMem hb x,
    coe_exSphereVec_of_notMem hb x, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (apply_sub_ne_zero hb x)), one_smul, sub_self]

private lemma sphere_neg_hess_inner_of_eq {d₁ d₂ : ℕ}
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hb : b ∉ LinearMap.range A.toEuclideanLin)
    (f : EuclideanSpace ℝ (Fin d₁) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (c : ℝ)
    (hf_eq : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1,
      f (x, q) = ⟪A.toEuclideanLin x - b, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ + c)
    (η : TangentSpace (𝓡 d₂) (exSphereVec A b x)) :
    ⟪(-hessY (𝓡 d₂) f x (exSphereVec A b x)) η, η⟫_ℝ =
      ‖A.toEuclideanLin x - b‖ * ‖η‖ ^ 2 := by
  have hcongr : (fun q ↦ f (x, q)) =
      fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪A.toEuclideanLin x - b, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ + c :=
    funext hf_eq
  rw [neg_apply, hessY_def, hcongr, mhessianOp_height_add_const, neg_smul, neg_neg,
    real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm,
    inner_exSphereVec_sub_of_notMem hb x]

private lemma neg_hessY_posDef_of_eq {d₁ d₂ : ℕ}
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hb : b ∉ LinearMap.range A.toEuclideanLin)
    (f : EuclideanSpace ℝ (Fin d₁) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (c : ℝ)
    (hf_eq : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1,
      f (x, q) = ⟪A.toEuclideanLin x - b, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ + c) :
    IsOperatorPosDef (-hessY (𝓡 d₂) f x (exSphereVec A b x)) := by
  intro η hη
  rw [real_inner_comm, sphere_neg_hess_inner_of_eq A b hb f x c hf_eq η]
  exact mul_pos (norm_pos_iff.mpr (apply_sub_ne_zero hb x)) (pow_pos (norm_pos_iff.mpr hη) 2)

private lemma hessY_inverse_smul_of_eq {d₁ d₂ : ℕ}
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hb : b ∉ LinearMap.range A.toEuclideanLin)
    (f : EuclideanSpace ℝ (Fin d₁) × Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin d₁)) (c : ℝ)
    (hf_eq : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1,
      f (x, q) = ⟪A.toEuclideanLin x - b, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ + c) :
    (hessY (𝓡 d₂) f x (exSphereVec A b x)).inverse =
      -(‖A.toEuclideanLin x - b‖⁻¹ •
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 d₂) (exSphereVec A b x))) := by
  have hnorm_ne : ‖A.toEuclideanLin x - b‖ ≠ 0 := norm_ne_zero_iff.mpr (apply_sub_ne_zero hb x)
  have hcongr : (fun q ↦ f (x, q)) =
      fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪A.toEuclideanLin x - b, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ + c :=
    funext hf_eq
  have hhess : hessY (𝓡 d₂) f x (exSphereVec A b x) =
      -(‖A.toEuclideanLin x - b‖ •
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 d₂) (exSphereVec A b x))) := by
    ext η
    rw [hessY_def, hcongr, mhessianOp_height_add_const, real_inner_comm,
      inner_exSphereVec_sub_of_notMem hb x, neg_apply, smul_apply, ContinuousLinearMap.id_apply,
      neg_smul]
  rw [hhess]
  refine ContinuousLinearMap.inverse_eq ?_ ?_
  · ext η; simp [smul_smul, inv_mul_cancel₀ hnorm_ne]
  · ext η; simp [smul_smul, mul_inv_cancel₀ hnorm_ne]

end Helpers

/-! ### 2. Example 1 (`prop:ex1dse_existence`) -/

section Example1

variable {d₁ d₂ : ℕ}

/-- Payoff function of Example 1: `f(x, y) = ⟪y, A x - b⟫` on `ℝ^{d₁} × S^{d₂}`. -/
def ex1Payoff (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (p : EuclideanSpace ℝ (Fin d₁) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) : ℝ :=
  ⟪(p.2 : EuclideanSpace ℝ (Fin (d₂ + 1))), A.toEuclideanLin p.1 - b⟫_ℝ

theorem ex1Payoff_def (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (p : EuclideanSpace ℝ (Fin d₁) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    ex1Payoff A b p =
      ⟪(p.2 : EuclideanSpace ℝ (Fin (d₂ + 1))), A.toEuclideanLin p.1 - b⟫_ℝ := rfl

/-- Regularity of the Example 1 payoff: `ex1Payoff A b` is `C²` on `ℝ^{d₁} × S^{d₂}`. -/
theorem contMDiff_ex1Payoff (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂)) 𝓘(ℝ) 2 (ex1Payoff A b) := by
  have h1 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d₂ + 1))) 2
      (fun p : EuclideanSpace ℝ (Fin d₁) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
          (p.2 : EuclideanSpace ℝ (Fin (d₂ + 1)))) :=
    (contMDiff_coe_sphere (m := 2) (n := d₂)).comp
      (contMDiff_snd : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂)) (𝓡 d₂) 2 Prod.snd)
  have h2 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d₂ + 1))) 2
      (fun p : EuclideanSpace ℝ (Fin d₁) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦ A.toEuclideanLin p.1 - b) :=
    ((A.toEuclideanLin.toContinuousLinearMap.contDiff.sub contDiff_const).contMDiff).comp
      (contMDiff_fst : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) 2 Prod.fst)
  have hin : ContMDiff
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (d₂ + 1))).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₂ + 1))))
      𝓘(ℝ) 2 (fun q : EuclideanSpace ℝ (Fin (d₂ + 1)) × EuclideanSpace ℝ (Fin (d₂ + 1)) ↦
        ⟪q.1, q.2⟫_ℝ) := by
    rw [contMDiff_iff]; exact ⟨continuous_inner, fun _ _ ↦ contDiff_inner.contDiffOn⟩
  exact hin.comp (h1.prodMk h2)

/-- Partial gradient in `x` for Example 1: `grad_x f(x, y) = Aᵀ y`. -/
theorem ex1_gradX (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    NormedSpace.fromTangentSpace x
        (gradX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex1Payoff A b) x y) =
      Aᵀ.toEuclideanLin (y : EuclideanSpace ℝ (Fin (d₂ + 1))) := by
  refine gradX_euclidean_of_hasFDerivAt ?_
  let L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] ℝ :=
    (innerSL ℝ (y : EuclideanSpace ℝ (Fin (d₂ + 1)))).comp
      A.toEuclideanLin.toContinuousLinearMap
  have hfun : (fun x' ↦ ex1Payoff A b (x', y)) =
      fun x' ↦ L x' - ⟪(y : EuclideanSpace ℝ (Fin (d₂ + 1))), b⟫_ℝ := by
    funext x'; simp [L, ex1Payoff_def, inner_sub_right]
  rw [hfun]
  refine (L.hasFDerivAt.sub_const _).congr_fderiv ?_
  ext v; simp [L, inner_apply_toEuclideanLin]

/-- Partial gradient in `y` for Example 1, read in ambient coordinates:
`grad_y f(x, y) = (I - y yᵀ)(A x - b)`. -/
theorem ex1_gradY (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    mvfderiv (𝓡 d₂)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
          EuclideanSpace ℝ (Fin (d₂ + 1))) y
        (gradY (𝓡 d₂) (ex1Payoff A b) x y) =
      (A.toEuclideanLin x - b) -
        ⟪A.toEuclideanLin x - b, (y : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
          (y : EuclideanSpace ℝ (Fin (d₂ + 1))) := by
  rw [gradY_def, show (fun q ↦ ex1Payoff A b (x, q)) =
      fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪A.toEuclideanLin x - b, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ + 0 from
    funext fun q ↦ by rw [ex1Payoff_def, add_zero, real_inner_comm]]
  exact mvfderiv_coe_mgradient_height_add_const (A.toEuclideanLin x - b) 0 y

/-- Partial Hessian in `x` for Example 1 vanishes identically. -/
theorem ex1_hessX_eq_zero (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex1Payoff A b) x y = 0 := by
  ext u
  rw [zero_apply]
  apply (NormedSpace.fromTangentSpace x).injective
  rw [map_zero]
  exact hessX_euclidean_of_grad_eq (fun x' ↦ ex1_gradX A b x' y) (hasFDerivAt_const _ x) u

/-- Partial Hessian in `y` for Example 1 acts by scalar multiplication `-⟪y, A x - b⟫`. -/
theorem ex1_neg_hessY (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1)
    (η : TangentSpace (𝓡 d₂) y) :
    (-hessY (𝓡 d₂) (ex1Payoff A b) x y) η =
      ⟪(y : EuclideanSpace ℝ (Fin (d₂ + 1))), A.toEuclideanLin x - b⟫_ℝ • η := by
  have hfun : (fun q ↦ ex1Payoff A b (x, q)) =
      fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪A.toEuclideanLin x - b, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ + 0 :=
    funext fun q ↦ by rw [ex1Payoff_def, add_zero, real_inner_comm]
  rw [neg_apply, hessY_def, hfun, mhessianOp_height_add_const, neg_smul, neg_neg, real_inner_comm]

/-- Quadratic form of `-Hess_y f` at `(x*, y*)` in Example 1:
`⟪(-hessY) η, η⟫ = ‖A x* - b‖ * ‖η‖²`. -/
theorem ex1_neg_hessY_inner {A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ}
    {b : EuclideanSpace ℝ (Fin (d₂ + 1))} (hb : b ∉ LinearMap.range A.toEuclideanLin)
    (η : TangentSpace (𝓡 d₂) (exSphereVec A b (exPseudoInvVec A b))) :
    ⟪(-hessY (𝓡 d₂) (ex1Payoff A b) (exPseudoInvVec A b)
        (exSphereVec A b (exPseudoInvVec A b))) η, η⟫_ℝ =
      ‖A.toEuclideanLin (exPseudoInvVec A b) - b‖ * ‖η‖ ^ 2 :=
  sphere_neg_hess_inner_of_eq A b hb (ex1Payoff A b) (exPseudoInvVec A b) 0
    (fun q ↦ by rw [ex1Payoff_def, add_zero, real_inner_comm]) η

/-- Riemannian cross-gradient `grad²_{xy} f(x, y)` of Example 1 in ambient coordinates:
`grad²_{xy} f(x, y)[u] = (I - y yᵀ)(A u)`. -/
theorem ex1_gradXY (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) x) :
    mvfderiv (𝓡 d₂)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
          EuclideanSpace ℝ (Fin (d₂ + 1))) y
        (gradXY 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex1Payoff A b) x y u) =
      A.toEuclideanLin (NormedSpace.fromTangentSpace x u) -
        ⟪A.toEuclideanLin (NormedSpace.fromTangentSpace x u),
          (y : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
            (y : EuclideanSpace ℝ (Fin (d₂ + 1))) := by
  let dι : TangentSpace (𝓡 d₂) y →L[ℝ] EuclideanSpace ℝ (Fin (d₂ + 1)) :=
    mvfderiv (𝓡 d₂) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
      EuclideanSpace ℝ (Fin (d₂ + 1))) y
  have hdiff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) 𝓘(ℝ, TangentSpace (𝓡 d₂) y)
      (fun x' ↦ gradY (𝓡 d₂) (ex1Payoff A b) x' y) x :=
    mdifferentiableAt_gradY 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂)
      (contMDiff_ex1Payoff A b (x, y))
  rw [gradXY_def, partialDerivX_def, ← dι.mvfderiv_comp_apply hdiff]
  have hcomp : (⇑dι ∘ fun x' ↦ gradY (𝓡 d₂) (ex1Payoff A b) x' y) =
      fun x' ↦ (A.toEuclideanLin x' - b) -
        ⟪A.toEuclideanLin x' - b, (y : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
          (y : EuclideanSpace ℝ (Fin (d₂ + 1))) :=
    funext fun x' ↦ ex1_gradY A b x' y
  let Q : EuclideanSpace ℝ (Fin (d₂ + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d₂ + 1)) :=
    ContinuousLinearMap.id ℝ _ -
      (innerSL ℝ (y : EuclideanSpace ℝ (Fin (d₂ + 1)))).smulRight
        (y : EuclideanSpace ℝ (Fin (d₂ + 1)))
  let P : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin (d₂ + 1)) :=
    Q.comp A.toEuclideanLin.toContinuousLinearMap
  have haff : HasFDerivAt
      (fun x' : EuclideanSpace ℝ (Fin d₁) ↦ (A.toEuclideanLin x' - b) -
        ⟪A.toEuclideanLin x' - b, (y : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
          (y : EuclideanSpace ℝ (Fin (d₂ + 1)))) P x := by
    have heq : (fun x' : EuclideanSpace ℝ (Fin d₁) ↦ (A.toEuclideanLin x' - b) -
        ⟪A.toEuclideanLin x' - b, (y : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
          (y : EuclideanSpace ℝ (Fin (d₂ + 1)))) =
        fun x' ↦ P x' - Q b := by
      funext x'
      simp [P, Q, inner_sub_right, real_inner_comm]
      module
    rw [heq]
    exact P.hasFDerivAt.sub_const _
  rw [hcomp, mvfderiv_eq_fderiv, haff.fderiv]
  simp [P, Q, real_inner_comm]

/-- Injectivity of `grad²_{xy} f(x, y*(x))` when `Ker(A) = {0}` and `b ∉ Range(A)`. -/
theorem ex1_gradXY_injective {A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ}
    {b : EuclideanSpace ℝ (Fin (d₂ + 1))} (hker : Function.Injective A.toEuclideanLin)
    (hb : b ∉ LinearMap.range A.toEuclideanLin) (x : EuclideanSpace ℝ (Fin d₁)) :
    Function.Injective
      (gradXY 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex1Payoff A b) x (exSphereVec A b x)) := by
  let y := exSphereVec A b x
  rw [injective_iff_map_eq_zero]
  intro u hu
  have himg := congrArg
    (mvfderiv (𝓡 d₂) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
      EuclideanSpace ℝ (Fin (d₂ + 1))) y) hu
  rw [map_zero, ex1_gradXY] at himg
  set u' := NormedSpace.fromTangentSpace x u
  set cy : ℝ := ⟪A.toEuclideanLin u', (y : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ
  have hpar : A.toEuclideanLin u' = cy • (y : EuclideanSpace ℝ (Fin (d₂ + 1))) :=
    sub_eq_zero.mp himg
  have hAu0 : A.toEuclideanLin u' = 0 := by
    by_cases hc : cy = 0
    · rw [hc, zero_smul] at hpar; exact hpar
    · exfalso
      rw [coe_exSphereVec_of_notMem hb x, smul_smul] at hpar
      set α : ℝ := cy * ‖A.toEuclideanLin x - b‖⁻¹
      have hα : α ≠ 0 :=
        mul_ne_zero hc (inv_ne_zero (norm_ne_zero_iff.mpr (apply_sub_ne_zero hb x)))
      apply hb
      refine ⟨x - α⁻¹ • u', ?_⟩
      rw [map_sub, map_smul, hpar, smul_smul, inv_mul_cancel₀ hα, one_smul]; module
  have hu'0 : u' = 0 := hker (by simpa using hAu0)
  exact (NormedSpace.fromTangentSpace x).injective (by simpa [u'] using hu'0)

/-- **Proposition `prop:ex1dse_existence`**: When `b ∉ Range(A)` and `Ker(A) = {0}`,
`(x*, y*) = (A⁺ b, (A x* - b) / ‖A x* - b‖)` is a Differential Stackelberg Equilibrium of
Example 1. -/
theorem ex1_isDSE {d₁ d₂ : ℕ}
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hker : Function.Injective A.toEuclideanLin)
    (hb : b ∉ LinearMap.range A.toEuclideanLin) :
    let xStar := exPseudoInvVec A b
    let yStar := exSphereVec A b xStar
    IsDSE 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex1Payoff A b) xStar yStar := by
  intro xStar yStar
  have hC2 := contMDiff_ex1Payoff A b (xStar, yStar)
  have hgX : gradX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex1Payoff A b) xStar yStar = 0 := by
    apply (NormedSpace.fromTangentSpace xStar).injective
    rw [map_zero, ex1_gradX]
    exact transpose_toEuclideanLin_exSphereVec_pinv hb
  have hgY : gradY (𝓡 d₂) (ex1Payoff A b) xStar yStar = 0 :=
    sphere_gradY_eq_zero_of_eq A b hb xStar (ex1_gradY A b xStar yStar)
  have hnegY : IsOperatorPosDef (-hessY (𝓡 d₂) (ex1Payoff A b) xStar yStar) :=
    neg_hessY_posDef_of_eq A b hb (ex1Payoff A b) xStar 0
      (fun q ↦ by rw [ex1Payoff_def, add_zero, real_inner_comm])
  have hinv := hessY_inverse_smul_of_eq A b hb (ex1Payoff A b) xStar 0
    (fun q ↦ by rw [ex1Payoff_def, add_zero, real_inner_comm])
  refine ⟨hgX, hgY, hnegY, fun u hu ↦ ?_⟩
  rw [ex1_hessX_eq_zero, zero_sub, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, inner_neg_right,
    ← inner_gradXY_eq_inner_gradYX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) hC2, hinv,
    neg_apply, smul_apply, ContinuousLinearMap.id_apply, inner_neg_right, neg_neg,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hη : gradXY 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex1Payoff A b) xStar yStar u ≠ 0 :=
    fun h0 ↦ hu (ex1_gradXY_injective hker hb xStar (by rwa [map_zero]))
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (apply_sub_ne_zero hb xStar)))
    (pow_pos (norm_pos_iff.mpr hη) 2)

/-- When `0 < d₁`, no point `(x, y)` is a Differential Nash Equilibrium of Example 1 because
`Hess_x f(x, y) = 0`. -/
theorem ex1_not_isDNE {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    ¬ IsDNE 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex1Payoff A b) x y := by
  intro hdne
  let e : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) x :=
    (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single ⟨0, hd₁⟩ (1 : ℝ))
  have he0 : e ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v ↦ (NormedSpace.fromTangentSpace x v) ⟨0, hd₁⟩) h0
    simp [e] at h1
  have hpos := hdne.hessX_posDef e he0
  rw [ex1_hessX_eq_zero, zero_apply, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

end Example1

/-! ### 3. Example 2 (`prop:ex2dse_existence`) -/

section Example2

variable {d₁ d₂ : ℕ}

/-- Payoff function of Example 2: `f(x, y) = ⟪y, A x - b⟫ - (κ / 2) ‖A x‖²`. -/
def ex2Payoff (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (κ : ℝ)
    (p : EuclideanSpace ℝ (Fin d₁) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) : ℝ :=
  ⟪(p.2 : EuclideanSpace ℝ (Fin (d₂ + 1))), A.toEuclideanLin p.1 - b⟫_ℝ -
    (κ / 2) * ‖A.toEuclideanLin p.1‖ ^ 2

theorem ex2Payoff_def (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (κ : ℝ)
    (p : EuclideanSpace ℝ (Fin d₁) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    ex2Payoff A b κ p =
      ⟪(p.2 : EuclideanSpace ℝ (Fin (d₂ + 1))), A.toEuclideanLin p.1 - b⟫_ℝ -
        (κ / 2) * ‖A.toEuclideanLin p.1‖ ^ 2 := rfl

/-- Regularity of the Example 2 payoff: `ex2Payoff A b κ` is `C²` on `ℝ^{d₁} × S^{d₂}`. -/
theorem contMDiff_ex2Payoff (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (κ : ℝ) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂)) 𝓘(ℝ) 2 (ex2Payoff A b κ) := by
  have hquad : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d₁) ↦
      (κ / 2) * ‖A.toEuclideanLin x‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp A.toEuclideanLin.toContinuousLinearMap.contDiff)
  have hfst : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) 2
      (Prod.fst : EuclideanSpace ℝ (Fin d₁) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 → EuclideanSpace ℝ (Fin d₁)) :=
    contMDiff_fst
  exact (contMDiff_ex1Payoff A b).sub (hquad.contMDiff.comp hfst)

/-- Partial gradient in `x` for Example 2: `grad_x f(x, y) = Aᵀ y - κ Aᵀ A x`. -/
theorem ex2_gradX (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (κ : ℝ) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    NormedSpace.fromTangentSpace x
        (gradX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) x y) =
      Aᵀ.toEuclideanLin (y : EuclideanSpace ℝ (Fin (d₂ + 1))) -
        κ • (Aᵀ * A).toEuclideanLin x := by
  refine gradX_euclidean_of_hasFDerivAt ?_
  let L₁ : EuclideanSpace ℝ (Fin d₁) →L[ℝ] ℝ :=
    (innerSL ℝ (y : EuclideanSpace ℝ (Fin (d₂ + 1)))).comp
      A.toEuclideanLin.toContinuousLinearMap
  have h1 : HasFDerivAt
      (fun x' ↦ ⟪(y : EuclideanSpace ℝ (Fin (d₂ + 1))), A.toEuclideanLin x' - b⟫_ℝ) L₁ x := by
    have heq : (fun x' ↦ ⟪(y : EuclideanSpace ℝ (Fin (d₂ + 1))), A.toEuclideanLin x' - b⟫_ℝ) =
        fun x' ↦ L₁ x' - ⟪(y : EuclideanSpace ℝ (Fin (d₂ + 1))), b⟫_ℝ := by
      funext x'; simp [L₁, inner_sub_right]
    rw [heq]; exact L₁.hasFDerivAt.sub_const _
  have h2 : HasFDerivAt (fun x' ↦ (κ / 2) * ‖A.toEuclideanLin x'‖ ^ 2)
      ((κ / 2) • (2 • (innerSL ℝ (A.toEuclideanLin x)).comp
        A.toEuclideanLin.toContinuousLinearMap)) x :=
    (A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.norm_sq).const_mul (κ / 2)
  refine (h1.sub h2).congr_fderiv ?_
  ext v
  simp only [L₁, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply, smul_eq_mul,
    inner_apply_toEuclideanLin, inner_sub_left, real_inner_smul_left]
  rw [← LinearMap.comp_apply, ← mul_toEuclideanLin]
  ring

/-- Partial gradient in `y` for Example 2 coincides with Example 1:
`grad_y f(x, y) = (I - y yᵀ)(A x - b)`. -/
theorem ex2_gradY (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (κ : ℝ) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    mvfderiv (𝓡 d₂)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
          EuclideanSpace ℝ (Fin (d₂ + 1))) y
        (gradY (𝓡 d₂) (ex2Payoff A b κ) x y) =
      (A.toEuclideanLin x - b) -
        ⟪A.toEuclideanLin x - b, (y : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
          (y : EuclideanSpace ℝ (Fin (d₂ + 1))) := by
  rw [gradY_def, show (fun q ↦ ex2Payoff A b κ (x, q)) =
      fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪A.toEuclideanLin x - b, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ +
          (-(κ / 2) * ‖A.toEuclideanLin x‖ ^ 2) from
    funext fun q ↦ by rw [ex2Payoff_def, real_inner_comm]; ring]
  exact mvfderiv_coe_mgradient_height_add_const (A.toEuclideanLin x - b) _ y

/-- Partial Hessian in `x` for Example 2: `Hess_x f(x, y) = -κ Aᵀ A`. -/
theorem ex2_hessX (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (κ : ℝ) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) x) :
    NormedSpace.fromTangentSpace x
        (hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) x y u) =
      (-κ) • (Aᵀ * A).toEuclideanLin (NormedSpace.fromTangentSpace x u) := by
  let L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
    (-κ) • (Aᵀ * A).toEuclideanLin.toContinuousLinearMap
  have hL : HasFDerivAt
      (fun x' ↦ Aᵀ.toEuclideanLin (y : EuclideanSpace ℝ (Fin (d₂ + 1))) -
        κ • (Aᵀ * A).toEuclideanLin x') L x := by
    have hsub : (fun x' ↦ Aᵀ.toEuclideanLin (y : EuclideanSpace ℝ (Fin (d₂ + 1))) -
          κ • (Aᵀ * A).toEuclideanLin x') =
        fun x' ↦ L x' + Aᵀ.toEuclideanLin (y : EuclideanSpace ℝ (Fin (d₂ + 1))) := by
      funext x'; simp [L, sub_eq_add_neg, add_comm]
    rw [hsub]; exact L.hasFDerivAt.add_const _
  exact hessX_euclidean_of_grad_eq (fun x' ↦ ex2_gradX A b κ x' y) hL u

/-- Operator norm of `Hess_x f(x, y)` in Example 2: `‖Hess_x f‖ = |κ| * ‖Aᵀ A‖`, strictly
positive when `0 < d₁`, `Ker(A) = {0}`, and `0 < κ`. -/
theorem ex2_norm_hessX (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (κ : ℝ) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    ‖hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) x y‖ =
      |κ| * ‖(Aᵀ * A).toEuclideanLin.toContinuousLinearMap‖ := by
  let M : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
    (-κ) • (Aᵀ * A).toEuclideanLin.toContinuousLinearMap
  have heq : ∀ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) x,
      ‖hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) x y u‖ =
        ‖M (NormedSpace.fromTangentSpace x u)‖ := fun u ↦ by
    rw [norm_tangentSpace_vectorSpace, ex2_hessX]; rfl
  have hle : ‖hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) x y‖ ≤ ‖M‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun u ↦ ?_
    rw [heq u]
    calc ‖M (NormedSpace.fromTangentSpace x u)‖
        ≤ ‖M‖ * ‖NormedSpace.fromTangentSpace x u‖ := M.le_opNorm _
      _ = ‖M‖ * ‖u‖ := by rw [norm_tangentSpace_vectorSpace]
  have hge : ‖M‖ ≤ ‖hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) x y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) x :=
      (NormedSpace.fromTangentSpace x).symm v
    have hu : NormedSpace.fromTangentSpace x u = v :=
      (NormedSpace.fromTangentSpace x).apply_symm_apply v
    calc ‖M v‖ = ‖hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) x y u‖ := by
          rw [heq u, hu]
      _ ≤ ‖hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) x y‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ u
      _ = ‖hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) x y‖ * ‖v‖ := by
          rw [norm_tangentSpace_vectorSpace, hu]
  rw [le_antisymm hle hge]
  simp [M, norm_smul, Real.norm_eq_abs]

/-- When `0 < d₁`, `Ker(A) = {0}`, and `0 < κ`, `‖Hess_x f(x, y)‖ > 0` in Example 2. -/
theorem ex2_norm_hessX_pos {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hker : Function.Injective A.toEuclideanLin) {κ : ℝ} (hκ : 0 < κ)
    (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    0 < ‖hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) x y‖ := by
  rw [ex2_norm_hessX, abs_of_pos hκ]
  refine mul_pos hκ ?_
  let e : EuclideanSpace ℝ (Fin d₁) := EuclideanSpace.single ⟨0, hd₁⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  have he0 : e ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v ↦ v ⟨0, hd₁⟩) h0
    simp [e] at h1
  have hAe0 : A.toEuclideanLin e ≠ 0 := (map_ne_zero_iff A.toEuclideanLin hker).mpr he0
  have hpos : 0 < ‖(Aᵀ * A).toEuclideanLin e‖ := by
    by_contra hle
    have hz : (Aᵀ * A).toEuclideanLin e = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    have hin : ⟪e, (Aᵀ * A).toEuclideanLin e⟫_ℝ = 0 := by rw [hz, inner_zero_right]
    rw [mul_toEuclideanLin, LinearMap.comp_apply, real_inner_comm,
      ← inner_apply_toEuclideanLin, real_inner_self_eq_norm_sq] at hin
    exact hAe0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hin))
  have hbound := (Aᵀ * A).toEuclideanLin.toContinuousLinearMap.le_opNorm e
  rw [he_norm, mul_one] at hbound
  exact hpos.trans_le hbound

/-- Quadratic form of `-Hess_y f` at `(x, exSphereVec A b x)` in Example 2. -/
theorem ex2_neg_hessY_inner {A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ}
    {b : EuclideanSpace ℝ (Fin (d₂ + 1))} (hb : b ∉ LinearMap.range A.toEuclideanLin)
    (κ : ℝ) (x : EuclideanSpace ℝ (Fin d₁))
    (η : TangentSpace (𝓡 d₂) (exSphereVec A b x)) :
    ⟪(-hessY (𝓡 d₂) (ex2Payoff A b κ) x (exSphereVec A b x)) η, η⟫_ℝ =
      ‖A.toEuclideanLin x - b‖ * ‖η‖ ^ 2 :=
  sphere_neg_hess_inner_of_eq A b hb (ex2Payoff A b κ) x (-(κ / 2) * ‖A.toEuclideanLin x‖ ^ 2)
    (fun q ↦ by rw [ex2Payoff_def, real_inner_comm]; ring) η

private lemma ex2_gradXY_eq_ex1 {A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ}
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (κ : ℝ) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    gradXY 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex2Payoff A b κ) x y =
      gradXY 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex1Payoff A b) x y := by
  have heq : (fun x' ↦ gradY (𝓡 d₂) (ex2Payoff A b κ) x' y) =
      fun x' ↦ gradY (𝓡 d₂) (ex1Payoff A b) x' y := by
    funext x'; apply injective_mvfderiv_subtypeVal_sphere y; rw [ex2_gradY, ex1_gradY]
  rw [gradXY_def, partialDerivX_def, heq, ← partialDerivX_def, ← gradXY_def]

private def ex2SchurTerm {d₁ d₂ : ℕ} (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (c : ℝ) (u : EuclideanSpace ℝ (Fin d₁)) : ℝ :=
  ‖A.toEuclideanLin (c • exPseudoInvVec A b) - b‖⁻¹ *
    ‖A.toEuclideanLin u -
      ⟪A.toEuclideanLin u,
        (exSphereVec A b (c • exPseudoInvVec A b) : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
        (exSphereVec A b (c • exPseudoInvVec A b) : EuclideanSpace ℝ (Fin (d₂ + 1)))‖ ^ 2

private lemma ex2_schur_formula {A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ}
    {b : EuclideanSpace ℝ (Fin (d₂ + 1))} (hb : b ∉ LinearMap.range A.toEuclideanLin)
    (κ c : ℝ) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (c • exPseudoInvVec A b)) :
    ⟪u, (hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) (c • exPseudoInvVec A b)
          (exSphereVec A b (c • exPseudoInvVec A b)) -
        gradYX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex2Payoff A b κ)
          (c • exPseudoInvVec A b) (exSphereVec A b (c • exPseudoInvVec A b)) ∘L
          (hessY (𝓡 d₂) (ex2Payoff A b κ) (c • exPseudoInvVec A b)
            (exSphereVec A b (c • exPseudoInvVec A b))).inverse ∘L
          gradXY 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex2Payoff A b κ)
            (c • exPseudoInvVec A b) (exSphereVec A b (c • exPseudoInvVec A b))) u⟫_ℝ =
      -κ * ‖A.toEuclideanLin (NormedSpace.fromTangentSpace (c • exPseudoInvVec A b) u)‖ ^ 2 +
        ex2SchurTerm A b c (NormedSpace.fromTangentSpace (c • exPseudoInvVec A b) u) := by
  have hC2 := contMDiff_ex2Payoff A b κ
    (c • exPseudoInvVec A b, exSphereVec A b (c • exPseudoInvVec A b))
  have hinv := hessY_inverse_smul_of_eq A b hb (ex2Payoff A b κ) (c • exPseudoInvVec A b)
    (-(κ / 2) * ‖A.toEuclideanLin (c • exPseudoInvVec A b)‖ ^ 2)
    (fun q ↦ by rw [ex2Payoff_def, real_inner_comm]; ring)
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inner_sub_right]
  have h1 : ⟪u, hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ)
      (c • exPseudoInvVec A b) (exSphereVec A b (c • exPseudoInvVec A b)) u⟫_ℝ =
      -κ * ‖A.toEuclideanLin
        (NormedSpace.fromTangentSpace (c • exPseudoInvVec A b) u)‖ ^ 2 := by
    rw [inner_tangentSpace_vectorSpace, ex2_hessX, real_inner_smul_right, mul_toEuclideanLin,
      LinearMap.comp_apply, real_inner_comm, ← inner_apply_toEuclideanLin,
      real_inner_self_eq_norm_sq]
  have h2 : ⟪u, gradYX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex2Payoff A b κ)
        (c • exPseudoInvVec A b) (exSphereVec A b (c • exPseudoInvVec A b))
        ((hessY (𝓡 d₂) (ex2Payoff A b κ) (c • exPseudoInvVec A b)
            (exSphereVec A b (c • exPseudoInvVec A b))).inverse
          (gradXY 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex2Payoff A b κ)
            (c • exPseudoInvVec A b) (exSphereVec A b (c • exPseudoInvVec A b)) u))⟫_ℝ =
      -ex2SchurTerm A b c (NormedSpace.fromTangentSpace (c • exPseudoInvVec A b) u) := by
    rw [← inner_gradXY_eq_inner_gradYX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) hC2, hinv,
      neg_apply, smul_apply, ContinuousLinearMap.id_apply, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ex2_gradXY_eq_ex1,
      norm_tangentSpace_sphere, ex1_gradXY]
    rfl
  rw [h1, h2, sub_neg_eq_add]

private lemma ex2_implicit_branch {d₁ d₂ : ℕ}
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hb : b ∉ LinearMap.range A.toEuclideanLin) :
    ∃ cFun : ℝ → ℝ,
      Tendsto cFun (𝓝 0) (𝓝 1) ∧
        ∀ᶠ κ in 𝓝 (0 : ℝ),
          cFun κ * (1 - κ * ‖A.toEuclideanLin (cFun κ • exPseudoInvVec A b) - b‖) = 1 := by
  let v₀ := A.toEuclideanLin (exPseudoInvVec A b)
  let F : ℝ × ℝ → ℝ := fun p ↦ p.2 * (1 - p.1 * ‖p.2 • v₀ - b‖) - 1
  have hne : (1 : ℝ) • v₀ - b ≠ 0 := by
    simpa [v₀] using apply_sub_ne_zero hb (exPseudoInvVec A b)
  have hfst : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ p.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) := hasStrictFDerivAt_fst
  have hsnd : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) := hasStrictFDerivAt_snd
  have hnorm_diff : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ ‖p.2 • v₀ - b‖)
      ((fderiv ℝ norm ((1 : ℝ) • v₀ - b)).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v₀))
      (0, 1) := by
    have hn : HasStrictFDerivAt norm (fderiv ℝ norm ((1 : ℝ) • v₀ - b)) ((1 : ℝ) • v₀ - b) :=
      (contDiffAt_norm ℝ hne).hasStrictFDerivAt_fderiv one_ne_zero
    exact hn.comp ((0 : ℝ), (1 : ℝ)) ((hsnd.smul_const v₀).sub_const b)
  have hmul : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ p.1 * ‖p.2 • v₀ - b‖)
      (‖(1 : ℝ) • v₀ - b‖ • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) :=
    (hfst.fun_mul hnorm_diff).congr_fderiv (ContinuousLinearMap.ext fun ⟨a, c⟩ ↦ by simp)
  have hF_diff : HasStrictFDerivAt F
      (ContinuousLinearMap.snd ℝ ℝ ℝ - ‖(1 : ℝ) • v₀ - b‖ • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (0, 1) :=
    ((hsnd.fun_mul (hmul.const_sub 1)).sub_const 1).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, c⟩ ↦ by simp; ring)
  have hinv : ((ContinuousLinearMap.snd ℝ ℝ ℝ -
      ‖(1 : ℝ) • v₀ - b‖ • ContinuousLinearMap.fst ℝ ℝ ℝ) ∘L .inr ℝ ℝ ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext fun t ↦ by simp⟩
  refine ⟨hF_diff.implicitFunctionOfProdDomain hinv,
    hF_diff.tendsto_implicitFunctionOfProdDomain hinv, ?_⟩
  filter_upwards [hF_diff.eventually_apply_implicitFunctionOfProdDomain hinv] with κ hκ
  have hF0 : F (0, 1) = 0 := by simp [F]
  rw [hF0] at hκ
  simpa [F, v₀, map_smul, sub_eq_zero] using hκ

private lemma ex2_uniform_schur_bound {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hker : Function.Injective A.toEuclideanLin)
    (hb : b ∉ LinearMap.range A.toEuclideanLin) :
    ∃ m > 0, ∀ᶠ c in 𝓝 (1 : ℝ),
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d₁)) 1, m < ex2SchurTerm A b c u := by
  have hline : Continuous (fun c : ℝ ↦ A.toEuclideanLin (c • exPseudoInvVec A b) - b) :=
    (A.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (continuous_id.smul continuous_const)).sub continuous_const
  have hr : Continuous (fun c : ℝ ↦ ‖A.toEuclideanLin (c • exPseudoInvVec A b) - b‖⁻¹) :=
    hline.norm.inv₀ fun c ↦ norm_ne_zero_iff.mpr (apply_sub_ne_zero hb (c • exPseudoInvVec A b))
  have hy_eq : (fun c : ℝ ↦
        (exSphereVec A b (c • exPseudoInvVec A b) : EuclideanSpace ℝ (Fin (d₂ + 1)))) =
      fun c ↦ ‖A.toEuclideanLin (c • exPseudoInvVec A b) - b‖⁻¹ •
        (A.toEuclideanLin (c • exPseudoInvVec A b) - b) :=
    funext fun c ↦ coe_exSphereVec_of_notMem hb (c • exPseudoInvVec A b)
  have hy : Continuous (fun c : ℝ ↦
      (exSphereVec A b (c • exPseudoInvVec A b) : EuclideanSpace ℝ (Fin (d₂ + 1)))) := by
    rw [hy_eq]
    exact hr.smul hline
  have hL : Continuous (fun u : EuclideanSpace ℝ (Fin d₁) ↦ A.toEuclideanLin u) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous
  have hy1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d₁) ↦
      (exSphereVec A b (p.1 • exPseudoInvVec A b) : EuclideanSpace ℝ (Fin (d₂ + 1)))) :=
    hy.comp continuous_fst
  have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d₁) ↦ ex2SchurTerm A b p.1 p.2) := by
    unfold ex2SchurTerm
    fun_prop (disch := intro p; exact norm_ne_zero_iff.mpr (apply_sub_ne_zero hb _))
  have hcont1 : Continuous (fun u : EuclideanSpace ℝ (Fin d₁) ↦ ex2SchurTerm A b 1 u) := by
    unfold ex2SchurTerm
    fun_prop
  have hK_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d₁)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hd₁⟩ (1 : ℝ), by simp [EuclideanSpace.single, PiLp.norm_single]⟩
  obtain ⟨uₘ, huₘ, hmin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d₁)) 1).exists_isMinOn hK_ne hcont1.continuousOn
  have huₘ_ne : uₘ ≠ 0 := fun h0 ↦ by
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at huₘ; norm_num at huₘ
  have hpos1 : 0 < ex2SchurTerm A b 1 uₘ := by
    let x₁ := (1 : ℝ) • exPseudoInvVec A b
    have hgrad_ne : gradXY 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex1Payoff A b)
        x₁ (exSphereVec A b x₁) ((NormedSpace.fromTangentSpace x₁).symm uₘ) ≠ 0 := fun h0 ↦ by
      have hne : ((NormedSpace.fromTangentSpace x₁).symm uₘ :
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) x₁) ≠ 0 := by simpa using huₘ_ne
      exact hne (ex1_gradXY_injective hker hb x₁ (by rwa [map_zero]))
    have himg_ne : mvfderiv (𝓡 d₂)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
          EuclideanSpace ℝ (Fin (d₂ + 1))) (exSphereVec A b x₁)
        (gradXY 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex1Payoff A b)
          x₁ (exSphereVec A b x₁) ((NormedSpace.fromTangentSpace x₁).symm uₘ)) ≠ 0 :=
      fun h0 ↦ hgrad_ne (injective_mvfderiv_subtypeVal_sphere _ (by rwa [map_zero]))
    rw [ex1_gradXY, ContinuousLinearEquiv.apply_symm_apply] at himg_ne
    unfold ex2SchurTerm
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (apply_sub_ne_zero hb x₁)))
      (pow_pos (norm_pos_iff.mpr himg_ne) 2)
  refine ⟨ex2SchurTerm A b 1 uₘ / 2, half_pos hpos1, ?_⟩
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d₁)) 1).eventually_forall_of_forall_eventually
    fun u hu ↦ hcont.continuousAt.eventually (Ioi_mem_nhds ?_)
  exact lt_of_lt_of_le (half_lt_self hpos1) (hmin hu)

private lemma ex2_gradX_eq_zero_of_branch {d₁ d₂ : ℕ}
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hb : b ∉ LinearMap.range A.toEuclideanLin) {κ c : ℝ}
    (hc : c * (1 - κ * ‖A.toEuclideanLin (c • exPseudoInvVec A b) - b‖) = 1) :
    gradX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ)
      (c • exPseudoInvVec A b) (exSphereVec A b (c • exPseudoInvVec A b)) = 0 := by
  let xStar := c • exPseudoInvVec A b
  let yStar := exSphereVec A b xStar
  apply (NormedSpace.fromTangentSpace xStar).injective
  rw [map_zero, ex2_gradX]
  have hAx_ne : ‖A.toEuclideanLin xStar - b‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (apply_sub_ne_zero hb xStar)
  have hAy : Aᵀ.toEuclideanLin (yStar : EuclideanSpace ℝ (Fin (d₂ + 1))) =
      (‖A.toEuclideanLin xStar - b‖⁻¹ * (c - 1)) • Aᵀ.toEuclideanLin b := by
    rw [coe_exSphereVec_of_notMem hb xStar, map_smul, map_sub,
      show A.toEuclideanLin xStar = c • A.toEuclideanLin (exPseudoInvVec A b) by
        simp [xStar, map_smul],
      map_smul, ← LinearMap.comp_apply, ← mul_toEuclideanLin,
      transpose_mul_self_toEuclideanLin_pinv,
      show c • Aᵀ.toEuclideanLin b - Aᵀ.toEuclideanLin b = (c - 1) • Aᵀ.toEuclideanLin b by
        rw [sub_smul, one_smul],
      smul_smul]
  have hAAx : κ • (Aᵀ * A).toEuclideanLin xStar = (κ * c) • Aᵀ.toEuclideanLin b := by
    simp only [xStar, map_smul, transpose_mul_self_toEuclideanLin_pinv, smul_smul]
  rw [hAy, hAAx, ← sub_smul]
  have hcoeff : ‖A.toEuclideanLin xStar - b‖⁻¹ * (c - 1) - κ * c = 0 := by
    have hmul_eq : c - 1 = κ * c * ‖A.toEuclideanLin xStar - b‖ := by linarith
    rw [hmul_eq]; field_simp [hAx_ne]; ring
  rw [hcoeff, zero_smul]

/-- **Proposition `prop:ex2dse_existence`**: When `b ∉ Range(A)` and `Ker(A) = {0}`, there exists
`κ₀ > 0` such that for every `0 < κ < κ₀`, there exists `c` close to `1` such that
`(x*, y*) = (c A⁺ b, (A x* - b) / ‖A x* - b‖)` is a Differential Stackelberg Equilibrium of
Example 2, with `Hess_x f(x*, y*) = -κ Aᵀ A` and `⟪-Hess_y f(x*, y*) η, η⟫ = ‖A x* - b‖ ‖η‖²`. -/
theorem ex2_isDSE {d₁ d₂ : ℕ}
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hker : Function.Injective A.toEuclideanLin)
    (hb : b ∉ LinearMap.range A.toEuclideanLin) :
    ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ < κ₀ →
      ∃ c : ℝ, |c - 1| < 1 / 2 ∧
        c * (1 - κ * ‖A.toEuclideanLin (c • exPseudoInvVec A b) - b‖) = 1 ∧
        let xStar := c • exPseudoInvVec A b
        let yStar := exSphereVec A b xStar
        IsDSE 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex2Payoff A b κ) xStar yStar ∧
          (∀ u, NormedSpace.fromTangentSpace xStar
            (hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex2Payoff A b κ) xStar yStar u) =
              (-κ) • (Aᵀ * A).toEuclideanLin (NormedSpace.fromTangentSpace xStar u)) ∧
          (∀ η, ⟪(-hessY (𝓡 d₂) (ex2Payoff A b κ) xStar yStar) η, η⟫_ℝ =
            ‖A.toEuclideanLin xStar - b‖ * ‖η‖ ^ 2) := by
  obtain ⟨cFun, hc_tend, hc_eq⟩ := ex2_implicit_branch A b hb
  have hc_half : ∀ᶠ κ in 𝓝 (0 : ℝ), |cFun κ - 1| < 1 / 2 := by
    filter_upwards [hc_tend (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with κ hκ
    simpa [Metric.mem_ball, Real.dist_eq] using hκ
  by_cases hd₁ : d₁ = 0
  · subst hd₁
    obtain ⟨κ₀, hκ₀, hball⟩ := Metric.eventually_nhds_iff.mp (hc_eq.and hc_half)
    refine ⟨κ₀, hκ₀, fun κ hκ_pos hκ_lt ↦ ?_⟩
    obtain ⟨hc_f, hc_h⟩ := @hball κ (by simpa [Real.dist_eq, abs_of_pos hκ_pos] using hκ_lt)
    refine ⟨cFun κ, hc_h, hc_f, ?_, fun u ↦ ex2_hessX A b κ _ _ u,
      fun η ↦ ex2_neg_hessY_inner hb κ _ η⟩
    refine ⟨ex2_gradX_eq_zero_of_branch A b hb hc_f,
      sphere_gradY_eq_zero_of_eq A b hb _ (ex2_gradY A b κ _ _),
      neg_hessY_posDef_of_eq A b hb (ex2Payoff A b κ) _
        (-(κ / 2) * ‖A.toEuclideanLin (cFun κ • exPseudoInvVec A b)‖ ^ 2)
        (fun q ↦ by rw [ex2Payoff_def, real_inner_comm]; ring),
      fun u hu ↦ (hu ((NormedSpace.fromTangentSpace _).injective (Subsingleton.elim _ _))).elim⟩
  · have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero hd₁
    obtain ⟨m, hm, hbound⟩ := ex2_uniform_schur_bound hd₁_pos A b hker hb
    let C : ℝ := ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1
    have hsmall : ∀ᶠ κ in 𝓝 (0 : ℝ), κ * C < m := by
      have hmul : Tendsto (fun κ : ℝ ↦ κ * C) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const C
      exact hmul (Iio_mem_nhds hm)
    obtain ⟨κ₀, hκ₀, hball⟩ :=
      Metric.eventually_nhds_iff.mp
        ((hc_eq.and hc_half).and ((hc_tend.eventually hbound).and hsmall))
    refine ⟨κ₀, hκ₀, fun κ hκ_pos hκ_lt ↦ ?_⟩
    obtain ⟨⟨hc_f, hc_h⟩, hc_s, hκ_s⟩ :=
      @hball κ (by simpa [Real.dist_eq, abs_of_pos hκ_pos] using hκ_lt)
    refine ⟨cFun κ, hc_h, hc_f, ?_, fun u ↦ ex2_hessX A b κ _ _ u,
      fun η ↦ ex2_neg_hessY_inner hb κ _ η⟩
    let c := cFun κ
    let xStar := c • exPseudoInvVec A b
    let yStar := exSphereVec A b xStar
    refine ⟨ex2_gradX_eq_zero_of_branch A b hb hc_f,
      sphere_gradY_eq_zero_of_eq A b hb xStar (ex2_gradY A b κ xStar yStar),
      neg_hessY_posDef_of_eq A b hb (ex2Payoff A b κ) xStar
        (-(κ / 2) * ‖A.toEuclideanLin xStar‖ ^ 2)
        (fun q ↦ by rw [ex2Payoff_def, real_inner_comm]; ring),
      fun u hu ↦ ?_⟩
    rw [ex2_schur_formula hb κ c u]
    set u' := NormedSpace.fromTangentSpace xStar u
    have hu' : u' ≠ 0 :=
      fun h0 ↦ hu ((NormedSpace.fromTangentSpace xStar).injective (by simpa [u'] using h0))
    have hnu : 0 < ‖u'‖ := norm_pos_iff.mpr hu'
    let v : EuclideanSpace ℝ (Fin d₁) := ‖u'‖⁻¹ • u'
    have hv_mem : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d₁)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hnu.ne']
    have hv_bound := hc_s v hv_mem
    have hAv_le : ‖A.toEuclideanLin v‖ ^ 2 ≤ C := by
      have h1 : ‖A.toEuclideanLin v‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
        simpa [mem_sphere_zero_iff_norm.mp hv_mem] using
          A.toEuclideanLin.toContinuousLinearMap.le_opNorm v
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      dsimp only [C]; linarith
    have hv_pos : 0 < -κ * ‖A.toEuclideanLin v‖ ^ 2 + ex2SchurTerm A b c v := by
      linarith [mul_le_mul_of_nonneg_left hAv_le hκ_pos.le]
    have hscale : -κ * ‖A.toEuclideanLin u'‖ ^ 2 + ex2SchurTerm A b c u' =
        ‖u'‖ ^ 2 * (-κ * ‖A.toEuclideanLin v‖ ^ 2 + ex2SchurTerm A b c v) := by
      unfold ex2SchurTerm
      conv_lhs => rw [show u' = ‖u'‖ • v by simp [v, smul_inv_smul₀ hnu.ne']]
      have hsub :
          A.toEuclideanLin (‖u'‖ • v) -
            ⟪A.toEuclideanLin (‖u'‖ • v),
              (exSphereVec A b (c • exPseudoInvVec A b) :
                EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
              (exSphereVec A b (c • exPseudoInvVec A b) :
                EuclideanSpace ℝ (Fin (d₂ + 1))) =
            ‖u'‖ • (A.toEuclideanLin v -
              ⟪A.toEuclideanLin v,
                (exSphereVec A b (c • exPseudoInvVec A b) :
                  EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
                (exSphereVec A b (c • exPseudoInvVec A b) :
                  EuclideanSpace ℝ (Fin (d₂ + 1)))) := by
        rw [map_smul, real_inner_smul_left, smul_sub, smul_smul]
      rw [hsub, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_norm, mul_pow, mul_pow]
      ring
    rw [hscale]
    exact mul_pos (pow_pos hnu 2) hv_pos

end Example2

/-! ### 4. Example 3 (`prop:ex3dne_existence`) -/

section Example3

variable {d₁ d₂ : ℕ}

/-- Payoff function of Example 3: `f(x, y) = (1 / 2) ‖A x + y - b‖²` on `ℝ^{d₁} × S^{d₂}`. -/
def ex3Payoff (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (p : EuclideanSpace ℝ (Fin d₁) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) : ℝ :=
  (1 / 2 : ℝ) * ‖A.toEuclideanLin p.1 + (p.2 : EuclideanSpace ℝ (Fin (d₂ + 1))) - b‖ ^ 2

theorem ex3Payoff_def (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (p : EuclideanSpace ℝ (Fin d₁) ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    ex3Payoff A b p =
      (1 / 2 : ℝ) * ‖A.toEuclideanLin p.1 + (p.2 : EuclideanSpace ℝ (Fin (d₂ + 1))) - b‖ ^ 2 :=
  rfl

private lemma ex3Payoff_eq_height_add (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (x : EuclideanSpace ℝ (Fin d₁))
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    ex3Payoff A b (x, q) =
      ⟪A.toEuclideanLin x - b, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ +
        (1 / 2 : ℝ) * (‖A.toEuclideanLin x - b‖ ^ 2 + 1) := by
  have hq : ‖(q : EuclideanSpace ℝ (Fin (d₂ + 1)))‖ = 1 := norm_eq_of_mem_sphere q
  rw [ex3Payoff_def, show A.toEuclideanLin x + (q : EuclideanSpace ℝ (Fin (d₂ + 1))) - b =
      (A.toEuclideanLin x - b) + (q : EuclideanSpace ℝ (Fin (d₂ + 1))) by module,
    norm_add_sq_real, hq, one_pow]
  ring

/-- Regularity of the Example 3 payoff: `ex3Payoff A b` is `C²` on `ℝ^{d₁} × S^{d₂}`. -/
theorem contMDiff_ex3Payoff (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂)) 𝓘(ℝ) 2 (ex3Payoff A b) := by
  have hA : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d₂ + 1))) 2
      (fun p : EuclideanSpace ℝ (Fin d₁) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦ A.toEuclideanLin p.1) :=
    (A.toEuclideanLin.toContinuousLinearMap.contDiff.contMDiff).comp
      (contMDiff_fst : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂))
        𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) 2 Prod.fst)
  have hy : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d₂ + 1))) 2
      (fun p : EuclideanSpace ℝ (Fin d₁) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
          (p.2 : EuclideanSpace ℝ (Fin (d₂ + 1)))) :=
    (contMDiff_coe_sphere (m := 2) (n := d₂)).comp
      (contMDiff_snd : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)).prod (𝓡 d₂)) (𝓡 d₂) 2 Prod.snd)
  have houter : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (d₂ + 1))) 𝓘(ℝ) 2
      (fun z : EuclideanSpace ℝ (Fin (d₂ + 1)) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contMDiff
  exact houter.comp ((hA.add hy).sub contMDiff_const)

/-- Partial gradient in `x` for Example 3: `grad_x f(x, y) = Aᵀ (A x + y - b)`. -/
theorem ex3_gradX (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    NormedSpace.fromTangentSpace x
        (gradX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex3Payoff A b) x y) =
      Aᵀ.toEuclideanLin (A.toEuclideanLin x + (y : EuclideanSpace ℝ (Fin (d₂ + 1))) - b) := by
  refine gradX_euclidean_of_hasFDerivAt ?_
  have haff : HasFDerivAt
      (fun x' ↦ A.toEuclideanLin x' + (y : EuclideanSpace ℝ (Fin (d₂ + 1))) - b)
      A.toEuclideanLin.toContinuousLinearMap x := by
    rw [show (fun x' ↦ A.toEuclideanLin x' + (y : EuclideanSpace ℝ (Fin (d₂ + 1))) - b) =
        fun x' ↦ A.toEuclideanLin x' + ((y : EuclideanSpace ℝ (Fin (d₂ + 1))) - b) from
      funext fun x' ↦ add_sub_assoc _ _ _]
    exact A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.add_const _
  refine ((haff.norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    innerSL_apply_apply, smul_eq_mul, inner_apply_toEuclideanLin]
  ring

/-- Partial gradient in `y` for Example 3, read in ambient coordinates:
`grad_y f(x, y) = (I - y yᵀ)(A x + y - b) = (I - y yᵀ)(A x - b)`. -/
theorem ex3_gradY (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1) :
    mvfderiv (𝓡 d₂)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 →
          EuclideanSpace ℝ (Fin (d₂ + 1))) y
        (gradY (𝓡 d₂) (ex3Payoff A b) x y) =
      (A.toEuclideanLin x - b) -
        ⟪A.toEuclideanLin x - b, (y : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ •
          (y : EuclideanSpace ℝ (Fin (d₂ + 1))) := by
  rw [gradY_def, show (fun q ↦ ex3Payoff A b (x, q)) =
      fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1 ↦
        ⟪A.toEuclideanLin x - b, (q : EuclideanSpace ℝ (Fin (d₂ + 1)))⟫_ℝ +
          (1 / 2 : ℝ) * (‖A.toEuclideanLin x - b‖ ^ 2 + 1) from
    funext (ex3Payoff_eq_height_add A b x)]
  exact mvfderiv_coe_mgradient_height_add_const (A.toEuclideanLin x - b) _ y

/-- Partial Hessian in `x` for Example 3: `Hess_x f(x, y) = Aᵀ A`. -/
theorem ex3_hessX (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ)
    (b : EuclideanSpace ℝ (Fin (d₂ + 1))) (x : EuclideanSpace ℝ (Fin d₁))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d₂ + 1))) 1)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) x) :
    NormedSpace.fromTangentSpace x
        (hessX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex3Payoff A b) x y u) =
      (Aᵀ * A).toEuclideanLin (NormedSpace.fromTangentSpace x u) := by
  let L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
    (Aᵀ * A).toEuclideanLin.toContinuousLinearMap
  have hL : HasFDerivAt
      (fun x' ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin x' + (y : EuclideanSpace ℝ (Fin (d₂ + 1))) - b))
      L x := by
    have heq : (fun x' ↦ Aᵀ.toEuclideanLin
          (A.toEuclideanLin x' + (y : EuclideanSpace ℝ (Fin (d₂ + 1))) - b)) =
        fun x' ↦ L x' + Aᵀ.toEuclideanLin ((y : EuclideanSpace ℝ (Fin (d₂ + 1))) - b) := by
      funext x'
      simp only [L, LinearMap.coe_toContinuousLinearMap', mul_toEuclideanLin, LinearMap.comp_apply]
      rw [add_sub_assoc, map_add]
    rw [heq]; exact L.hasFDerivAt.add_const _
  exact hessX_euclidean_of_grad_eq (fun x' ↦ ex3_gradX A b x' y) hL u

/-- Quadratic form of `-Hess_y f` at `(x*, y*)` in Example 3:
`⟪(-hessY) η, η⟫ = ‖A x* - b‖ * ‖η‖²`. -/
theorem ex3_neg_hessY_inner {A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ}
    {b : EuclideanSpace ℝ (Fin (d₂ + 1))} (hb : b ∉ LinearMap.range A.toEuclideanLin)
    (η : TangentSpace (𝓡 d₂) (exSphereVec A b (exPseudoInvVec A b))) :
    ⟪(-hessY (𝓡 d₂) (ex3Payoff A b) (exPseudoInvVec A b)
        (exSphereVec A b (exPseudoInvVec A b))) η, η⟫_ℝ =
      ‖A.toEuclideanLin (exPseudoInvVec A b) - b‖ * ‖η‖ ^ 2 :=
  sphere_neg_hess_inner_of_eq A b hb (ex3Payoff A b) (exPseudoInvVec A b) _
    (ex3Payoff_eq_height_add A b (exPseudoInvVec A b)) η

/-- **Proposition `prop:ex3dne_existence`**: When `b ∉ Range(A)` and `Ker(A) = {0}`,
`(x*, y*) = (A⁺ b, (A x* - b) / ‖A x* - b‖)` is a Differential Nash Equilibrium of Example 3. -/
theorem ex3_isDNE {d₁ d₂ : ℕ}
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hker : Function.Injective A.toEuclideanLin)
    (hb : b ∉ LinearMap.range A.toEuclideanLin) :
    let xStar := exPseudoInvVec A b
    let yStar := exSphereVec A b xStar
    IsDNE 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex3Payoff A b) xStar yStar := by
  intro xStar yStar
  have hgX : gradX 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (ex3Payoff A b) xStar yStar = 0 := by
    apply (NormedSpace.fromTangentSpace xStar).injective
    rw [map_zero, ex3_gradX, show A.toEuclideanLin xStar +
      (yStar : EuclideanSpace ℝ (Fin (d₂ + 1))) - b =
      (A.toEuclideanLin xStar - b) + (yStar : EuclideanSpace ℝ (Fin (d₂ + 1))) by module, map_add,
      transpose_toEuclideanLin_apply_sub_pinv, transpose_toEuclideanLin_exSphereVec_pinv hb,
      add_zero]
  have hgY : gradY (𝓡 d₂) (ex3Payoff A b) xStar yStar = 0 :=
    sphere_gradY_eq_zero_of_eq A b hb xStar (ex3_gradY A b xStar yStar)
  have hnegY : IsOperatorPosDef (-hessY (𝓡 d₂) (ex3Payoff A b) xStar yStar) :=
    neg_hessY_posDef_of_eq A b hb (ex3Payoff A b) xStar _ (ex3Payoff_eq_height_add A b xStar)
  refine ⟨hgX, hgY, hnegY, fun u hu ↦ ?_⟩
  rw [inner_tangentSpace_vectorSpace, ex3_hessX, mul_toEuclideanLin, LinearMap.comp_apply,
    real_inner_comm, ← inner_apply_toEuclideanLin, real_inner_self_eq_norm_sq]
  have hu' : NormedSpace.fromTangentSpace xStar u ≠ 0 :=
    fun h0 ↦ hu ((NormedSpace.fromTangentSpace xStar).injective (by simpa using h0))
  exact pow_pos (norm_pos_iff.mpr ((map_ne_zero_iff A.toEuclideanLin hker).mpr hu')) 2

/-- Corollary of `prop:ex3dne_existence`: `(x*, y*)` is also a Differential Stackelberg
Equilibrium of Example 3. -/
theorem ex3_isDSE {d₁ d₂ : ℕ}
    (A : Matrix (Fin (d₂ + 1)) (Fin d₁) ℝ) (b : EuclideanSpace ℝ (Fin (d₂ + 1)))
    (hker : Function.Injective A.toEuclideanLin)
    (hb : b ∉ LinearMap.range A.toEuclideanLin) :
    let xStar := exPseudoInvVec A b
    let yStar := exSphereVec A b xStar
    IsDSE 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂) (ex3Payoff A b) xStar yStar :=
  (ex3_isDNE A b hker hb).isDSE 𝓘(ℝ, EuclideanSpace ℝ (Fin d₁)) (𝓡 d₂)
    (contMDiff_ex3Payoff A b (_, _))

end Example3

end Papers.arxiv_2405_13392
