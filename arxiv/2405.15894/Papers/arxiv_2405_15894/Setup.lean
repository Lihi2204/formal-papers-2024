module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Iutzeler, Edouard Pauwels, Samuel
   Vaiter, "Derivatives of Stochastic Gradient Descent in parametric optimization",
   arXiv:2405.15894 (v1), https://arxiv.org/abs/2405.15894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2405_15894.MatrixJacobian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.Strong

/-!
# Parametric SGD Partial-Hessian Calculus and Regularity Assumptions

Joint `(x, θ)` Hessian calculus, block identifications, and the standing regularity,
Lipschitz-Hessian, and strong convexity predicate `IsParametricSgdObj` (Assumption 1) from
Franck Iutzeler, Edouard Pauwels, and Samuel Vaiter, *Derivatives of Stochastic Gradient Descent
in parametric optimization* (`arXiv:2405.15894`), proved in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2405_15894.paramGrad`, `Papers.arxiv_2405_15894.paramHessianXX`,
  `Papers.arxiv_2405_15894.paramHessianXTheta`, `Papers.arxiv_2405_15894.jointHessianMatrix`:
  sample `x`-gradient, partial Hessians `∇²_{xx} f` and `∇²_{xθ} f`, joint `(x, θ)` Hessian matrix,
  block identifications (`jointHessianMatrix_inl_inl`, `jointHessianMatrix_inl_inr`), joint
  `paramGrad` Fréchet derivative (`hasFDerivAt_paramGrad_joint`), and submatrix Frobenius bounds.
* `Papers.arxiv_2405_15894.IsParametricSgdObj`: standing regularity, Lipschitz-Hessian,
  jointly smooth `x`-gradient, strong convexity, and measurability assumption on `f`, together with
  partial-Hessian symmetry, uniform operator-norm and Frobenius bounds, Frobenius positive
  definiteness, condition-number lower bound `1 ≤ L / μ`, and sample measurability of derivatives.

## Source correspondence

* `Parts/setup.tex`:
  * Subsection 2.2, Assumption 1:
    `IsParametricSgdObj` and its operator-norm, symmetry, positive-definiteness, and
    measurability consequences.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2405_15894

/-! ### 1. Joint Euclidean Product Space, Partial Hessians, and Block Structure -/

/-- Standard orthonormal basis vector of
`WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))` indexed by `Fin d ⊕ Fin m`. -/
def jointBasisVec {d m : ℕ} :
    Fin d ⊕ Fin m → WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))
  | Sum.inl i => WithLp.toLp 2 (EuclideanSpace.single i 1, 0)
  | Sum.inr j => WithLp.toLp 2 (0, EuclideanSpace.single j 1)

@[simp, grind =]
theorem jointBasisVec_inl {d m : ℕ} (i : Fin d) :
    jointBasisVec (m := m) (Sum.inl i) = WithLp.toLp 2 (EuclideanSpace.single i 1, 0) :=
  by rfl

@[simp, grind =]
theorem jointBasisVec_inr {d m : ℕ} (j : Fin m) :
    jointBasisVec (d := d) (Sum.inr j) = WithLp.toLp 2 (0, EuclideanSpace.single j 1) :=
  by rfl

/-- Isometric equivalence between the joint Euclidean product
`WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))` and
`EuclideanSpace ℝ (Fin d ⊕ Fin m)`. -/
def jointEuclideanEquiv (d m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin d ⊕ Fin m) where
  toFun z := WithLp.toLp 2 (Sum.elim z.ofLp.1.ofLp z.ofLp.2.ofLp)
  invFun w := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inl i)),
     WithLp.toLp 2 (fun j ↦ w.ofLp (Sum.inr j)))
  map_add' z₁ z₂ := by ext r; cases r <;> rfl
  map_smul' c z := by ext r; cases r <;> rfl
  left_inv z := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).injective
    ext <;> rfl
  right_inv w := by ext r; cases r <;> rfl
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rfl

theorem ofLp_jointEuclideanEquiv_apply {d m : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))
    (a : Fin d ⊕ Fin m) :
    (jointEuclideanEquiv d m z).ofLp a = ⟪z, jointBasisVec a⟫_ℝ := by
  cases a with
  | inl i => simp [jointEuclideanEquiv, jointBasisVec_inl, EuclideanSpace.inner_single_right]
  | inr j => simp [jointEuclideanEquiv, jointBasisVec_inr, EuclideanSpace.inner_single_right]

@[simp]
theorem jointEuclideanEquiv_symm_single {d m : ℕ} (a : Fin d ⊕ Fin m) :
    (jointEuclideanEquiv d m).symm (EuclideanSpace.single a 1) = jointBasisVec a := by
  cases a with
  | inl i =>
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    apply Prod.ext
    · ext k
      change (EuclideanSpace.single (Sum.inl i) (1 : ℝ)).ofLp (Sum.inl k) =
        (EuclideanSpace.single i (1 : ℝ)).ofLp k
      simp [PiLp.single_apply]
    · ext k
      change (EuclideanSpace.single (Sum.inl i) (1 : ℝ)).ofLp (Sum.inr k) = 0
      simp
  | inr j =>
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    apply Prod.ext
    · ext k
      change (EuclideanSpace.single (Sum.inr j) (1 : ℝ)).ofLp (Sum.inl k) = 0
      simp
    · ext k
      change (EuclideanSpace.single (Sum.inr j) (1 : ℝ)).ofLp (Sum.inr k) =
        (EuclideanSpace.single j (1 : ℝ)).ofLp k
      simp [PiLp.single_apply]

/-- Sample gradient `∇_x f(x, θ; ξ) ∈ ℝ^d` of `f` with respect to `x`. -/
def paramGrad {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ f y θ ξ) x

theorem paramGrad_def {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    paramGrad f x θ ξ = gradient (fun y ↦ f y θ ξ) x :=
  by rfl

/-- Pure state Hessian matrix `∇²_{xx} f(x, θ; ξ) ∈ ℝ^{d × d}`. -/
def paramHessianXX {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    Matrix (Fin d) (Fin d) ℝ :=
  jacobianMatrix (fun y ↦ paramGrad f y θ ξ) x

theorem paramHessianXX_def {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    paramHessianXX f x θ ξ = jacobianMatrix (fun y ↦ paramGrad f y θ ξ) x :=
  by rfl

/-- Mixed partial Hessian matrix `∇²_{xθ} f(x, θ; ξ) ∈ ℝ^{d × m}`. -/
def paramHessianXTheta {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    Matrix (Fin d) (Fin m) ℝ :=
  jacobianMatrix (fun θ' ↦ paramGrad f x θ' ξ) θ

theorem paramHessianXTheta_def {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    paramHessianXTheta f x θ ξ = jacobianMatrix (fun θ' ↦ paramGrad f x θ' ξ) θ :=
  by rfl

/-- Joint `(x, θ)` Hessian matrix `∇²_{(x,θ)} f(x, θ; ξ) ∈ ℝ^{(d+m) × (d+m)}` indexed by
`Fin d ⊕ Fin m`. -/
def jointHessianMatrix {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  fun a b ↦
    ⟪fderiv ℝ
      (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ))
      (WithLp.toLp 2 (x, θ)) (jointBasisVec b),
      jointBasisVec a⟫_ℝ

theorem jointHessianMatrix_def {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    jointHessianMatrix f x θ ξ =
      fun a b ↦
        ⟪fderiv ℝ
          (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            f z.ofLp.1 z.ofLp.2 ξ))
          (WithLp.toLp 2 (x, θ)) (jointBasisVec b),
          jointBasisVec a⟫_ℝ :=
  by rfl

@[simp, grind =]
theorem jointHessianMatrix_apply {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ)
    (a b : Fin d ⊕ Fin m) :
    jointHessianMatrix f x θ ξ a b =
      ⟪fderiv ℝ
        (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f z.ofLp.1 z.ofLp.2 ξ))
        (WithLp.toLp 2 (x, θ)) (jointBasisVec b),
        jointBasisVec a⟫_ℝ :=
  by rfl

/-- Continuous linear operator representation of `jointHessianMatrix` via `jointEuclideanEquiv`. -/
theorem toEuclideanCLM_jointHessianMatrix {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (jointHessianMatrix f x θ ξ) =
      (jointEuclideanEquiv d m).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ
          (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            f z.ofLp.1 z.ofLp.2 ξ))
          (WithLp.toLp 2 (x, θ))).comp
          (jointEuclideanEquiv d m).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext w a
  rw [Matrix.ofLp_toEuclideanCLM]
  change (jointHessianMatrix f x θ ξ *ᵥ w.ofLp) a = _
  rw [Matrix.mulVec, dotProduct]
  conv_rhs =>
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (jointEuclideanEquiv d m
      ((fderiv ℝ
        (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f z.ofLp.1 z.ofLp.2 ξ))
        (WithLp.toLp 2 (x, θ)))
        ((jointEuclideanEquiv d m).symm w))).ofLp a
    rw [ofLp_jointEuclideanEquiv_apply, euclideanSpace_eq_sum_single w]
  simp only [map_sum, map_smul, jointEuclideanEquiv_symm_single, sum_inner,
    real_inner_smul_left, jointHessianMatrix_apply, mul_comm]

open scoped Matrix.Norms.Frobenius in
/-- Operator norm difference of the joint Hessian operators is bounded by the Frobenius norm
difference of `jointHessianMatrix`. -/
theorem norm_fderiv_gradient_sub_le_jointHessianMatrix {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    ‖fderiv ℝ
        (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f z.ofLp.1 z.ofLp.2 ξ))
        (WithLp.toLp 2 (x₁, θ₁)) -
      fderiv ℝ
        (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f z.ofLp.1 z.ofLp.2 ξ))
        (WithLp.toLp 2 (x₂, θ₂))‖ ≤
      ‖jointHessianMatrix f x₁ θ₁ ξ - jointHessianMatrix f x₂ θ₂ ξ‖ := by
  let e := jointEuclideanEquiv d m
  let eCLM := e.toContinuousLinearEquiv.toContinuousLinearMap
  let esCLM := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let H₁ := fderiv ℝ
    (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
      f z.ofLp.1 z.ofLp.2 ξ))
    (WithLp.toLp 2 (x₁, θ₁))
  let H₂ := fderiv ℝ
    (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
      f z.ofLp.1 z.ofLp.2 ξ))
    (WithLp.toLp 2 (x₂, θ₂))
  have heq : ‖H₁ - H₂‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (jointHessianMatrix f x₁ θ₁ ξ - jointHessianMatrix f x₂ θ₂ ξ)‖ := by
    rw [map_sub, toEuclideanCLM_jointHessianMatrix, toEuclideanCLM_jointHessianMatrix]
    have hsub : eCLM.comp (H₁.comp esCLM) - eCLM.comp (H₂.comp esCLM) =
        eCLM.comp ((H₁ - H₂).comp esCLM) := by
      ext v; simp
    rw [hsub]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      have h1 := (eCLM.comp ((H₁ - H₂).comp esCLM)).le_opNorm (e z)
      have hl : ‖(eCLM.comp ((H₁ - H₂).comp esCLM)) (e z)‖ = ‖H₁ z - H₂ z‖ := by
        calc
          ‖(eCLM.comp ((H₁ - H₂).comp esCLM)) (e z)‖
              = ‖e (H₁ z - H₂ z)‖ := by simp [eCLM, esCLM]
          _ = ‖H₁ z - H₂ z‖ := e.norm_map _
      have hr : ‖e z‖ = ‖z‖ := e.norm_map z
      rwa [hl, hr] at h1
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
      have h1 := (H₁ - H₂).le_opNorm (e.symm w)
      have hl : ‖(eCLM.comp ((H₁ - H₂).comp esCLM)) w‖ = ‖(H₁ - H₂) (e.symm w)‖ := by
        calc
          ‖(eCLM.comp ((H₁ - H₂).comp esCLM)) w‖
              = ‖e ((H₁ - H₂) (e.symm w))‖ := by simp [eCLM, esCLM]
          _ = ‖(H₁ - H₂) (e.symm w)‖ := e.norm_map _
      have hr : ‖e.symm w‖ = ‖w‖ := e.symm.norm_map w
      rwa [← hl, hr] at h1
  rw [heq, ← euclideanCLM_eq_toEuclideanCLM]
  exact l2_opNorm_le_frobenius _

private def jointInlCLM (d m : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))

private def jointInrCLM (d m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))

private lemma jointInlCLM_apply {d m : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    jointInlCLM d m u = WithLp.toLp 2 (u, 0) :=
  by rfl

private lemma jointInrCLM_apply {d m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    jointInrCLM d m v = WithLp.toLp 2 (0, v) :=
  by rfl

private lemma norm_jointInlCLM_apply {d m : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖jointInlCLM d m u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp [jointInlCLM_apply]

private lemma norm_jointInrCLM_apply {d m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖jointInrCLM d m v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp [jointInrCLM_apply]

private lemma hasFDerivAt_toLp_left {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y ↦ WithLp.toLp 2 (y, θ)) (jointInlCLM d m) x := by
  have heq : (fun y ↦ WithLp.toLp 2 (y, θ)) =
      fun y ↦ jointInlCLM d m y + WithLp.toLp 2 (0, θ) := by
    ext y
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    simp [jointInlCLM_apply]
  rw [heq]
  simpa using (jointInlCLM d m).hasFDerivAt.add_const (WithLp.toLp 2 (0, θ))

private lemma hasFDerivAt_toLp_right {d m : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun θ' ↦ WithLp.toLp 2 (x, θ')) (jointInrCLM d m) θ := by
  have heq : (fun θ' ↦ WithLp.toLp 2 (x, θ')) =
      fun θ' ↦ WithLp.toLp 2 (x, 0) + jointInrCLM d m θ' := by
    ext θ'
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    simp [jointInrCLM_apply]
  rw [heq]
  simpa using ((jointInrCLM d m).hasFDerivAt (x := θ)).const_add (WithLp.toLp 2 (x, 0))

/-- Whenever `z ↦ f z.ofLp.1 z.ofLp.2 ξ` is differentiable at `WithLp.toLp 2 (x, θ)`, the partial
gradient `paramGrad f x θ ξ` coincides with the first component of the joint gradient. -/
theorem paramGrad_eq_fst_gradient {d m : ℕ} {Ξ : Type*}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin m)} {ξ : Ξ}
    (hdiff : DifferentiableAt ℝ
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.toLp 2 (x, θ))) :
    paramGrad f x θ ξ =
      (gradient
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          f z.ofLp.1 z.ofLp.2 ξ)
        (WithLp.toLp 2 (x, θ))).ofLp.1 := by
  let F : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun z ↦ f z.ofLp.1 z.ofLp.2 ξ
  have hF : HasFDerivAt F (toDual ℝ _ (gradient F (WithLp.toLp 2 (x, θ))))
      (WithLp.toLp 2 (x, θ)) := hdiff.hasGradientAt.hasFDerivAt
  have hcomp := HasFDerivAt.comp (𝕜 := ℝ) x hF (hasFDerivAt_toLp_left x θ)
  have hdual : (toDual ℝ _ (gradient F (WithLp.toLp 2 (x, θ)))).comp (jointInlCLM d m) =
      toDual ℝ _ (gradient F (WithLp.toLp 2 (x, θ))).ofLp.1 := by
    ext u
    change ⟪gradient F (WithLp.toLp 2 (x, θ)),
        WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin m)))⟫_ℝ =
      ⟪(gradient F (WithLp.toLp 2 (x, θ))).ofLp.1, u⟫_ℝ
    rw [WithLp.prod_inner_apply]
    simp
  rw [hdual] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient

private lemma isOpen_preimage_univ_prod {d m : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin m))}
    (hΘ : IsOpen Θ) :
    IsOpen (WithLp.ofLp ⁻¹'
      (Set.univ ×ˢ Θ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))) :
      Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))) :=
  (isOpen_univ.prod hΘ).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).continuous

private lemma contDiffAt_joint_of_contDiffOn {d m : ℕ} {Ξ : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {ξ : Ξ}
    (hΘ : IsOpen Θ)
    (hf : ContDiffOn ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)))
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    ContDiffAt ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.toLp 2 (x, θ)) :=
  have hz : WithLp.toLp 2 (x, θ) ∈ WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ) := ⟨trivial, hθ⟩
  (hf _ hz).contDiffAt ((isOpen_preimage_univ_prod hΘ).mem_nhds hz)

private lemma hasFDerivAt_paramGrad_eq_fstL_comp {d m : ℕ} {Ξ : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {ξ : Ξ}
    (hΘ : IsOpen Θ)
    (hf : ContDiffOn ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)))
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    HasFDerivAt
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        paramGrad f z.ofLp.1 z.ofLp.2 ξ)
      ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).comp
        (fderiv ℝ
          (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            f z.ofLp.1 z.ofLp.2 ξ))
          (WithLp.toLp 2 (x, θ))))
      (WithLp.toLp 2 (x, θ)) := by
  let F : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun z ↦ f z.ofLp.1 z.ofLp.2 ξ
  let z₀ := WithLp.toLp 2 (x, θ)
  have hc2 : ContDiffAt ℝ 2 F z₀ := contDiffAt_joint_of_contDiffOn hΘ hf x hθ
  have hg_diff : DifferentiableAt ℝ (gradient F) z₀ :=
    (hc2.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt
      (fun z ↦ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
        (gradient F z))
      ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).comp
        (fderiv ℝ (gradient F) z₀)) z₀ :=
    (WithLp.fstL 2 ℝ _ _).hasFDerivAt.comp z₀ hg_diff.hasFDerivAt
  have hev : (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
      paramGrad f z.ofLp.1 z.ofLp.2 ξ) =ᶠ[𝓝 z₀]
      fun z ↦ WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
        (gradient F z) := by
    have hmem : (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ) :
        Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))) ∈ 𝓝 z₀ :=
      (isOpen_preimage_univ_prod hΘ).mem_nhds ⟨trivial, hθ⟩
    filter_upwards [hmem] with z hz
    have hc2_z : ContDiffAt ℝ 2 F (WithLp.toLp 2 (z.ofLp.1, z.ofLp.2)) :=
      contDiffAt_joint_of_contDiffOn hΘ hf z.ofLp.1 hz.2
    exact paramGrad_eq_fst_gradient (hc2_z.differentiableAt (by norm_num))
  exact hcomp.congr_of_eventuallyEq hev

/-- Upper-left `d × d` block identification of `jointHessianMatrix`. -/
theorem jointHessianMatrix_inl_inl {d m : ℕ} {Ξ : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {ξ : Ξ}
    (hΘ : IsOpen Θ)
    (hf : ContDiffOn ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)))
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (i k : Fin d) :
    jointHessianMatrix f x θ ξ (Sum.inl i) (Sum.inl k) = paramHessianXX f x θ ξ i k := by
  have hjoint := hasFDerivAt_paramGrad_eq_fstL_comp hΘ hf x hθ
  have hx : HasFDerivAt
      ((fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          paramGrad f z.ofLp.1 z.ofLp.2 ξ) ∘ fun y ↦ WithLp.toLp 2 (y, θ))
      (((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).comp
        (fderiv ℝ
          (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            f z.ofLp.1 z.ofLp.2 ξ))
          (WithLp.toLp 2 (x, θ)))).comp (jointInlCLM d m)) x :=
    hjoint.comp x (hasFDerivAt_toLp_left x θ)
  rw [paramHessianXX_def, jacobianMatrix_apply,
    show (fun y ↦ paramGrad f y θ ξ) =
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        paramGrad f z.ofLp.1 z.ofLp.2 ξ) ∘ fun y ↦ WithLp.toLp 2 (y, θ) from rfl,
    hx.fderiv]
  simp [jointHessianMatrix_apply, jointBasisVec_inl, jointInlCLM_apply,
    EuclideanSpace.inner_single_right]

/-- Upper-right `d × m` block identification of `jointHessianMatrix`. -/
theorem jointHessianMatrix_inl_inr {d m : ℕ} {Ξ : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {ξ : Ξ}
    (hΘ : IsOpen Θ)
    (hf : ContDiffOn ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)))
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (i : Fin d) (j : Fin m) :
    jointHessianMatrix f x θ ξ (Sum.inl i) (Sum.inr j) = paramHessianXTheta f x θ ξ i j := by
  have hjoint := hasFDerivAt_paramGrad_eq_fstL_comp hΘ hf x hθ
  have hθ' : HasFDerivAt
      ((fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          paramGrad f z.ofLp.1 z.ofLp.2 ξ) ∘ fun θ' ↦ WithLp.toLp 2 (x, θ'))
      (((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).comp
        (fderiv ℝ
          (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            f z.ofLp.1 z.ofLp.2 ξ))
          (WithLp.toLp 2 (x, θ)))).comp (jointInrCLM d m)) θ :=
    hjoint.comp θ (hasFDerivAt_toLp_right x θ)
  rw [paramHessianXTheta_def, jacobianMatrix_apply,
    show (fun θ' ↦ paramGrad f x θ' ξ) =
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        paramGrad f z.ofLp.1 z.ofLp.2 ξ) ∘ fun θ' ↦ WithLp.toLp 2 (x, θ') from rfl,
    hθ'.fderiv]
  simp [jointHessianMatrix_apply, jointBasisVec_inl, jointBasisVec_inr, jointInrCLM_apply,
    EuclideanSpace.inner_single_right]

/-- Explicit joint Fréchet derivative of `z ↦ paramGrad f z.ofLp.1 z.ofLp.2 ξ` at `(x, θ)`. -/
theorem hasFDerivAt_paramGrad_joint {d m : ℕ} {Ξ : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {ξ : Ξ}
    (hΘ : IsOpen Θ)
    (hf : ContDiffOn ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)))
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    HasFDerivAt
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        paramGrad f z.ofLp.1 z.ofLp.2 ξ)
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ)).comp
          (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))) +
        ((euclideanCLM (paramHessianXTheta f x θ ξ)).comp
          (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)))))
      (WithLp.toLp 2 (x, θ)) := by
  have hjoint := hasFDerivAt_paramGrad_eq_fstL_comp hΘ hf x hθ
  have hx : Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ) =
      ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).comp
        (fderiv ℝ
          (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            f z.ofLp.1 z.ofLp.2 ξ))
          (WithLp.toLp 2 (x, θ)))).comp (jointInlCLM d m) := by
    rw [paramHessianXX_def, toEuclideanCLM_jacobianMatrix]
    exact (hjoint.comp x (hasFDerivAt_toLp_left x θ)).fderiv
  have hθ' : euclideanCLM (paramHessianXTheta f x θ ξ) =
      ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).comp
        (fderiv ℝ
          (gradient (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            f z.ofLp.1 z.ofLp.2 ξ))
          (WithLp.toLp 2 (x, θ)))).comp (jointInrCLM d m) := by
    rw [paramHessianXTheta_def, euclideanCLM_jacobianMatrix]
    exact (hjoint.comp θ (hasFDerivAt_toLp_right x θ)).fderiv
  convert hjoint using 1
  ext z i
  have hz : z = jointInlCLM d m z.ofLp.1 + jointInrCLM d m z.ofLp.2 := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    apply Prod.ext <;> simp [jointInlCLM_apply, jointInrCLM_apply]
  rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hx, hθ']
  conv_rhs => rw [hz, map_add]
  rfl

/-- Evaluation of the joint Fréchet derivative of `paramGrad` on `WithLp.toLp 2 (u, v)`. -/
theorem fderiv_paramGrad_joint_apply {d m : ℕ} {Ξ : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {ξ : Ξ}
    (hΘ : IsOpen Θ)
    (hf : ContDiffOn ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)))
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ)
    (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        paramGrad f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.toLp 2 (x, θ)) (WithLp.toLp 2 (u, v)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ) u +
        euclideanCLM (paramHessianXTheta f x θ ξ) v := by
  rw [(hasFDerivAt_paramGrad_joint hΘ hf x hθ).fderiv]
  rfl

section SubmatrixFrobeniusBounds

open scoped Matrix.Norms.Frobenius

/-- Combined squared Frobenius bound for the partial-Hessian differences `paramHessianXX` and
`paramHessianXTheta` in terms of `jointHessianMatrix`. -/
theorem frobenius_sq_paramHessian_sub_add_le_jointHessianMatrix {d m : ℕ} {Ξ : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {ξ : Ξ}
    (hΘ : IsOpen Θ)
    (hf : ContDiffOn ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)))
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    ‖paramHessianXX f x₁ θ₁ ξ - paramHessianXX f x₂ θ₂ ξ‖ ^ 2 +
        ‖paramHessianXTheta f x₁ θ₁ ξ - paramHessianXTheta f x₂ θ₂ ξ‖ ^ 2 ≤
      ‖jointHessianMatrix f x₁ θ₁ ξ - jointHessianMatrix f x₂ θ₂ ξ‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    Fintype.sum_sum_type]
  have htop :
      (∑ i : Fin d, ∑ k : Fin d,
          ((paramHessianXX f x₁ θ₁ ξ - paramHessianXX f x₂ θ₂ ξ) i k) ^ 2) +
        (∑ i : Fin d, ∑ j : Fin m,
          ((paramHessianXTheta f x₁ θ₁ ξ - paramHessianXTheta f x₂ θ₂ ξ) i j) ^ 2) =
      ∑ i : Fin d, ∑ b : Fin d ⊕ Fin m,
        ((jointHessianMatrix f x₁ θ₁ ξ - jointHessianMatrix f x₂ θ₂ ξ) (Sum.inl i) b) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.sub_apply, Matrix.sub_apply,
        jointHessianMatrix_inl_inl hΘ hf x₁ hθ₁ i k,
        jointHessianMatrix_inl_inl hΘ hf x₂ hθ₂ i k]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.sub_apply, Matrix.sub_apply,
        jointHessianMatrix_inl_inr hΘ hf x₁ hθ₁ i j,
        jointHessianMatrix_inl_inr hΘ hf x₂ hθ₂ i j]
  have hbot : 0 ≤ ∑ j : Fin m, ∑ b : Fin d ⊕ Fin m,
      ((jointHessianMatrix f x₁ θ₁ ξ - jointHessianMatrix f x₂ θ₂ ξ) (Sum.inr j) b) ^ 2 := by
    positivity
  linarith

theorem frobenius_paramHessianXX_sub_le_jointHessianMatrix {d m : ℕ} {Ξ : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {ξ : Ξ}
    (hΘ : IsOpen Θ)
    (hf : ContDiffOn ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)))
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    ‖paramHessianXX f x₁ θ₁ ξ - paramHessianXX f x₂ θ₂ ξ‖ ≤
      ‖jointHessianMatrix f x₁ θ₁ ξ - jointHessianMatrix f x₂ θ₂ ξ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := frobenius_sq_paramHessian_sub_add_le_jointHessianMatrix hΘ hf x₁ x₂ hθ₁ hθ₂
  have hnn : 0 ≤ ‖paramHessianXTheta f x₁ θ₁ ξ - paramHessianXTheta f x₂ θ₂ ξ‖ ^ 2 := sq_nonneg _
  linarith

theorem frobenius_paramHessianXTheta_sub_le_jointHessianMatrix {d m : ℕ} {Ξ : Type*}
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ} {ξ : Ξ}
    (hΘ : IsOpen Θ)
    (hf : ContDiffOn ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)))
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) :
    ‖paramHessianXTheta f x₁ θ₁ ξ - paramHessianXTheta f x₂ θ₂ ξ‖ ≤
      ‖jointHessianMatrix f x₁ θ₁ ξ - jointHessianMatrix f x₂ θ₂ ξ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := frobenius_sq_paramHessian_sub_add_le_jointHessianMatrix hΘ hf x₁ x₂ hθ₁ hθ₂
  have hnn : 0 ≤ ‖paramHessianXX f x₁ θ₁ ξ - paramHessianXX f x₂ θ₂ ξ‖ ^ 2 := sq_nonneg _
  linarith

end SubmatrixFrobeniusBounds

/-! ### 2. Parametric SGD Objective Regularity Assumption and Consequences -/

open scoped Matrix.Norms.Frobenius in
/-- Standing regularity, smoothness, and strong convexity predicate for parametric stochastic
optimization: `Θ ⊆ ℝ^m` is open, `0 ≤ M`, `0 < L`, `0 < μ`, each sample objective `(x, θ) ↦ f x θ ξ`
is `C^2` on `ℝ^d × Θ` with `M`-Lipschitz joint Hessian in Frobenius norm and jointly `L`-Lipschitz
`x`-gradient, `x ↦ f x θ ξ` is `μ`-strongly convex on `ℝ^d` for every `θ ∈ Θ` and `ξ : Ξ`, and
`ξ ↦ f x θ ξ` is measurable for every `x ∈ ℝ^d` and `θ ∈ Θ`. -/
def IsParametricSgdObj {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (M L μ : ℝ) : Prop :=
  IsOpen Θ ∧ 0 ≤ M ∧ 0 < L ∧ 0 < μ ∧
  (∀ ξ : Ξ, ContDiffOn ℝ 2
    (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
      f z.ofLp.1 z.ofLp.2 ξ) (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ))) ∧
  (∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ ξ : Ξ,
    ‖jointHessianMatrix f x₁ θ₁ ξ - jointHessianMatrix f x₂ θ₂ ξ‖ ≤
      M * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖) ∧
  (∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ ξ : Ξ,
    ‖paramGrad f x₁ θ₁ ξ - paramGrad f x₂ θ₂ ξ‖ ≤
      L * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖) ∧
  (∀ θ ∈ Θ, ∀ ξ : Ξ, StrongConvexOn Set.univ μ (fun x ↦ f x θ ξ)) ∧
  (∀ x : EuclideanSpace ℝ (Fin d), ∀ θ ∈ Θ, Measurable (fun ξ ↦ f x θ ξ))

open scoped Matrix.Norms.Frobenius in
theorem isParametricSgdObj_def {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (M L μ : ℝ) :
    IsParametricSgdObj Θ f M L μ =
      (IsOpen Θ ∧ 0 ≤ M ∧ 0 < L ∧ 0 < μ ∧
        (∀ ξ : Ξ, ContDiffOn ℝ 2
          (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            f z.ofLp.1 z.ofLp.2 ξ) (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ))) ∧
        (∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ ξ : Ξ,
          ‖jointHessianMatrix f x₁ θ₁ ξ - jointHessianMatrix f x₂ θ₂ ξ‖ ≤
            M * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖) ∧
        (∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ ξ : Ξ,
          ‖paramGrad f x₁ θ₁ ξ - paramGrad f x₂ θ₂ ξ‖ ≤
            L * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖) ∧
        (∀ θ ∈ Θ, ∀ ξ : Ξ, StrongConvexOn Set.univ μ (fun x ↦ f x θ ξ)) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ∀ θ ∈ Θ, Measurable (fun ξ ↦ f x θ ξ))) :=
  by rfl

open scoped Matrix.Norms.Frobenius in
@[grind =]
theorem isParametricSgdObj_iff {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {Θ : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
    {M L μ : ℝ} :
    IsParametricSgdObj Θ f M L μ ↔
      IsOpen Θ ∧ 0 ≤ M ∧ 0 < L ∧ 0 < μ ∧
        (∀ ξ : Ξ, ContDiffOn ℝ 2
          (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            f z.ofLp.1 z.ofLp.2 ξ) (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ))) ∧
        (∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ ξ : Ξ,
          ‖jointHessianMatrix f x₁ θ₁ ξ - jointHessianMatrix f x₂ θ₂ ξ‖ ≤
            M * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖) ∧
        (∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ ξ : Ξ,
          ‖paramGrad f x₁ θ₁ ξ - paramGrad f x₂ θ₂ ξ‖ ≤
            L * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖) ∧
        (∀ θ ∈ Θ, ∀ ξ : Ξ, StrongConvexOn Set.univ μ (fun x ↦ f x θ ξ)) ∧
        (∀ x : EuclideanSpace ℝ (Fin d), ∀ θ ∈ Θ, Measurable (fun ξ ↦ f x θ ξ)) :=
  Iff.rfl

/-- Augmented `(d + m) × (d + m)` block Jacobian matrix whose top `d` rows are
`(∇²_{xx} f, ∇²_{xθ} f)` and bottom `m` rows are `0`. -/
def augBlockJacobian {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    Matrix (Fin d ⊕ Fin m) (Fin d ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (paramHessianXX f x θ ξ) (paramHessianXTheta f x θ ξ) 0 0

theorem augBlockJacobian_def {d m : ℕ} {Ξ : Type*}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    augBlockJacobian f x θ ξ =
      Matrix.fromBlocks (paramHessianXX f x θ ξ) (paramHessianXTheta f x θ ξ) 0 0 :=
  by rfl

namespace IsParametricSgdObj

section ProjectionsAndRegularity

variable {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {Θ : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → Ξ → ℝ}
  {M L μ : ℝ}

theorem isOpen (h : IsParametricSgdObj Θ f M L μ) : IsOpen Θ := h.1
theorem M_nonneg (h : IsParametricSgdObj Θ f M L μ) : 0 ≤ M := h.2.1
theorem L_pos (h : IsParametricSgdObj Θ f M L μ) : 0 < L := h.2.2.1
theorem L_nonneg (h : IsParametricSgdObj Θ f M L μ) : 0 ≤ L := h.L_pos.le
theorem μ_pos (h : IsParametricSgdObj Θ f M L μ) : 0 < μ := h.2.2.2.1
theorem μ_nonneg (h : IsParametricSgdObj Θ f M L μ) : 0 ≤ μ := h.μ_pos.le

theorem contDiffOn (h : IsParametricSgdObj Θ f M L μ) (ξ : Ξ) :
    ContDiffOn ℝ 2
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ)) :=
  h.2.2.2.2.1 ξ

theorem contDiffOn_prod (h : IsParametricSgdObj Θ f M L μ) (ξ : Ξ) :
    ContDiffOn ℝ 2
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ f p.1 p.2 ξ)
      (Set.univ ×ˢ Θ) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).symm
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ f p.1 p.2 ξ) =
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        f z.ofLp.1 z.ofLp.2 ξ) ∘ e := rfl
  rw [heq]
  exact (h.contDiffOn ξ).comp e.contDiff.contDiffOn fun _ hp ↦ hp

open scoped Matrix.Norms.Frobenius in
theorem lipschitz_jointHessian (h : IsParametricSgdObj Θ f M L μ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (ξ : Ξ) :
    ‖jointHessianMatrix f x₁ θ₁ ξ - jointHessianMatrix f x₂ θ₂ ξ‖ ≤
      M * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖ :=
  h.2.2.2.2.2.1 x₁ x₂ θ₁ hθ₁ θ₂ hθ₂ ξ

theorem lipschitz_paramGrad (h : IsParametricSgdObj Θ f M L μ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (ξ : Ξ) :
    ‖paramGrad f x₁ θ₁ ξ - paramGrad f x₂ θ₂ ξ‖ ≤
      L * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖ :=
  h.2.2.2.2.2.2.1 x₁ x₂ θ₁ hθ₁ θ₂ hθ₂ ξ

theorem strongConvexOn (h : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    StrongConvexOn Set.univ μ (fun x ↦ f x θ ξ) :=
  h.2.2.2.2.2.2.2.1 θ hθ ξ

theorem measurable (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Measurable (fun ξ ↦ f x θ ξ) :=
  h.2.2.2.2.2.2.2.2 x θ hθ

theorem contDiff_x (h : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    ContDiff ℝ 2 (fun x ↦ f x θ ξ) := by
  rw [← contDiffOn_univ]
  have hinj : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (x, θ)) := by
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))).symm
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (x, θ)) =
        fun x ↦ e (x, θ) := rfl
    rw [heq]
    exact e.contDiff.comp (contDiff_id.prodMk contDiff_const)
  exact (h.contDiffOn ξ).comp hinj.contDiffOn fun _ _ ↦ ⟨trivial, hθ⟩

theorem differentiable_x (h : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    Differentiable ℝ (fun x ↦ f x θ ξ) :=
  (h.contDiff_x hθ ξ).differentiable (by norm_num)

theorem differentiable_paramGrad_x (h : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    Differentiable ℝ (fun x ↦ paramGrad f x θ ξ) :=
  ((h.contDiff_x hθ ξ).gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero

theorem hasGradientAt_x (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    HasGradientAt (fun y ↦ f y θ ξ) (paramGrad f x θ ξ) x :=
  (h.differentiable_x hθ ξ x).hasGradientAt

theorem hasLipschitzGrad (h : IsParametricSgdObj Θ f M L μ)
    {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    TauCeti.HasLipschitzGrad L (fun x ↦ f x θ ξ) (fun x ↦ paramGrad f x θ ξ) := by
  refine ⟨h.L_nonneg, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · exact (h.hasGradientAt_x x hθ ξ).hasFDerivAt
  · have hlip := h.lipschitz_paramGrad x₁ x₂ hθ hθ ξ
    have hnorm : ‖WithLp.toLp 2 (x₁ - x₂, θ - θ)‖ = ‖x₁ - x₂‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp
    rwa [hnorm] at hlip

open scoped Matrix.Norms.Frobenius in
theorem lipschitz_paramHessianXX (h : IsParametricSgdObj Θ f M L μ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (ξ : Ξ) :
    ‖paramHessianXX f x₁ θ₁ ξ - paramHessianXX f x₂ θ₂ ξ‖ ≤
      M * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖ :=
  (frobenius_paramHessianXX_sub_le_jointHessianMatrix h.isOpen (h.contDiffOn ξ) x₁ x₂ hθ₁ hθ₂).trans
    (h.lipschitz_jointHessian x₁ x₂ hθ₁ hθ₂ ξ)

open scoped Matrix.Norms.Frobenius in
theorem lipschitz_paramHessianXX_x (h : IsParametricSgdObj Θ f M L μ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)}
    (hθ : θ ∈ Θ) (ξ : Ξ) :
    ‖paramHessianXX f x₁ θ ξ - paramHessianXX f x₂ θ ξ‖ ≤ M * ‖x₁ - x₂‖ := by
  have hlip := h.lipschitz_paramHessianXX x₁ x₂ hθ hθ ξ
  have hnorm : ‖WithLp.toLp 2 (x₁ - x₂, θ - θ)‖ = ‖x₁ - x₂‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp
  rwa [hnorm] at hlip

open scoped Matrix.Norms.Frobenius in
theorem lipschitz_paramHessianXTheta (h : IsParametricSgdObj Θ f M L μ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ₁ θ₂ : EuclideanSpace ℝ (Fin m)}
    (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (ξ : Ξ) :
    ‖paramHessianXTheta f x₁ θ₁ ξ - paramHessianXTheta f x₂ θ₂ ξ‖ ≤
      M * ‖WithLp.toLp 2 (x₁ - x₂, θ₁ - θ₂)‖ :=
  (frobenius_paramHessianXTheta_sub_le_jointHessianMatrix
      h.isOpen (h.contDiffOn ξ) x₁ x₂ hθ₁ hθ₂).trans
    (h.lipschitz_jointHessian x₁ x₂ hθ₁ hθ₂ ξ)

open scoped Matrix.Norms.Frobenius in
theorem lipschitz_paramHessianXTheta_x (h : IsParametricSgdObj Θ f M L μ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)}
    (hθ : θ ∈ Θ) (ξ : Ξ) :
    ‖paramHessianXTheta f x₁ θ ξ - paramHessianXTheta f x₂ θ ξ‖ ≤ M * ‖x₁ - x₂‖ := by
  have hlip := h.lipschitz_paramHessianXTheta x₁ x₂ hθ hθ ξ
  have hnorm : ‖WithLp.toLp 2 (x₁ - x₂, θ - θ)‖ = ‖x₁ - x₂‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp
  rwa [hnorm] at hlip

/-- Symmetry of `paramHessianXX f x θ ξ` for `θ ∈ Θ`. -/
theorem isSymm_paramHessianXX (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    (paramHessianXX f x θ ξ).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, paramHessianXX_def, jacobianMatrix_apply, jacobianMatrix_apply]
  have hsymm : (fderiv ℝ (fun y ↦ gradient (fun w ↦ f w θ ξ) y) x).toLinearMap.IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (Eventually.of_forall fun y ↦ h.differentiable_x hθ ξ y)
      (h.differentiable_paramGrad_x hθ ξ x).hasFDerivAt
  have hij := hsymm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have h1 : ⟪(fderiv ℝ (fun y ↦ paramGrad f y θ ξ) x) (EuclideanSpace.single i 1),
      EuclideanSpace.single j 1⟫_ℝ =
      ((fderiv ℝ (fun y ↦ paramGrad f y θ ξ) x) (EuclideanSpace.single i 1)).ofLp j := by
    simpa using (EuclideanSpace.inner_single_right (𝕜 := ℝ) j (1 : ℝ)
      ((fderiv ℝ (fun y ↦ paramGrad f y θ ξ) x) (EuclideanSpace.single i 1)))
  have h2 : ⟪EuclideanSpace.single i 1,
      (fderiv ℝ (fun y ↦ paramGrad f y θ ξ) x) (EuclideanSpace.single j 1)⟫_ℝ =
      ((fderiv ℝ (fun y ↦ paramGrad f y θ ξ) x) (EuclideanSpace.single j 1)).ofLp i := by
    simpa using (EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1 : ℝ)
      ((fderiv ℝ (fun y ↦ paramGrad f y θ ξ) x) (EuclideanSpace.single j 1)))
  change ((fderiv ℝ (fun y ↦ paramGrad f y θ ξ) x) (EuclideanSpace.single i 1)).ofLp j =
    ((fderiv ℝ (fun y ↦ paramGrad f y θ ξ) x) (EuclideanSpace.single j 1)).ofLp i
  rw [← h1, ← h2]
  exact hij

/-- Symmetry of `jointHessianMatrix f x θ ξ` for `θ ∈ Θ`. -/
theorem isSymm_jointHessianMatrix (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    (jointHessianMatrix f x θ ξ).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, jointHessianMatrix_apply, jointHessianMatrix_apply]
  let F : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun z ↦ f z.ofLp.1 z.ofLp.2 ξ
  let z₀ := WithLp.toLp 2 (x, θ)
  have hmem : (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ) :
      Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))) ∈ 𝓝 z₀ :=
    (isOpen_preimage_univ_prod h.isOpen).mem_nhds ⟨trivial, hθ⟩
  have hdiff_ev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ F z := by
    filter_upwards [hmem] with z hz
    exact (contDiffAt_joint_of_contDiffOn h.isOpen (h.contDiffOn ξ) z.ofLp.1 hz.2).differentiableAt
      (by norm_num)
  have hg_diff : DifferentiableAt ℝ (gradient F) z₀ :=
    ((contDiffAt_joint_of_contDiffOn h.isOpen (h.contDiffOn ξ) x hθ).gradient_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm := TauCeti.isSymmetric_of_hasFDerivAt_gradient hdiff_ev hg_diff.hasFDerivAt
  have hab : ⟪fderiv ℝ (gradient F) z₀ (jointBasisVec a), jointBasisVec b⟫_ℝ =
      ⟪jointBasisVec a, fderiv ℝ (gradient F) z₀ (jointBasisVec b)⟫_ℝ :=
    hsymm (jointBasisVec a) (jointBasisVec b)
  change ⟪fderiv ℝ (gradient F) z₀ (jointBasisVec a), jointBasisVec b⟫_ℝ =
    ⟪fderiv ℝ (gradient F) z₀ (jointBasisVec b), jointBasisVec a⟫_ℝ
  rw [hab, real_inner_comm]

theorem norm_fderiv_paramGrad_joint_le (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    ‖fderiv ℝ
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        paramGrad f z.ofLp.1 z.ofLp.2 ξ)
      (WithLp.toLp 2 (x, θ))‖ ≤ L := by
  refine norm_fderiv_le_of_lip' ℝ h.L_nonneg ?_
  have hmem : (WithLp.ofLp ⁻¹' (Set.univ ×ˢ Θ) :
      Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)))) ∈
      𝓝 (WithLp.toLp 2 (x, θ)) :=
    (isOpen_preimage_univ_prod h.isOpen).mem_nhds ⟨trivial, hθ⟩
  filter_upwards [hmem] with z hz
  exact h.lipschitz_paramGrad z.ofLp.1 x hz.2 hθ ξ

theorem norm_toEuclideanCLM_paramHessianXX_le (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ)‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ h.L_nonneg fun u ↦ ?_
  have happ := fderiv_paramGrad_joint_apply h.isOpen (h.contDiffOn ξ) x hθ u 0
  simp only [map_zero, add_zero] at happ
  rw [← happ]
  calc
    ‖fderiv ℝ
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          paramGrad f z.ofLp.1 z.ofLp.2 ξ)
        (WithLp.toLp 2 (x, θ)) (WithLp.toLp 2 (u, 0))‖
        ≤ ‖fderiv ℝ
            (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
              paramGrad f z.ofLp.1 z.ofLp.2 ξ)
            (WithLp.toLp 2 (x, θ))‖ * ‖WithLp.toLp 2 (u, (0 : EuclideanSpace ℝ (Fin m)))‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ
          (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            paramGrad f z.ofLp.1 z.ofLp.2 ξ)
          (WithLp.toLp 2 (x, θ))‖ * ‖u‖ := by
          rw [← jointInlCLM_apply, norm_jointInlCLM_apply]
    _ ≤ L * ‖u‖ :=
          mul_le_mul_of_nonneg_right (h.norm_fderiv_paramGrad_joint_le x hθ ξ) (norm_nonneg u)

theorem norm_euclideanCLM_paramHessianXTheta_le (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    ‖euclideanCLM (paramHessianXTheta f x θ ξ)‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ h.L_nonneg fun v ↦ ?_
  have happ := fderiv_paramGrad_joint_apply h.isOpen (h.contDiffOn ξ) x hθ 0 v
  simp only [map_zero, zero_add] at happ
  rw [← happ]
  calc
    ‖fderiv ℝ
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          paramGrad f z.ofLp.1 z.ofLp.2 ξ)
        (WithLp.toLp 2 (x, θ)) (WithLp.toLp 2 (0, v))‖
        ≤ ‖fderiv ℝ
            (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
              paramGrad f z.ofLp.1 z.ofLp.2 ξ)
            (WithLp.toLp 2 (x, θ))‖ * ‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), v)‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ
          (fun z : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            paramGrad f z.ofLp.1 z.ofLp.2 ξ)
          (WithLp.toLp 2 (x, θ))‖ * ‖v‖ := by
          rw [← jointInrCLM_apply, norm_jointInrCLM_apply]
    _ ≤ L * ‖v‖ :=
          mul_le_mul_of_nonneg_right (h.norm_fderiv_paramGrad_joint_le x hθ ξ) (norm_nonneg v)

theorem l2_opNorm_paramHessianXTheta_le (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    @Norm.norm (Matrix (Fin d) (Fin m) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
      (paramHessianXTheta f x θ ξ) ≤ L :=
  (norm_euclideanCLM _).symm.trans_le (h.norm_euclideanCLM_paramHessianXTheta_le x hθ ξ)

open scoped Matrix.Norms.Frobenius in
theorem frobenius_paramHessianXTheta_le (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    ‖paramHessianXTheta f x θ ξ‖ ≤ Real.sqrt m * L := by
  calc
    ‖paramHessianXTheta f x θ ξ‖
        ≤ Real.sqrt (Fintype.card (Fin m) : ℝ) *
            @Norm.norm (Matrix (Fin d) (Fin m) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
              (paramHessianXTheta f x θ ξ) :=
          Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm _
    _ = Real.sqrt m *
          @Norm.norm (Matrix (Fin d) (Fin m) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm
            (paramHessianXTheta f x θ ξ) := by
          rw [Fintype.card_fin]
    _ ≤ Real.sqrt m * L :=
          mul_le_mul_of_nonneg_left (h.l2_opNorm_paramHessianXTheta_le x hθ ξ)
            (Real.sqrt_nonneg _)

theorem norm_toEuclideanCLM_augBlockJacobian_le (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (augBlockJacobian f x θ ξ)‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ h.L_nonneg fun w ↦ ?_
  let z := (jointEuclideanEquiv d m).symm w
  have heq_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (augBlockJacobian f x θ ξ) w‖ =
      ‖fderiv ℝ
        (fun z' : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          paramGrad f z'.ofLp.1 z'.ofLp.2 ξ)
        (WithLp.toLp 2 (x, θ)) z‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hz_split : z = WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) := rfl
    rw [hz_split, fderiv_paramGrad_joint_apply h.isOpen (h.contDiffOn ξ) x hθ,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq]
    have hbot : ∑ j : Fin m,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (augBlockJacobian f x θ ξ) w).ofLp (Sum.inr j)‖ ^ 2 =
        0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [augBlockJacobian_def, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type]
    rw [hbot, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    have hmul : (augBlockJacobian f x θ ξ *ᵥ w.ofLp) (Sum.inl i) =
        ∑ a₁ : Fin d, paramHessianXX f x θ ξ i a₁ * z.ofLp.1.ofLp a₁ +
          ∑ a₂ : Fin m, paramHessianXTheta f x θ ξ i a₂ * z.ofLp.2.ofLp a₂ := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      have hz1 : ∀ a₁ : Fin d, w.ofLp (Sum.inl a₁) = z.ofLp.1.ofLp a₁ := fun _ ↦ rfl
      have hz2 : ∀ a₂ : Fin m, w.ofLp (Sum.inr a₂) = z.ofLp.2.ofLp a₂ := fun _ ↦ rfl
      simp_rw [augBlockJacobian_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        hz1, hz2]
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (augBlockJacobian f x θ ξ) w).ofLp (Sum.inl i) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ) z.ofLp.1 +
        euclideanCLM (paramHessianXTheta f x θ ξ) z.ofLp.2).ofLp i
    rw [Matrix.ofLp_toEuclideanCLM, hmul, PiLp.add_apply, Matrix.ofLp_toEuclideanCLM,
      ofLp_euclideanCLM, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  rw [heq_norm]
  calc
    ‖fderiv ℝ
        (fun z' : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          paramGrad f z'.ofLp.1 z'.ofLp.2 ξ)
        (WithLp.toLp 2 (x, θ)) z‖
        ≤ ‖fderiv ℝ
            (fun z' : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
              paramGrad f z'.ofLp.1 z'.ofLp.2 ξ)
            (WithLp.toLp 2 (x, θ))‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ
          (fun z' : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
            paramGrad f z'.ofLp.1 z'.ofLp.2 ξ)
          (WithLp.toLp 2 (x, θ))‖ * ‖w‖ := by
          rw [(jointEuclideanEquiv d m).symm.norm_map w]
    _ ≤ L * ‖w‖ :=
          mul_le_mul_of_nonneg_right (h.norm_fderiv_paramGrad_joint_le x hθ ξ) (norm_nonneg w)

/-- Positive definiteness of `paramHessianXX` on vectors: for `θ ∈ Θ` and `u ∈ ℝ^d`,
`μ * ‖u‖ ^ 2 ≤ ⟪u, (paramHessianXX f x θ ξ).toEuclideanCLM u⟫_ℝ`. -/
theorem inner_toEuclideanCLM_paramHessianXX_ge (h : IsParametricSgdObj Θ f M L μ)
    (x u : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ) :
    μ * ‖u‖ ^ 2 ≤ ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ) u⟫_ℝ := by
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ paramGrad f y θ ξ
  have hcurve : HasDerivAt (fun t : ℝ ↦ g (x + t • u))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ) u) 0 := by
    have hfd : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ)) x := by
      rw [paramHessianXX_def, toEuclideanCLM_jacobianMatrix]
      exact (h.differentiable_paramGrad_x hθ ξ x).hasFDerivAt
    have hseg : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hfd0 : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ))
        (x + (0 : ℝ) • u) := by
      simpa using hfd
    exact hfd0.comp_hasDerivAt 0 hseg
  have hslope_lim : Tendsto (fun t : ℝ ↦ ⟪u, slope (fun s : ℝ ↦ g (x + s • u)) 0 t⟫_ℝ)
      (𝓝[>] 0) (𝓝 ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ) u⟫_ℝ) := by
    have ht : Tendsto (slope (fun s : ℝ ↦ g (x + s • u)) 0) (𝓝[>] 0)
        (𝓝 (Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ) u)) :=
      (hasDerivAt_iff_tendsto_slope.mp hcurve).mono_left
        (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ht.ne')
    exact (continuous_const.inner continuous_id).tendsto _ |>.comp ht
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      μ * ‖u‖ ^ 2 ≤ ⟪u, slope (fun s : ℝ ↦ g (x + s • u)) 0 t⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1 := (h.strongConvexOn hθ ξ).add_inner_add_half_le_of_hasFDerivAt
      (h.hasGradientAt_x x hθ ξ).hasFDerivAt (x + t • u)
    have h2 := (h.strongConvexOn hθ ξ).add_inner_add_half_le_of_hasFDerivAt
      (h.hasGradientAt_x (x + t • u) hθ ξ).hasFDerivAt x
    have hsub1 : (x + t • u) - x = t • u := add_sub_cancel_left x (t • u)
    have hsub2 : x - (x + t • u) = -(t • u) := by abel
    rw [hsub1] at h1
    rw [hsub2, inner_neg_right, norm_neg] at h2
    have h1' : f x θ ξ + ⟪g x, t • u⟫_ℝ + μ / 2 * ‖t • u‖ ^ 2 ≤ f (x + t • u) θ ξ := h1
    have h2' : f (x + t • u) θ ξ - ⟪g (x + t • u), t • u⟫_ℝ + μ / 2 * ‖t • u‖ ^ 2 ≤ f x θ ξ :=
      h2
    have hsum : μ * ‖t • u‖ ^ 2 ≤ ⟪g (x + t • u) - g x, t • u⟫_ℝ := by
      rw [inner_sub_left]
      linarith
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, real_inner_smul_right] at hsum
    have hdiv : t * (μ * ‖u‖ ^ 2) ≤ ⟪g (x + t • u) - g x, u⟫_ℝ :=
      le_of_mul_le_mul_right (by linarith) ht
    have hdiv2 : μ * ‖u‖ ^ 2 ≤ t⁻¹ * ⟪g (x + t • u) - g x, u⟫_ℝ :=
      (le_inv_mul_iff₀ ht).mpr hdiv
    rw [real_inner_comm] at hdiv2
    simpa [slope_def_module, real_inner_smul_right] using hdiv2
  exact ge_of_tendsto hslope_lim hev

open scoped Matrix.Norms.Frobenius in
/-- Positive definiteness of `paramHessianXX` in Frobenius inner product. -/
theorem frobenius_inner_paramHessianXX_mul_ge (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) (ξ : Ξ)
    (X : Matrix (Fin d) (Fin m) ℝ) :
    μ * ‖X‖ ^ 2 ≤ ⟪X, paramHessianXX f x θ ξ * X⟫_ℝ := by
  rw [frobenius_norm_sq_eq_sum, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm,
    Finset.mul_sum, Finset.sum_comm (f := fun i j ↦ X i j * (paramHessianXX f x θ ξ * X) i j)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let xj : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ X i j)
  have hvec := h.inner_toEuclideanCLM_paramHessianXX_ge x xj hθ ξ
  have hnorm : ‖xj‖ ^ 2 = ∑ i : Fin d, (X i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [xj, Real.norm_eq_abs, sq_abs]
  have hinner : ⟪xj, Matrix.toEuclideanCLM (𝕜 := ℝ) (paramHessianXX f x θ ξ) xj⟫_ℝ =
      ∑ i : Fin d, X i j * (paramHessianXX f x θ ξ * X) i j := by
    rw [Matrix.inner_toEuclideanCLM]
    simp [xj, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  rwa [hnorm, hinner] at hvec

theorem le_smooth (h : IsParametricSgdObj Θ f M L μ) (hd : 0 < d) (hΘ : Θ.Nonempty)
    [Nonempty Ξ] :
    μ ≤ L := by
  obtain ⟨θ, hθ⟩ := hΘ
  obtain ⟨ξ⟩ := ‹Nonempty Ξ›
  let i₀ : Fin d := ⟨0, hd⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single i₀ 1, fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i₀) h0
      simp at this⟩
  exact (h.strongConvexOn hθ ξ).le_of_hasLipschitzGrad (h.hasLipschitzGrad hθ ξ)

theorem one_le_condNum (h : IsParametricSgdObj Θ f M L μ) (hd : 0 < d) (hΘ : Θ.Nonempty)
    [Nonempty Ξ] :
    1 ≤ L / μ :=
  (one_le_div h.μ_pos).mpr (h.le_smooth hd hΘ)

/-- Sample measurability of `ξ ↦ paramGrad f x θ ξ` for every `x` and `θ ∈ Θ`. -/
theorem measurable_paramGrad (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Measurable (fun ξ ↦ paramGrad f x θ ξ) := by
  have hcoord : ∀ i : Fin d, Measurable (fun ξ ↦ (paramGrad f x θ ξ).ofLp i) := by
    intro i
    let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hlim : ∀ ξ : Ξ, Tendsto
        (fun n : ℕ ↦ ((n : ℝ) + 1) * (f (x + ((n : ℝ) + 1)⁻¹ • ei) θ ξ - f x θ ξ))
        atTop (𝓝 ((paramGrad f x θ ξ).ofLp i)) := by
      intro ξ
      have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • ei) θ ξ)
          ((paramGrad f x θ ξ).ofLp i) 0 := by
        have hseg : HasDerivAt (fun t : ℝ ↦ x + t • ei) ei 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
        have hfd0 : HasFDerivAt (fun y ↦ f y θ ξ) (toDual ℝ _ (paramGrad f x θ ξ))
            (x + (0 : ℝ) • ei) := by
          simpa using (h.hasGradientAt_x x hθ ξ).hasFDerivAt
        have hc := hfd0.comp_hasDerivAt 0 hseg
        change HasDerivAt (fun t : ℝ ↦ f (x + t • ei) θ ξ)
          ((toDual ℝ _ (paramGrad f x θ ξ)) ei) 0 at hc
        rwa [toDual_apply_apply, EuclideanSpace.inner_single_right, one_mul] at hc
      have hsl := hasDerivAt_iff_tendsto_slope.mp hderiv
      have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · exact tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        · exact ne_of_gt (inv_pos.mpr (by positivity))
      refine (hsl.comp hseq).congr fun n ↦ ?_
      simp [slope_def_field, mul_comm]
    refine measurable_of_tendsto_metrizable
      (fun n ↦ measurable_const.mul
        ((h.measurable (x + ((n : ℝ) + 1)⁻¹ • ei) hθ).sub (h.measurable x hθ)))
      (tendsto_pi_nhds.mpr hlim)
  have hpi : Measurable (fun ξ (i : Fin d) ↦ (paramGrad f x θ ξ).ofLp i) :=
    measurable_pi_iff.mpr hcoord
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hpi

/-- Sample measurability of `ξ ↦ paramHessianXX f x θ ξ` for every `x` and `θ ∈ Θ`. -/
theorem measurable_paramHessianXX (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Measurable (fun ξ ↦ paramHessianXX f x θ ξ) := by
  refine Measurable.of_eval_matrix _ fun i k ↦ ?_
  let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  have hlim : ∀ ξ : Ξ, Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) *
        ((paramGrad f (x + ((n : ℝ) + 1)⁻¹ • ek) θ ξ).ofLp i -
          (paramGrad f x θ ξ).ofLp i))
      atTop (𝓝 (paramHessianXX f x θ ξ i k)) := by
    intro ξ
    have hderiv : HasDerivAt (fun t : ℝ ↦ (paramGrad f (x + t • ek) θ ξ).ofLp i)
        (paramHessianXX f x θ ξ i k) 0 := by
      have hseg : HasDerivAt (fun t : ℝ ↦ x + t • ek) ek 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ek).const_add x
      have hseg' : HasDerivAt (fun t : ℝ ↦ x + t • ek) ek 0 := hseg
      have hcomp : HasFDerivAt (fun y ↦ (paramGrad f y θ ξ).ofLp i)
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).comp
            (fderiv ℝ (fun y ↦ paramGrad f y θ ξ) x)) (x + (0 : ℝ) • ek) := by
        rw [zero_smul, add_zero]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt).comp x
          (h.differentiable_paramGrad_x hθ ξ x).hasFDerivAt
      have hc := hcomp.comp_hasDerivAt 0 hseg'
      rw [paramHessianXX_def, jacobianMatrix_apply]
      exact hc
    have hsl := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      · exact ne_of_gt (inv_pos.mpr (by positivity))
    refine (hsl.comp hseq).congr fun n ↦ ?_
    simp [slope_def_field, mul_comm]
  exact measurable_of_tendsto_metrizable
    (fun n ↦ measurable_const.mul
      (((EuclideanSpace.proj i).continuous.measurable.comp
          (h.measurable_paramGrad (x + ((n : ℝ) + 1)⁻¹ • ek) hθ)).sub
        ((EuclideanSpace.proj i).continuous.measurable.comp (h.measurable_paramGrad x hθ))))
    (tendsto_pi_nhds.mpr hlim)

/-- Sample measurability of `ξ ↦ paramHessianXTheta f x θ ξ` for every `x` and `θ ∈ Θ`. -/
theorem measurable_paramHessianXTheta (h : IsParametricSgdObj Θ f M L μ)
    (x : EuclideanSpace ℝ (Fin d)) {θ : EuclideanSpace ℝ (Fin m)} (hθ : θ ∈ Θ) :
    Measurable (fun ξ ↦ paramHessianXTheta f x θ ξ) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  let ej : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j 1
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp h.isOpen θ hθ
  obtain ⟨N, hN⟩ := exists_nat_gt r⁻¹
  have hmem_step : ∀ n : ℕ, θ + ((n + N : ℝ) + 1)⁻¹ • ej ∈ Θ := by
    intro n
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one,
      mul_one, Real.norm_of_nonneg (by positivity)]
    have hlt : r⁻¹ < (n + N : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) + N := le_add_of_nonneg_left (Nat.cast_nonneg n)
      linarith
    exact inv_lt_of_inv_lt₀ hr_pos hlt
  have hlim : ∀ ξ : Ξ, Tendsto
      (fun n : ℕ ↦ ((n + N : ℝ) + 1) *
        ((paramGrad f x (θ + ((n + N : ℝ) + 1)⁻¹ • ej) ξ).ofLp i -
          (paramGrad f x θ ξ).ofLp i))
      atTop (𝓝 (paramHessianXTheta f x θ ξ i j)) := by
    intro ξ
    have hdiff_θ : DifferentiableAt ℝ (fun θ' ↦ paramGrad f x θ' ξ) θ := by
      have hcomp := (hasFDerivAt_paramGrad_joint h.isOpen (h.contDiffOn ξ) x hθ).comp θ
        (hasFDerivAt_toLp_right x θ)
      exact hcomp.differentiableAt
    have hderiv : HasDerivAt (fun t : ℝ ↦ (paramGrad f x (θ + t • ej) ξ).ofLp i)
        (paramHessianXTheta f x θ ξ i j) 0 := by
      have hseg : HasDerivAt (fun t : ℝ ↦ θ + t • ej) ej 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add θ
      have hcomp : HasFDerivAt (fun θ' ↦ (paramGrad f x θ' ξ).ofLp i)
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).comp
            (fderiv ℝ (fun θ' ↦ paramGrad f x θ' ξ) θ)) (θ + (0 : ℝ) • ej) := by
        rw [zero_smul, add_zero]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt).comp θ
          hdiff_θ.hasFDerivAt
      have hc := hcomp.comp_hasDerivAt 0 hseg
      rw [paramHessianXTheta_def, jacobianMatrix_apply]
      exact hc
    have hsl := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hseq : Tendsto (fun n : ℕ ↦ ((n + N : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · exact tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
      · exact ne_of_gt (inv_pos.mpr (by positivity))
    refine (hsl.comp hseq).congr fun n ↦ ?_
    simp [slope_def_field, mul_comm]
  exact measurable_of_tendsto_metrizable
    (fun n ↦ measurable_const.mul
      (((EuclideanSpace.proj i).continuous.measurable.comp
          (h.measurable_paramGrad x (hmem_step n))).sub
        ((EuclideanSpace.proj i).continuous.measurable.comp (h.measurable_paramGrad x hθ))))
    (tendsto_pi_nhds.mpr hlim)

end ProjectionsAndRegularity

end IsParametricSgdObj

end Papers.arxiv_2405_15894
