module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chendi Qu, Jianping He, Xiaoming Duan,
   "3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems", arXiv:2409.10884,
   https://arxiv.org/abs/2409.10884. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10884.BilevelCalculus

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Second-Order Bilevel Calculus and Lemma 6

Formalizes under standard Lean axioms the second-order optimality analysis of bilevel inverse
optimal control (BLO-IOC) for `arXiv:2409.10884`:
- Fréchet Hessian `bilevelObjectiveHessian`, symmetry, and exact Fréchet differentiability of the
  bilevel hypergradient `bilevelGrad`;
- Euler homogeneity identity $\nabla^2 \mathcal{S}(\theta)\,\theta = -\nabla \mathcal{S}(\theta)$
  and universal disproof of $\nabla^2 \mathcal{S}(\theta^*) \succ 0$ at stationary points;
- Repaired second-order necessary PSD condition at interior local minima, zero-residual
  Gauss–Newton Hessian formula, and transverse strict positivity on $\theta_1^\perp$ under
  $\dim \ker \tilde{\Phi} = 1$.

## Source correspondence (`main.tex`)

- Lemma 6 (`\label{lem-blo-opt}`, `\eqref{blo-opt-con1}`, `\eqref{blo-opt-con2}`, Appendix F):
  `bilevelObjectiveHessian`, `hasFDerivAt_bilevelGrad`, `inner_bilevelObjectiveHessian_comm`,
  `bilevelObjectiveHessian_self_eq_neg_grad`,
  `bilevelObjectiveHessian_self_eq_zero_of_grad_eq_zero`,
  `not_posDef_bilevelObjectiveHessian_at_stationary`,
  `isLocalMin_implies_grad_eq_zero_and_hessian_nonneg`, `bilevelObjectiveHessian_at_zeroResidual`,
  `bilevelObjectiveHessian_transverse_pos_of_identifiable`.

## Formalization Notes

Lemma 6 (`\eqref{blo-opt-con2}`, `main.tex:816`) and Appendix G (`main.tex:1326`) assert
$\nabla^2 \mathcal{S}(\theta^*) \succ 0$ and $P(\theta_1)^T P(\theta_1) \succ 0$. Degree-0 positive
homogeneity of $\mathcal{S}$ gives $\nabla^2 \mathcal{S}(\theta^*)\,\theta^* = 0$ with
$\theta^* \neq 0$ whenever $p > 0$ or $m > 0$ (`not_posDef_bilevelObjectiveHessian_at_stationary`).
The sharp condition is $\nabla^2 \mathcal{S}(\theta^*) \succeq 0$
(`isLocalMin_implies_grad_eq_zero_and_hessian_nonneg`) with strict positivity on $\theta_1^\perp$
under $\dim \ker \tilde{\Phi} = 1$ (`bilevelObjectiveHessian_transverse_pos_of_identifiable`).
-/

public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2409_10884

/-! ### 1. Second-Order Bilevel Calculus and Lemma 6 -/

private lemma simplifiedPhiMatrix_sub_zero_mulVec {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : Fin N × Fin m → ℝ)
    (δ : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ) :
    (simplifiedPhiMatrix K_p K_f z_ini u - simplifiedPhiMatrix K_p K_f z_ini 0) *ᵥ δ =
      bilevelHessianMat K_f (WithLp.toLp 2 δ) *ᵥ u := by
  rw [Matrix.sub_mulVec, simplifiedPhiMatrix_mulVec, simplifiedPhiMatrix_mulVec,
    simplifiedResidual_def, simplifiedResidual_def, Matrix.mulVec_zero, zero_add,
    add_sub_cancel_right, bilevelHessianMat_def]

private lemma simplifiedPhiMatrix_sub_zero_add {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u₁ u₂ : Fin N × Fin m → ℝ) :
    simplifiedPhiMatrix K_p K_f z_ini (u₁ + u₂) - simplifiedPhiMatrix K_p K_f z_ini 0 =
      (simplifiedPhiMatrix K_p K_f z_ini u₁ - simplifiedPhiMatrix K_p K_f z_ini 0) +
        (simplifiedPhiMatrix K_p K_f z_ini u₂ - simplifiedPhiMatrix K_p K_f z_ini 0) := by
  ext r c
  have h := congrFun (by
    rw [Matrix.add_mulVec, simplifiedPhiMatrix_sub_zero_mulVec,
      simplifiedPhiMatrix_sub_zero_mulVec, simplifiedPhiMatrix_sub_zero_mulVec,
      Matrix.mulVec_add] :
      (simplifiedPhiMatrix K_p K_f z_ini (u₁ + u₂) - simplifiedPhiMatrix K_p K_f z_ini 0) *ᵥ
          Pi.single c (1 : ℝ) =
        ((simplifiedPhiMatrix K_p K_f z_ini u₁ - simplifiedPhiMatrix K_p K_f z_ini 0) +
          (simplifiedPhiMatrix K_p K_f z_ini u₂ - simplifiedPhiMatrix K_p K_f z_ini 0)) *ᵥ
          Pi.single c (1 : ℝ)) r
  simpa [Matrix.mulVec_single_one] using h

private lemma simplifiedPhiMatrix_sub_zero_smul {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (a : ℝ) (u : Fin N × Fin m → ℝ) :
    simplifiedPhiMatrix K_p K_f z_ini (a • u) - simplifiedPhiMatrix K_p K_f z_ini 0 =
      a • (simplifiedPhiMatrix K_p K_f z_ini u - simplifiedPhiMatrix K_p K_f z_ini 0) := by
  ext r c
  have h := congrFun (by
    rw [Matrix.smul_mulVec, simplifiedPhiMatrix_sub_zero_mulVec,
      simplifiedPhiMatrix_sub_zero_mulVec, Matrix.mulVec_smul] :
      (simplifiedPhiMatrix K_p K_f z_ini (a • u) - simplifiedPhiMatrix K_p K_f z_ini 0) *ᵥ
          Pi.single c (1 : ℝ) =
        (a • (simplifiedPhiMatrix K_p K_f z_ini u - simplifiedPhiMatrix K_p K_f z_ini 0)) *ᵥ
          Pi.single c (1 : ℝ)) r
  simpa [Matrix.mulVec_single_one] using h

private lemma innerOptJacobian_adjoint_apply {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (v : EuclideanSpace ℝ (Fin N × Fin m)) :
    (innerOptJacobian K_p K_f z_ini θ).adjoint v =
      -WithLp.toLp 2
        ((simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp)ᵀ *ᵥ
          ((bilevelHessianMat K_f θ)⁻¹ *ᵥ v.ofLp)) := by
  refine ext_inner_left ℝ fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, innerOptJacobian_apply_eq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  let Φθ := simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp
  let Hinv := (bilevelHessianMat K_f θ)⁻¹
  change dotProduct v.ofLp (-(Hinv *ᵥ (Φθ *ᵥ η.ofLp))) =
    dotProduct (-(Φθᵀ *ᵥ (Hinv *ᵥ v.ofLp))) η.ofLp
  have hH : Hinvᵀ = Hinv := (isSymm_inv_bilevelHessianMat K_f θ).eq
  rw [dotProduct_neg, neg_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH]

/-- Exact Fréchet Hessian continuous linear operator $\nabla^2 \mathcal{S}(\theta)$ of the bilevel
imitation-learning objective `bilevelObjective` at $\theta$. -/
noncomputable def bilevelObjectiveHessian {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) →L[ℝ]
      EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δ ↦
        let uθ := innerOptInput K_p K_f z_ini θ
        let wθ : Fin N × Fin m → ℝ :=
          (bilevelHessianMat K_f θ)⁻¹ *ᵥ (u_tilde - uθ.ofLp)
        let Jδ := innerOptJacobian K_p K_f z_ini θ δ
        let Φθ := simplifiedPhiMatrix K_p K_f z_ini uθ.ofLp
        WithLp.toLp 2 ((2 : ℝ) •
          ((simplifiedPhiMatrix K_p K_f z_ini Jδ.ofLp -
              simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ *ᵥ wθ -
            Φθᵀ *ᵥ ((bilevelHessianMat K_f θ)⁻¹ *ᵥ
              (bilevelHessianMat K_f δ *ᵥ wθ)))) +
          (2 : ℝ) • ((innerOptJacobian K_p K_f z_ini θ).adjoint Jδ)
      map_add' := fun δ₁ δ₂ ↦ by
        simp only [map_add, WithLp.ofLp_add]
        rw [simplifiedPhiMatrix_sub_zero_add K_p K_f z_ini _ _, Matrix.transpose_add,
          Matrix.add_mulVec, bilevelHessianMat_add, Matrix.add_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_add]
        ext idx
        simp only [PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      map_smul' := fun a δ ↦ by
        simp only [map_smul, WithLp.ofLp_smul, RingHom.id_apply]
        rw [simplifiedPhiMatrix_sub_zero_smul K_p K_f z_ini a _, Matrix.transpose_smul,
          Matrix.smul_mulVec, bilevelHessianMat_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_smul]
        ext idx
        simp only [PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring }

/-- Applied definitional unfolding of `bilevelObjectiveHessian`. -/
theorem bilevelObjectiveHessian_apply_eq {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bilevelObjectiveHessian K_p K_f z_ini u_tilde θ δ =
      WithLp.toLp 2 ((2 : ℝ) •
        ((simplifiedPhiMatrix K_p K_f z_ini (innerOptJacobian K_p K_f z_ini θ δ).ofLp -
            simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ *ᵥ
          ((bilevelHessianMat K_f θ)⁻¹ *ᵥ (u_tilde - (innerOptInput K_p K_f z_ini θ).ofLp)) -
          (simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp)ᵀ *ᵥ
            ((bilevelHessianMat K_f θ)⁻¹ *ᵥ
              (bilevelHessianMat K_f δ *ᵥ
                ((bilevelHessianMat K_f θ)⁻¹ *ᵥ
                  (u_tilde - (innerOptInput K_p K_f z_ini θ).ofLp)))))) +
        (2 : ℝ) • ((innerOptJacobian K_p K_f z_ini θ).adjoint
          (innerOptJacobian K_p K_f z_ini θ δ)) := by rfl

/-- Symmetric bilinear expansion of `⟪η, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ δ⟫_ℝ`. -/
theorem inner_bilevelObjectiveHessian_eq {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ η δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    ⟪η, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ δ⟫_ℝ =
      2 * ⟪innerOptJacobian K_p K_f z_ini θ δ,
            (bilevelHessianMat K_f η).toEuclideanLin
              (((bilevelHessianMat K_f θ)⁻¹).toEuclideanLin
                (WithLp.toLp 2 u_tilde - innerOptInput K_p K_f z_ini θ))⟫_ℝ +
        2 * ⟪innerOptJacobian K_p K_f z_ini θ η,
              (bilevelHessianMat K_f δ).toEuclideanLin
                (((bilevelHessianMat K_f θ)⁻¹).toEuclideanLin
                  (WithLp.toLp 2 u_tilde - innerOptInput K_p K_f z_ini θ))⟫_ℝ +
        2 * ⟪innerOptJacobian K_p K_f z_ini θ η, innerOptJacobian K_p K_f z_ini θ δ⟫_ℝ := by
  let uθ := innerOptInput K_p K_f z_ini θ
  let Hinv := (bilevelHessianMat K_f θ)⁻¹
  let wθ : Fin N × Fin m → ℝ := Hinv *ᵥ (u_tilde - uθ.ofLp)
  let Φθ := simplifiedPhiMatrix K_p K_f z_ini uθ.ofLp
  let Jδ := innerOptJacobian K_p K_f z_ini θ δ
  let Jη := innerOptJacobian K_p K_f z_ini θ η
  rw [bilevelObjectiveHessian_apply_eq, inner_add_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  have h1 : ⟪η, WithLp.toLp 2 ((2 : ℝ) •
      ((simplifiedPhiMatrix K_p K_f z_ini Jδ.ofLp - simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ *ᵥ wθ -
        Φθᵀ *ᵥ (Hinv *ᵥ (bilevelHessianMat K_f δ *ᵥ wθ))))⟫_ℝ =
      2 * ⟪Jδ, (bilevelHessianMat K_f η).toEuclideanLin (WithLp.toLp 2 wθ)⟫_ℝ +
        2 * ⟪Jη, (bilevelHessianMat K_f δ).toEuclideanLin (WithLp.toLp 2 wθ)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial, star_trivial]
    change dotProduct ((2 : ℝ) •
        ((simplifiedPhiMatrix K_p K_f z_ini Jδ.ofLp - simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ *ᵥ wθ -
          Φθᵀ *ᵥ (Hinv *ᵥ (bilevelHessianMat K_f δ *ᵥ wθ)))) η.ofLp =
      2 * dotProduct (bilevelHessianMat K_f η *ᵥ wθ) Jδ.ofLp +
        2 * dotProduct (bilevelHessianMat K_f δ *ᵥ wθ) Jη.ofLp
    rw [smul_dotProduct, smul_eq_mul, sub_dotProduct]
    have ha : dotProduct
        ((simplifiedPhiMatrix K_p K_f z_ini Jδ.ofLp - simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ *ᵥ wθ)
        η.ofLp = dotProduct (bilevelHessianMat K_f η *ᵥ wθ) Jδ.ofLp := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        simplifiedPhiMatrix_sub_zero_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, (isSymm_bilevelHessianMat K_f η).eq]
    have hb : dotProduct (Φθᵀ *ᵥ (Hinv *ᵥ (bilevelHessianMat K_f δ *ᵥ wθ))) η.ofLp =
        -dotProduct (bilevelHessianMat K_f δ *ᵥ wθ) Jη.ofLp := by
      have hJη : Jη.ofLp = -(Hinv *ᵥ (Φθ *ᵥ η.ofLp)) := by
        ext q; exact innerOptJacobian_apply K_p K_f z_ini θ η q
      have hH : Hinvᵀ = Hinv := (isSymm_inv_bilevelHessianMat K_f θ).eq
      rw [hJη, dotProduct_neg, neg_neg, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      conv_lhs => rw [← hH]
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    rw [ha, hb]; ring
  have hw : (((bilevelHessianMat K_f θ)⁻¹).toEuclideanLin
      (WithLp.toLp 2 u_tilde - innerOptInput K_p K_f z_ini θ)) = WithLp.toLp 2 wθ := by ext q; rfl
  rw [hw]; exact congrArg (· + 2 * ⟪Jη, Jδ⟫_ℝ) h1

/-- Symmetry of `bilevelObjectiveHessian` as a bilinear form on Euclidean parameter space. -/
theorem inner_bilevelObjectiveHessian_comm {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ η δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    ⟪η, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ δ⟫_ℝ =
      ⟪δ, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ η⟫_ℝ := by
  rw [inner_bilevelObjectiveHessian_eq, inner_bilevelObjectiveHessian_eq,
    real_inner_comm (innerOptJacobian K_p K_f z_ini θ η)]; ring

private lemma hasFDerivAt_inv_bilevelHessianCLM {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    HasFDerivAt
      (fun η ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (bilevelHessianMat K_f η)⁻¹)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun δ ↦
            -(Matrix.toEuclideanCLM (𝕜 := ℝ) (bilevelHessianMat K_f θ)⁻¹).comp
              ((Matrix.toEuclideanCLM (𝕜 := ℝ) (bilevelHessianMat K_f δ)).comp
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (bilevelHessianMat K_f θ)⁻¹))
           map_add' := fun δ₁ δ₂ ↦ by
            ext v q
            simp only [FunLike.coe_add, FunLike.coe_neg, ContinuousLinearMap.comp_apply,
              Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply]
            let Hinv := (bilevelHessianMat K_f θ)⁻¹
            change -(Hinv *ᵥ (bilevelHessianMat K_f (δ₁ + δ₂) *ᵥ (Hinv *ᵥ v.ofLp))) q =
              -(Hinv *ᵥ (bilevelHessianMat K_f δ₁ *ᵥ (Hinv *ᵥ v.ofLp))) q +
              -(Hinv *ᵥ (bilevelHessianMat K_f δ₂ *ᵥ (Hinv *ᵥ v.ofLp))) q
            rw [bilevelHessianMat_add, Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply]; ring
           map_smul' := fun a δ ↦ by
            ext v q
            simp only [FunLike.coe_smul, FunLike.coe_neg, ContinuousLinearMap.comp_apply,
              Pi.smul_apply, Pi.neg_apply, PiLp.smul_apply, PiLp.neg_apply, RingHom.id_apply,
              smul_eq_mul]
            let Hinv := (bilevelHessianMat K_f θ)⁻¹
            change -(Hinv *ᵥ (bilevelHessianMat K_f (a • δ) *ᵥ (Hinv *ᵥ v.ofLp))) q =
              a * -(Hinv *ᵥ (bilevelHessianMat K_f δ *ᵥ (Hinv *ᵥ v.ofLp))) q
            rw [bilevelHessianMat_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply,
              smul_eq_mul]; ring } :
          EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) →ₗ[ℝ]
            (EuclideanSpace ℝ (Fin N × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin m))))
      θ := by
  let Hclm : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) →L[ℝ]
      (EuclideanSpace ℝ (Fin N × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin m)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun η ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (bilevelHessianMat K_f η)
        map_add' := fun η₁ η₂ ↦ by
          ext v q; change (bilevelHessianMat K_f (η₁ + η₂) *ᵥ v.ofLp) q = _
          rw [bilevelHessianMat_add, Matrix.add_mulVec]; rfl
        map_smul' := fun a η ↦ by
          ext v q; change (bilevelHessianMat K_f (a • η) *ᵥ v.ofLp) q = _
          rw [bilevelHessianMat_smul, Matrix.smul_mulVec]; rfl }
  have hunit : ∀ η ∈ posDefParamCone p m, IsUnit (Hclm η) ∧ Ring.inverse (Hclm η) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (bilevelHessianMat K_f η)⁻¹ := fun η hη ↦ by
    let u : (EuclideanSpace ℝ (Fin N × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin m))ˣ :=
      { val := Hclm η
        inv := Matrix.toEuclideanCLM (𝕜 := ℝ) (bilevelHessianMat K_f η)⁻¹
        val_inv := by
          ext v q; change (bilevelHessianMat K_f η *ᵥ ((bilevelHessianMat K_f η)⁻¹ *ᵥ v.ofLp)) q = _
          rw [Matrix.mulVec_mulVec, mul_inv_bilevelHessianMat K_f hη, Matrix.one_mulVec]; rfl
        inv_val := by
          ext v q; change ((bilevelHessianMat K_f η)⁻¹ *ᵥ (bilevelHessianMat K_f η *ᵥ v.ofLp)) q = _
          rw [Matrix.mulVec_mulVec, inv_mul_bilevelHessianMat K_f hη, Matrix.one_mulVec]; rfl }
    exact ⟨⟨u, rfl⟩, Ring.inverse_unit u⟩
  obtain ⟨⟨uθ, huθ⟩, _⟩ := hunit θ hθ
  have hinv_uθ : (↑uθ⁻¹ : EuclideanSpace ℝ (Fin N × Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin N × Fin m)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (bilevelHessianMat K_f θ)⁻¹ := by
    rw [← Ring.inverse_unit uθ, huθ, (hunit θ hθ).2]
  have hring : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ
        (EuclideanSpace ℝ (Fin N × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin m))
        ↑uθ⁻¹ ↑uθ⁻¹)) (Hclm θ) := by
    simpa only [huθ] using hasFDerivAt_ringInverse (𝕜 := ℝ) uθ
  have hev : (fun η ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (bilevelHessianMat K_f η)⁻¹) =ᶠ[𝓝 θ]
      (fun η ↦ Ring.inverse (Hclm η)) := by
    filter_upwards [(isOpen_posDefParamCone p m).mem_nhds hθ] with η hη
    exact (hunit η hη).2.symm
  refine ((hring.comp θ (Hclm.hasFDerivAt (x := θ))).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext δ v q
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_neg, Pi.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, hinv_uθ]; rfl

/-- Exact second-order Fréchet differentiability of the bilevel hypergradient `bilevelGrad` at
every point $\theta \in \mathrm{posDefParamCone}$:
$D(\nabla \mathcal{S})(\theta) = \nabla^2 \mathcal{S}(\theta)$. -/
theorem hasFDerivAt_bilevelGrad {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    HasFDerivAt (bilevelGrad K_p K_f z_ini u_tilde)
      (bilevelObjectiveHessian K_p K_f z_ini u_tilde θ) θ := by
  let E := EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)
  let U := EuclideanSpace ℝ (Fin N × Fin m)
  let Φclm : (Fin N × Fin m → ℝ) → (U →L[ℝ] E) := fun v ↦
    LinearMap.toContinuousLinearMap (simplifiedPhiMatrix K_p K_f z_ini v)ᵀ.toEuclideanLin
  let Φlin : U →L[ℝ] (U →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun v ↦ LinearMap.toContinuousLinearMap
            (simplifiedPhiMatrix K_p K_f z_ini v.ofLp -
              simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ.toEuclideanLin
         map_add' := fun v₁ v₂ ↦ by
          ext w idx
          change ((simplifiedPhiMatrix K_p K_f z_ini (v₁.ofLp + v₂.ofLp) -
            simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ *ᵥ w.ofLp) idx = _
          rw [simplifiedPhiMatrix_sub_zero_add, Matrix.transpose_add, Matrix.add_mulVec]; rfl
         map_smul' := fun a v ↦ by
          ext w idx
          change ((simplifiedPhiMatrix K_p K_f z_ini (a • v.ofLp) -
            simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ *ᵥ w.ofLp) idx = _
          rw [simplifiedPhiMatrix_sub_zero_smul, Matrix.transpose_smul, Matrix.smul_mulVec]; rfl } :
        U →ₗ[ℝ] (U →L[ℝ] E))
  have hΦ_eq : ∀ η : E,
      Φclm (innerOptInput K_p K_f z_ini η).ofLp = Φclm 0 + Φlin (innerOptInput K_p K_f z_ini η) :=
    fun η ↦ by
      ext w idx
      change ((simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini η).ofLp)ᵀ *ᵥ w.ofLp)
          idx = ((simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ *ᵥ w.ofLp) idx +
          ((simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini η).ofLp -
            simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ *ᵥ w.ofLp) idx
      rw [Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply]; ring
  have hΦ_fd : HasFDerivAt (fun η ↦ Φclm (innerOptInput K_p K_f z_ini η).ofLp)
      (Φlin.comp (innerOptJacobian K_p K_f z_ini θ)) θ := by
    have h := (hasFDerivAt_const (Φclm 0) θ).add
      (Φlin.hasFDerivAt.comp θ (hasFDerivAt_innerOptInput K_p K_f z_ini hθ))
    rw [zero_add] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hΦ_eq)
  have hw_fd := (hasFDerivAt_inv_bilevelHessianCLM K_f hθ).clm_apply
    ((hasFDerivAt_innerOptInput K_p K_f z_ini hθ).const_sub (WithLp.toLp 2 u_tilde))
  have hg_eq : bilevelGrad K_p K_f z_ini u_tilde = fun η ↦
      (2 : ℝ) • ((Φclm (innerOptInput K_p K_f z_ini η).ofLp)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (bilevelHessianMat K_f η)⁻¹)
          (WithLp.toLp 2 u_tilde - innerOptInput K_p K_f z_ini η))) := by
    ext η idx; rw [bilevelGrad_apply]; rfl
  rw [hg_eq]
  refine ((hΦ_fd.clm_apply hw_fd).const_smul (2 : ℝ)).congr_fderiv ?_
  ext δ idx
  rw [bilevelObjectiveHessian_apply_eq, innerOptJacobian_adjoint_apply]
  simp only [FunLike.coe_smul, FunLike.coe_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, FunLike.coe_neg, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Φlin, Φclm]
  let Hinv := (bilevelHessianMat K_f θ)⁻¹
  let uθ := innerOptInput K_p K_f z_ini θ
  let Jδ := innerOptJacobian K_p K_f z_ini θ δ
  change 2 * (((simplifiedPhiMatrix K_p K_f z_ini uθ.ofLp)ᵀ *ᵥ
      (Hinv *ᵥ (-Jδ.ofLp) - Hinv *ᵥ (bilevelHessianMat K_f δ *ᵥ (Hinv *ᵥ (u_tilde - uθ.ofLp)))))
        idx +
    ((simplifiedPhiMatrix K_p K_f z_ini Jδ.ofLp - simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ *ᵥ
      (Hinv *ᵥ (u_tilde - uθ.ofLp))) idx) = _
  rw [Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_neg]
  simp only [Pi.sub_apply, Pi.neg_apply]; ring

/-- Euler homogeneity identity $\nabla^2 \mathcal{S}(\theta)\,\theta = -\nabla \mathcal{S}(\theta)$
for every $\theta \in \mathrm{posDefParamCone}$. -/
theorem bilevelObjectiveHessian_self_eq_neg_grad {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    bilevelObjectiveHessian K_p K_f z_ini u_tilde θ θ =
      -bilevelGrad K_p K_f z_ini u_tilde θ := by
  rw [bilevelObjectiveHessian_apply_eq, innerOptJacobian_self_eq_zero K_p K_f z_ini hθ,
    map_zero, smul_zero, add_zero]
  ext idx; rw [PiLp.neg_apply, bilevelGrad_apply]
  let Hinv := (bilevelHessianMat K_f θ)⁻¹
  let w := Hinv *ᵥ (u_tilde - (innerOptInput K_p K_f z_ini θ).ofLp)
  have hmul : Hinv *ᵥ (bilevelHessianMat K_f θ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, inv_mul_bilevelHessianMat K_f hθ, Matrix.one_mulVec]
  change (2 : ℝ) * (((simplifiedPhiMatrix K_p K_f z_ini 0 -
      simplifiedPhiMatrix K_p K_f z_ini 0)ᵀ *ᵥ w -
    (simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp)ᵀ *ᵥ
      (Hinv *ᵥ (bilevelHessianMat K_f θ *ᵥ w))) idx) = _
  rw [sub_self, Matrix.transpose_zero, Matrix.zero_mulVec, hmul, zero_sub, Pi.neg_apply]; ring

/-- At any stationary point $\theta^* \in \mathrm{posDefParamCone}$ with
$\nabla \mathcal{S}(\theta^*) = 0$, the radial direction $\theta^*$ lies in the kernel of
$\nabla^2 \mathcal{S}(\theta^*)$ and has zero Hessian quadratic form. -/
theorem bilevelObjectiveHessian_self_eq_zero_of_grad_eq_zero {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ_star : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ_star ∈ posDefParamCone p m)
    (hgrad : bilevelGrad K_p K_f z_ini u_tilde θ_star = 0) :
    bilevelObjectiveHessian K_p K_f z_ini u_tilde θ_star θ_star = 0 ∧
      ⟪θ_star, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ_star θ_star⟫_ℝ = 0 := by
  have h0 : bilevelObjectiveHessian K_p K_f z_ini u_tilde θ_star θ_star = 0 := by
    rw [bilevelObjectiveHessian_self_eq_neg_grad K_p K_f z_ini u_tilde hθ, hgrad, neg_zero]
  exact ⟨h0, by rw [h0, inner_zero_right]⟩

private lemma posDef_ne_zero {k : ℕ} (hk : 0 < k) {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) : M ≠ 0 := by
  intro h0; subst h0
  let i0 : Fin k := ⟨0, hk⟩
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 (x := Pi.single i0 (1 : ℝ)) (by
    intro h; have := congrFun h i0; simp at this)
  rw [Matrix.zero_mulVec, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

private lemma posDefParamCone_ne_zero {p m : ℕ} (hpm : 0 < p ∨ 0 < m)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) : θ ≠ 0 := by
  intro h0; subst h0
  obtain ⟨hQ, hR⟩ := mem_posDefParamCone_iff.mp hθ
  rcases hpm with hp | hm
  · exact posDef_ne_zero hp hQ (by
      simpa using symmQOfParam_smul (0 : ℝ)
        (0 : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ))
  · exact posDef_ne_zero hm hR (by
      simpa using symmROfParam_smul (0 : ℝ)
        (0 : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ))

/-- Universal disproof of literal strict positive definiteness
$\nabla^2 \mathcal{S}(\theta^*) \succ 0$ at stationary points: whenever $p > 0$ or $m > 0$, no
stationary point $\theta^* \in \mathrm{posDefParamCone}$ can have a strictly positive-definite
Hessian. -/
theorem not_posDef_bilevelObjectiveHessian_at_stationary {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (hpm : 0 < p ∨ 0 < m)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ_star : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ_star ∈ posDefParamCone p m)
    (hgrad : bilevelGrad K_p K_f z_ini u_tilde θ_star = 0) :
    ¬ (∀ δ ≠ 0, 0 < ⟪δ, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ_star δ⟫_ℝ) := by
  intro hpd
  have hzero := (bilevelObjectiveHessian_self_eq_zero_of_grad_eq_zero
    K_p K_f z_ini u_tilde hθ hgrad).2
  exact lt_irrefl 0 (hzero ▸ hpd θ_star (posDefParamCone_ne_zero hpm hθ))

/-- Repaired second-order necessary optimality conditions: at any interior local minimizer
$\theta^* \in \mathrm{posDefParamCone}$ of `bilevelObjective`, $\nabla \mathcal{S}(\theta^*) = 0$
and $\nabla^2 \mathcal{S}(\theta^*) \succeq 0$. -/
theorem isLocalMin_implies_grad_eq_zero_and_hessian_nonneg {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ_star : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ_star ∈ posDefParamCone p m)
    (hmin : IsLocalMin (bilevelObjective K_p K_f z_ini u_tilde) θ_star) :
    bilevelGrad K_p K_f z_ini u_tilde θ_star = 0 ∧
      ∀ δ, 0 ≤ ⟪δ, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ_star δ⟫_ℝ := by
  have hgrad0 : bilevelGrad K_p K_f z_ini u_tilde θ_star = 0 := by
    have hzero := hmin.hasFDerivAt_eq_zero
      (hasGradientAt_bilevelObjective K_p K_f z_ini u_tilde hθ).hasFDerivAt
    simpa [InnerProductSpace.toDual_apply_apply, inner_self_eq_zero] using
      congrArg (fun L ↦ L (bilevelGrad K_p K_f z_ini u_tilde θ_star)) hzero
  refine ⟨hgrad0, fun δ ↦ ?_⟩
  by_contra hneg; push Not at hneg
  let γ : ℝ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :=
    fun t ↦ θ_star + t • δ
  let φ : ℝ → ℝ := fun t ↦ bilevelObjective K_p K_f z_ini u_tilde (γ t)
  let φ' : ℝ → ℝ := fun t ↦ ⟪bilevelGrad K_p K_f z_ini u_tilde (γ t), δ⟫_ℝ
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ δ t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const δ).const_add θ_star
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = θ_star := by simp [γ]
  have hopen_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ posDefParamCone p m :=
    hγ_cont.continuousAt.eventually (by rw [hγ0]; exact (isOpen_posDefParamCone p m).mem_nhds hθ)
  have hmin_φ : ∀ᶠ t in 𝓝 (0 : ℝ), φ 0 ≤ φ t := by
    simpa only [φ, hγ0] using hγ_cont.continuousAt.eventually (by rw [hγ0]; exact hmin)
  have hφ'_deriv : HasDerivAt φ'
      ⟪δ, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ_star δ⟫_ℝ 0 := by
    have hg_fd : HasFDerivAt (bilevelGrad K_p K_f z_ini u_tilde)
        (bilevelObjectiveHessian K_p K_f z_ini u_tilde θ_star) (γ 0) := by
      rw [hγ0]; exact hasFDerivAt_bilevelGrad K_p K_f z_ini u_tilde hθ
    have hd := (hg_fd.comp_hasDerivAt 0 (hγ_deriv 0)).inner ℝ (hasDerivAt_const 0 δ)
    rwa [inner_zero_right, zero_add, real_inner_comm] at hd
  have hφ'0 : φ' 0 = 0 := by simp [φ', hγ0, hgrad0]
  have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ' t < 0 := by
    have hlt := ((hasDerivAt_iff_tendsto_slope.mp hφ'_deriv).mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_gt hx))).eventually
      (gt_mem_nhds hneg)
    filter_upwards [hlt, self_mem_nhdsWithin] with t ht ht_pos
    rw [slope_def_field, hφ'0, sub_zero, sub_zero, div_neg_iff] at ht
    rcases ht with ⟨_, _⟩ | ⟨h1, _⟩
    · linarith [Set.mem_Ioi.mp ht_pos]
    · exact h1
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hopen_mem
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hmin_φ
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hneg_ev)
  let r := min (min r₁ r₂) r₃
  have hr_half : 0 < r / 2 := half_pos (lt_min (lt_min hr₁ hr₂) hr₃)
  have hφ_deriv_Icc : ∀ t ∈ Set.Icc (0 : ℝ) (r / 2), HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hmem : γ t ∈ posDefParamCone p m := hball₁ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (by linarith [min_le_left r₁ r₂, min_le_left (min r₁ r₂) r₃]))
    have hd := (hasGradientAt_bilevelObjective K_p K_f z_ini u_tilde hmem).hasFDerivAt
      |>.comp_hasDerivAt t (hγ_deriv t)
    rwa [InnerProductSpace.toDual_apply_apply] at hd
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hr_half
    (fun t ht ↦ (hφ_deriv_Icc t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv_Icc t ⟨ht.1.le, ht.2.le⟩)
  have hc_neg : φ' c < 0 := hball₃ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
    exact lt_trans hc_mem.2 (by linarith [min_le_right (min r₁ r₂) r₃])) hc_mem.1
  have hφ_lt : φ (r / 2) < φ 0 := by
    have h1 : (φ (r / 2) - φ 0) / (r / 2 - 0) < 0 := hc_eq ▸ hc_neg
    rw [sub_zero, div_neg_iff] at h1; rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hφ_ge : φ 0 ≤ φ (r / 2) := hball₂ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_half]
    linarith [min_le_right r₁ r₂, min_le_left (min r₁ r₂) r₃])
  linarith

/-- Exact Gauss–Newton Hessian formula at a zero-residual parameter $\theta_1$
($u^*_{\theta_1} = \tilde{u}$):
$\nabla^2 \mathcal{S}(\theta_1) \delta = 2 (\nabla_\theta u^*_{\theta_1})^*
(\nabla_\theta u^*_{\theta_1} \delta)$ and
$\langle \delta, \nabla^2 \mathcal{S}(\theta_1) \delta \rangle =
2 \|\nabla_\theta u^*_{\theta_1} \delta\|_2^2 \ge 0$. -/
theorem bilevelObjectiveHessian_at_zeroResidual {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ₁ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hzero : innerOptInput K_p K_f z_ini θ₁ = WithLp.toLp 2 u_tilde)
    (δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bilevelObjectiveHessian K_p K_f z_ini u_tilde θ₁ δ =
        (2 : ℝ) • ((innerOptJacobian K_p K_f z_ini θ₁).adjoint
          (innerOptJacobian K_p K_f z_ini θ₁ δ)) ∧
      ⟪δ, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ₁ δ⟫_ℝ =
        2 * ‖innerOptJacobian K_p K_f z_ini θ₁ δ‖ ^ 2 := by
  have hdiff : u_tilde - (innerOptInput K_p K_f z_ini θ₁).ofLp = 0 := by
    rw [hzero]; exact sub_self u_tilde
  have h1 : bilevelObjectiveHessian K_p K_f z_ini u_tilde θ₁ δ =
      (2 : ℝ) • ((innerOptJacobian K_p K_f z_ini θ₁).adjoint
        (innerOptJacobian K_p K_f z_ini θ₁ δ)) := by
    rw [bilevelObjectiveHessian_apply_eq, hdiff, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self, smul_zero,
      WithLp.toLp_zero, zero_add]
  refine ⟨h1, ?_⟩
  rw [h1, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

/-- Exact kernel characterization and transverse strict positivity of the bilevel Hessian at a
zero-residual point $\theta_1 \in \mathrm{posDefParamCone}$ under $\dim \ker \tilde{\Phi} = 1$:
$\ker(\nabla^2 \mathcal{S}(\theta_1)) = \mathbb{R} \theta_1$ and
$\langle \delta, \nabla^2 \mathcal{S}(\theta_1)\,\delta \rangle > 0$ for every nonzero
$\delta \perp \theta_1$. -/
theorem bilevelObjectiveHessian_transverse_pos_of_identifiable {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ₁ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ₁ : θ₁ ∈ posDefParamCone p m)
    (hzero : innerOptInput K_p K_f z_ini θ₁ = WithLp.toLp 2 u_tilde)
    (hKer : Module.finrank ℝ
      (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 1) :
    LinearMap.ker (bilevelObjectiveHessian K_p K_f z_ini u_tilde θ₁).toLinearMap =
        Submodule.span ℝ ({θ₁} : Set _) ∧
      ∀ δ, ⟪δ, θ₁⟫_ℝ = 0 → δ ≠ 0 →
        0 < ⟪δ, bilevelObjectiveHessian K_p K_f z_ini u_tilde θ₁ δ⟫_ℝ := by
  have hpm : 0 < p ∨ 0 < m := by
    by_contra h0; push Not at h0
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ m = 0 := ⟨Nat.eq_zero_of_le_zero h0.1, Nat.eq_zero_of_le_zero h0.2⟩
    let _ : IsEmpty (TauCeti.upperTriangle 0 ⊕ TauCeti.upperTriangle 0) :=
      Fintype.card_eq_zero_iff.mp (by simp)
    have : Module.finrank ℝ
        (LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin) = 0 :=
      Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
    omega
  have hθ₁_ne : θ₁ ≠ 0 := posDefParamCone_ne_zero hpm hθ₁
  have hθ₁_ker : θ₁.ofLp ∈ LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    simpa [hzero] using simplifiedPhiMatrix_mulVec_innerOptInput_eq_zero K_p K_f z_ini hθ₁
  have hspan_eq : Submodule.span ℝ ({θ₁.ofLp} : Set _) =
      LinearMap.ker (simplifiedPhiMatrix K_p K_f z_ini u_tilde).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by simpa using hθ₁_ker)) ?_
    rw [hKer, finrank_span_singleton fun h ↦ hθ₁_ne (by ext idx; exact congrFun h idx)]
  have hker_iff : ∀ δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m),
      bilevelObjectiveHessian K_p K_f z_ini u_tilde θ₁ δ = 0 ↔
        δ ∈ Submodule.span ℝ ({θ₁} : Set _) := fun δ ↦ by
    constructor
    · intro hH0
      have hquad := (bilevelObjectiveHessian_at_zeroResidual K_p K_f z_ini u_tilde hzero δ).2
      rw [hH0, inner_zero_right] at hquad
      have hJ0 : innerOptJacobian K_p K_f z_ini θ₁ δ = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      have hΦ0 : simplifiedPhiMatrix K_p K_f z_ini u_tilde *ᵥ δ.ofLp = 0 := by
        have hmul : (bilevelHessianMat K_f θ₁)⁻¹ *ᵥ
            (simplifiedPhiMatrix K_p K_f z_ini u_tilde *ᵥ δ.ofLp) = 0 := by
          ext q; have := innerOptJacobian_apply K_p K_f z_ini θ₁ δ q
          rw [hJ0, hzero] at this; simpa using neg_eq_zero.mp this.symm
        have hleft := congrArg (bilevelHessianMat K_f θ₁ *ᵥ ·) hmul
        rwa [Matrix.mulVec_mulVec, mul_inv_bilevelHessianMat K_f hθ₁, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hleft
      rcases Submodule.mem_span_singleton.mp
        (show δ.ofLp ∈ Submodule.span ℝ ({θ₁.ofLp} : Set _) by
          rw [hspan_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hΦ0) with ⟨c, hc⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by ext idx; exact congrFun hc idx⟩
    · rintro hmem; rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
      rw [map_smul, (bilevelObjectiveHessian_self_eq_zero_of_grad_eq_zero K_p K_f z_ini u_tilde hθ₁
        (bilevelGrad_eq_zero_of_simplifiedResidual_eq_zero hθ₁ (by
          simpa [hzero] using simplifiedResidual_innerOptInput_eq_zero K_p K_f z_ini hθ₁))).1,
        smul_zero]
  refine ⟨by ext δ; exact hker_iff δ, fun δ horth hne ↦ ?_⟩
  rw [(bilevelObjectiveHessian_at_zeroResidual K_p K_f z_ini u_tilde hzero δ).2]
  have hJ_ne : innerOptJacobian K_p K_f z_ini θ₁ δ ≠ 0 := by
    intro hJ0
    have hH0 : bilevelObjectiveHessian K_p K_f z_ini u_tilde θ₁ δ = 0 := by
      rw [(bilevelObjectiveHessian_at_zeroResidual K_p K_f z_ini u_tilde hzero δ).1, hJ0,
        map_zero, smul_zero]
    rcases Submodule.mem_span_singleton.mp ((hker_iff δ).mp hH0) with ⟨c, rfl⟩
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_eq_zero] at horth
    rcases horth with rfl | hnorm0
    · exact hne (zero_smul ℝ θ₁)
    · exact hθ₁_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  positivity

end Papers.arxiv_2409_10884
