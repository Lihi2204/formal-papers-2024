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

public import Papers.arxiv_2409_10884.BilevelDomain

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Bilevel Optimization Formulation and Implicit Hypergradient Calculus

This module formalizes under standard Lean axioms the lower-level closed-form forward
linear-quadratic (LQ) optimal control map, implicit Fréchet differentiation, and exact Euclidean
hypergradient calculus for direct data-driven inverse optimal control (`arXiv:2409.10884`):
1. Parameterized lower-level Hessian $K_f^T \mathcal{Q}(\theta) K_f + \mathcal{R}(\theta)$,
   uniform strong convexity and operator-norm bounds, inverse operator-norm bounds, closed-form
   optimal input $u^*_\theta$, scale invariance, upper-level loss $\mathcal{S}(\theta)$, and global
   minimizer existence on `bilevelParamSet`.
2. Implicit Fréchet derivative $\nabla_\theta u^*_\theta$, exact Euclidean hypergradient
   $\nabla \mathcal{S}(\theta)$, radial orthogonality
   $\langle \nabla \mathcal{S}(\theta), \theta \rangle = 0$, and positive degree-$(-1)$ homogeneous
   scaling $\nabla \mathcal{S}(\alpha \theta) = \alpha^{-1} \nabla \mathcal{S}(\theta)$.

## Main declarations

* `Papers.arxiv_2409_10884.bilevelHessianMat`,
  `Papers.arxiv_2409_10884.posDef_bilevelHessianMat`,
  `Papers.arxiv_2409_10884.inner_bilevelHessianMat_ge`,
  `Papers.arxiv_2409_10884.inner_bilevelHessianMat_le`,
  `Papers.arxiv_2409_10884.norm_inv_bilevelHessianMat_toEuclideanLin_le`,
  `Papers.arxiv_2409_10884.innerOptInput`,
  `Papers.arxiv_2409_10884.isSimplifiedLQOptimal_iff_eq_innerOptInput`,
  `Papers.arxiv_2409_10884.innerOptInput_smul_pos`,
  `Papers.arxiv_2409_10884.bilevelObjective`,
  `Papers.arxiv_2409_10884.exists_bilevelGlobalMin`.
* `Papers.arxiv_2409_10884.innerOptJacobian`,
  `Papers.arxiv_2409_10884.hasFDerivAt_innerOptInput`,
  `Papers.arxiv_2409_10884.bilevelGrad`,
  `Papers.arxiv_2409_10884.hasGradientAt_bilevelObjective`,
  `Papers.arxiv_2409_10884.inner_bilevelGrad_self_eq_zero`,
  `Papers.arxiv_2409_10884.bilevelGrad_smul_pos`.

## Source correspondence

Corresponds to `main.tex` (lines 680–736, 808–819, 1273–1321):
- Problem 5 (`\label{blo-ioc}`, `\eqref{blo-ioc-eq}`) & Remark 5: `bilevelHessianMat`,
  `posDef_bilevelHessianMat`, `inner_bilevelHessianMat_ge`, `inner_bilevelHessianMat_le`,
  `norm_inv_bilevelHessianMat_toEuclideanLin_le`, `innerOptInput`,
  `isSimplifiedLQOptimal_iff_eq_innerOptInput`, `innerOptInput_smul_pos`, `norm_innerOptInput_le`,
  `bilevelObjective`, `bilevelObjective_smul_pos`, `exists_bilevelGlobalMin`.
- Lemma 6 & Appendix F (`\label{lem-blo-opt}`, `\eqref{ul-derive}`):
  `simplifiedPhiMatrix_mulVec_innerOptInput_eq_zero`, `innerOptInput_sub_eq`, `innerOptJacobian`,
  `hasFDerivAt_innerOptInput`, `bilevelGrad`, `hasGradientAt_bilevelObjective`,
  `bilevelGrad_eq_zero_iff`, `bilevelGrad_eq_zero_of_simplifiedResidual_eq_zero`,
  `inner_bilevelGrad_self_eq_zero`, `bilevelGrad_smul_pos`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2409_10884

/-! ### 1. Parameterized Lower-Level Problem, Optimal Input, and Bilevel Loss -/

private lemma blockDiagWeight_zero (N k : ℕ) :
    blockDiagWeight N (0 : Matrix (Fin k) (Fin k) ℝ) = 0 := by
  ext q₁ q₂; simp [blockDiagWeight_apply]

private lemma blockDiagWeight_add (N : ℕ) {k : ℕ} (M₁ M₂ : Matrix (Fin k) (Fin k) ℝ) :
    blockDiagWeight N (M₁ + M₂) = blockDiagWeight N M₁ + blockDiagWeight N M₂ := by
  ext q₁ q₂; simp [blockDiagWeight_apply]; split_ifs <;> simp

private lemma blockDiagWeight_smul (N : ℕ) {k : ℕ} (a : ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    blockDiagWeight N (a • M) = a • blockDiagWeight N M := by
  ext q₁ q₂; simp [blockDiagWeight_apply]

/-- Parameterized reduced lower-level Hessian matrix
$K_f^T \mathcal{Q}(\theta) K_f + \mathcal{R}(\theta)$ of the unconstrained forward LQ cost. -/
noncomputable def bilevelHessianMat {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  simplifiedHessian (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_f

/-- Definitional unfolding of `bilevelHessianMat` in terms of `simplifiedHessian`. -/
theorem bilevelHessianMat_def {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bilevelHessianMat K_f θ =
      simplifiedHessian (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_f := by rfl

/-- Expanded matrix form $K_f^T \mathcal{Q}(\theta) K_f + \mathcal{R}(\theta)$ of
`bilevelHessianMat`. -/
theorem bilevelHessianMat_eq {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bilevelHessianMat K_f θ =
      K_fᵀ * blockDiagWeight N (symmQOfParam θ.ofLp) * K_f +
        blockDiagWeight N (symmROfParam θ.ofLp) := by
  rw [bilevelHessianMat_def, simplifiedHessian_def]

@[simp, grind =] theorem bilevelHessianMat_apply {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (r c : Fin N × Fin m) :
    bilevelHessianMat K_f θ r c =
      (K_fᵀ * blockDiagWeight N (symmQOfParam θ.ofLp) * K_f) r c +
        blockDiagWeight N (symmROfParam θ.ofLp) r c := by
  rw [bilevelHessianMat_eq, Matrix.add_apply]

@[simp, grind =] theorem bilevelHessianMat_zero {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) :
    bilevelHessianMat K_f (0 : EuclideanSpace ℝ
      (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) = 0 := by
  rw [bilevelHessianMat_eq]
  let z : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m → ℝ := 0
  have hQ0 : symmQOfParam z = 0 := by simpa [z] using symmQOfParam_smul (0 : ℝ) z
  have hR0 : symmROfParam z = 0 := by simpa [z] using symmROfParam_smul (0 : ℝ) z
  change K_fᵀ * blockDiagWeight N (symmQOfParam z) * K_f + blockDiagWeight N (symmROfParam z) = 0
  rw [hQ0, hR0, blockDiagWeight_zero, blockDiagWeight_zero, Matrix.mul_zero, Matrix.zero_mul,
    add_zero]

@[simp, grind =] theorem bilevelHessianMat_add {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bilevelHessianMat K_f (θ₁ + θ₂) = bilevelHessianMat K_f θ₁ + bilevelHessianMat K_f θ₂ := by
  rw [bilevelHessianMat_eq, bilevelHessianMat_eq, bilevelHessianMat_eq]
  change K_fᵀ * blockDiagWeight N (symmQOfParam (θ₁.ofLp + θ₂.ofLp)) * K_f +
      blockDiagWeight N (symmROfParam (θ₁.ofLp + θ₂.ofLp)) = _
  rw [symmQOfParam_add, symmROfParam_add, blockDiagWeight_add, blockDiagWeight_add,
    Matrix.mul_add, Matrix.add_mul]
  abel

@[simp, grind =] theorem bilevelHessianMat_smul {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (a : ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bilevelHessianMat K_f (a • θ) = a • bilevelHessianMat K_f θ := by
  rw [bilevelHessianMat_eq, bilevelHessianMat_eq]
  change K_fᵀ * blockDiagWeight N (symmQOfParam (a • θ.ofLp)) * K_f +
      blockDiagWeight N (symmROfParam (a • θ.ofLp)) = _
  rw [symmQOfParam_smul, symmROfParam_smul, blockDiagWeight_smul, blockDiagWeight_smul,
    Matrix.mul_smul, Matrix.smul_mul, smul_add]

@[simp, grind =] theorem bilevelHessianMat_sub {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bilevelHessianMat K_f (θ₁ - θ₂) = bilevelHessianMat K_f θ₁ - bilevelHessianMat K_f θ₂ := by
  rw [sub_eq_add_neg, bilevelHessianMat_add, ← neg_one_smul ℝ θ₂, bilevelHessianMat_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Symmetry of `bilevelHessianMat K_f θ` for every parameter vector $\theta$. -/
@[simp] theorem isSymm_bilevelHessianMat {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    (bilevelHessianMat K_f θ).IsSymm :=
  isSymm_simplifiedHessian (isSymm_symmQOfParam θ.ofLp) (isSymm_symmROfParam θ.ofLp) K_f

/-- Symmetry of the nonsingular inverse `(bilevelHessianMat K_f θ)⁻¹` for every $\theta$. -/
theorem isSymm_inv_bilevelHessianMat {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    ((bilevelHessianMat K_f θ)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_bilevelHessianMat K_f θ).eq]

/-- Self-adjointness of the Euclidean continuous linear operator associated with
`bilevelHessianMat K_f θ`. -/
theorem isSelfAdjoint_toEuclideanCLM_bilevelHessianMat {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) (bilevelHessianMat K_f θ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  change (bilevelHessianMat K_f θ).toEuclideanLin.IsSymmetric
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_bilevelHessianMat K_f θ))

/-- Strict positive definiteness of `bilevelHessianMat K_f θ` on `posDefParamCone p m`. -/
theorem posDef_bilevelHessianMat {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    (bilevelHessianMat K_f θ).PosDef :=
  posDef_simplifiedHessian (mem_posDefParamCone_iff.mp hθ).1.posSemidef
    (mem_posDefParamCone_iff.mp hθ).2 K_f

/-- Nonsingularity (`IsUnit`) of `bilevelHessianMat K_f θ` on `posDefParamCone p m`. -/
theorem isUnit_bilevelHessianMat {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    IsUnit (bilevelHessianMat K_f θ) :=
  (posDef_bilevelHessianMat K_f hθ).isUnit

/-- Right inverse identity `bilevelHessianMat K_f θ * (bilevelHessianMat K_f θ)⁻¹ = 1` on
`posDefParamCone p m`. -/
theorem mul_inv_bilevelHessianMat {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    bilevelHessianMat K_f θ * (bilevelHessianMat K_f θ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bilevelHessianMat K_f hθ))

/-- Left inverse identity `(bilevelHessianMat K_f θ)⁻¹ * bilevelHessianMat K_f θ = 1` on
`posDefParamCone p m`. -/
theorem inv_mul_bilevelHessianMat {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    (bilevelHessianMat K_f θ)⁻¹ * bilevelHessianMat K_f θ = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bilevelHessianMat K_f hθ))

private lemma sum_dotProduct_unstackSeq (N k : ℕ) (v : Fin N × Fin k → ℝ) :
    (∑ t : Fin N, dotProduct (unstackSeq v t) (unstackSeq v t)) = dotProduct v v := by
  simp [dotProduct, Fintype.sum_prod_type]

private lemma dotProduct_eq_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = dotProduct x.ofLp (A *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma dotProduct_transpose_mul_mul {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix β α ℝ) (M : Matrix β β ℝ) (x : α → ℝ) :
    dotProduct x ((Aᵀ * M * A) *ᵥ x) = dotProduct (A *ᵥ x) (M *ᵥ (A *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private lemma norm_toEuclideanLin_le_of_quad_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ x : EuclideanSpace ℝ ι, |⟪x, A.toEuclideanLin x⟫_ℝ| ≤ C * ‖x‖ ^ 2)
    (x : EuclideanSpace ℝ ι) : ‖A.toEuclideanLin x‖ ≤ C * ‖x‖ := by
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  let b := hS.eigenvectorBasis hfin
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [LinearMap.sq_norm_apply_eq_sum_of_eigenbasis _ b
      (fun i ↦ hS.apply_eigenvectorBasis hfin i) x, mul_pow]
    have hnorm : ∑ i : Fin (Fintype.card ι), ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
      simp_rw [b.repr_apply_apply]; exact b.sum_sq_norm_inner_right x
    rw [← hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hbi : ‖b i‖ = 1 := b.norm_eq_one i
    have heig : ⟪b i, A.toEuclideanLin (b i)⟫_ℝ = hS.eigenvalues hfin i := by
      rw [hS.apply_eigenvectorBasis hfin i, RCLike.real_smul_eq_coe_smul (K := ℝ),
        real_inner_smul_right, real_inner_self_eq_norm_sq, hbi, one_pow, mul_one]; rfl
    have habs : |(hS.eigenvalues hfin i : ℝ)| ≤ C := by rw [← heig]; simpa [hbi] using hquad (b i)
    change ‖(hS.eigenvalues hfin i : ℝ)‖ ^ 2 ≤ C ^ 2
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp hsq

private lemma norm_inv_toEuclideanLin_le_of_strong {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hUnit : IsUnit A) {μ : ℝ} (hμ : 0 < μ)
    (hstrong : ∀ x : EuclideanSpace ℝ ι, μ * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ)
    (v : EuclideanSpace ℝ ι) : ‖(A⁻¹).toEuclideanLin v‖ ≤ μ⁻¹ * ‖v‖ := by
  let w : EuclideanSpace ℝ ι := (A⁻¹).toEuclideanLin v
  have hAw : A.toEuclideanLin w = v := by
    ext q; change (A *ᵥ (A⁻¹ *ᵥ v.ofLp)) q = v.ofLp q
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit),
      Matrix.one_mulVec]
  have h1 : μ * ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := (hstrong w).trans (hAw ▸ real_inner_le_norm w v)
  have h2 : μ * ‖w‖ ≤ ‖v‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · rw [← hw0, mul_zero]; exact norm_nonneg v
    · nlinarith
  calc ‖w‖ = μ⁻¹ * (μ * ‖w‖) := by rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
    _ ≤ μ⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hμ.le)

/-- Uniform quadratic lower bound $\underline{\varepsilon} \|u\|_2^2 \le \langle u, H(\theta) u
\rangle$ for $\theta \in \mathcal{D}$ with $0 < \underline{\varepsilon}$. -/
theorem inner_bilevelHessianMat_ge {N m p : ℕ} {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    ε_low * ‖u‖ ^ 2 ≤ ⟪u, (bilevelHessianMat K_f θ).toEuclideanLin u⟫_ℝ := by
  have hcone := mem_posDefParamCone_iff.mp (bilevelParamSet_subset_posDefParamCone hε hθ)
  have hθm := mem_bilevelParamSet_iff.mp hθ
  rw [inner_toEuclideanLin_eq_dotProduct, bilevelHessianMat_eq, Matrix.add_mulVec, dotProduct_add]
  have hQ_nn : 0 ≤ dotProduct u.ofLp
      ((K_fᵀ * blockDiagWeight N (symmQOfParam θ.ofLp) * K_f) *ᵥ u.ofLp) := by
    have hpsd : (K_fᵀ * blockDiagWeight N (symmQOfParam θ.ofLp) * K_f).PosSemidef := by
      simpa using (posSemidef_blockDiagWeight N hcone.1.posSemidef).conjTranspose_mul_mul_same K_f
    simpa using hpsd.dotProduct_mulVec_nonneg u.ofLp
  obtain ⟨hlR, _⟩ := loewner_iff_dotProduct (isSymm_symmROfParam θ.ofLp) ε_low ε_high
  have hR_low : ε_low * dotProduct u.ofLp u.ofLp ≤
      dotProduct u.ofLp (blockDiagWeight N (symmROfParam θ.ofLp) *ᵥ u.ofLp) := by
    rw [dotProduct_blockDiagWeight_mulVec, ← sum_dotProduct_unstackSeq, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ hlR.mp hθm.2.2.1 (unstackSeq u.ofLp t)
  rw [← dotProduct_eq_norm_sq]; linarith

/-- Uniform quadratic upper bound $\langle u, H(\theta) u \rangle \le \bar{\varepsilon}
(\|K_f\|_2^2 + 1) \|u\|_2^2$ for $\theta \in \mathcal{D}$ with $0 < \underline{\varepsilon}$. -/
theorem inner_bilevelHessianMat_le {N m p : ℕ} {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    ⟪u, (bilevelHessianMat K_f θ).toEuclideanLin u⟫_ℝ ≤
      ε_high * (Matrix.spectralNorm K_f ^ 2 + 1) * ‖u‖ ^ 2 := by
  by_cases hNm : N = 0 ∨ m = 0
  · have hu0 : u = 0 := by rcases hNm with rfl | rfl <;> exact Subsingleton.elim u 0
    subst hu0; simp
  · push Not at hNm
    have hθm := mem_bilevelParamSet_iff.mp hθ
    obtain ⟨hlR, huR⟩ := loewner_iff_dotProduct (isSymm_symmROfParam θ.ofLp) ε_low ε_high
    have hε_high_pos : 0 < ε_high := by
      let e0 : Fin m → ℝ := Pi.single ⟨0, Nat.pos_of_ne_zero hNm.2⟩ 1
      have he0 : dotProduct e0 e0 = 1 := by simp [e0]
      have h1 := hlR.mp hθm.2.2.1 e0; have h2 := huR.mp hθm.2.2.2 e0
      rw [he0, mul_one] at h1 h2; linarith
    obtain ⟨_, huQ⟩ := loewner_iff_dotProduct (isSymm_symmQOfParam θ.ofLp) ε_low ε_high
    rw [inner_toEuclideanLin_eq_dotProduct, bilevelHessianMat_eq, Matrix.add_mulVec,
      dotProduct_add, dotProduct_transpose_mul_mul]
    let y : EuclideanSpace ℝ (Fin N × Fin p) := K_f.toEuclideanLin u
    have hQ_up : dotProduct y.ofLp (blockDiagWeight N (symmQOfParam θ.ofLp) *ᵥ y.ofLp) ≤
        ε_high * ‖y‖ ^ 2 := by
      rw [← dotProduct_eq_norm_sq, dotProduct_blockDiagWeight_mulVec,
        ← sum_dotProduct_unstackSeq, Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ ↦ huQ.mp hθm.2.1 (unstackSeq y.ofLp t)
    have hy_norm : ‖y‖ ^ 2 ≤ Matrix.spectralNorm K_f ^ 2 * ‖u‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg y) (Matrix.norm_toEuclideanLin_le_spectralNorm K_f u) 2
        ).trans_eq (mul_pow _ _ 2)
    have hR_up : dotProduct u.ofLp (blockDiagWeight N (symmROfParam θ.ofLp) *ᵥ u.ofLp) ≤
        ε_high * ‖u‖ ^ 2 := by
      rw [← dotProduct_eq_norm_sq, dotProduct_blockDiagWeight_mulVec,
        ← sum_dotProduct_unstackSeq, Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ ↦ huR.mp hθm.2.2.2 (unstackSeq u.ofLp t)
    have hQ_bound : dotProduct y.ofLp (blockDiagWeight N (symmQOfParam θ.ofLp) *ᵥ y.ofLp) ≤
        ε_high * (Matrix.spectralNorm K_f ^ 2 * ‖u‖ ^ 2) :=
      hQ_up.trans (mul_le_mul_of_nonneg_left hy_norm hε_high_pos.le)
    change dotProduct y.ofLp (blockDiagWeight N (symmQOfParam θ.ofLp) *ᵥ y.ofLp) + _ ≤ _
    linarith

/-- Uniform Euclidean operator-norm bound on `bilevelHessianMat K_f θ` over `bilevelParamSet`. -/
theorem norm_bilevelHessianMat_toEuclideanLin_le {N m p : ℕ} {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    ‖(bilevelHessianMat K_f θ).toEuclideanLin u‖ ≤
      ε_high * (Matrix.spectralNorm K_f ^ 2 + 1) * ‖u‖ := by
  by_cases hNm : N = 0 ∨ m = 0
  · have hu0 : u = 0 := by rcases hNm with rfl | rfl <;> exact Subsingleton.elim u 0
    subst hu0; simp
  · push Not at hNm
    let u0 := EuclideanSpace.single (⟨⟨0, Nat.pos_of_ne_zero hNm.1⟩,
      ⟨0, Nat.pos_of_ne_zero hNm.2⟩⟩ : Fin N × Fin m) (1 : ℝ)
    have he0 : ‖u0‖ = 1 := by simp [u0]
    have hC_pos : 0 ≤ ε_high * (Matrix.spectralNorm K_f ^ 2 + 1) := by
      have h1 := inner_bilevelHessianMat_ge hε K_f hθ u0
      have h2 := inner_bilevelHessianMat_le hε K_f hθ u0
      rw [he0, one_pow, mul_one] at h1 h2; linarith
    refine norm_toEuclideanLin_le_of_quad_abs_le (isSymm_bilevelHessianMat K_f θ) hC_pos
      (fun x ↦ abs_le.mpr ⟨?_, inner_bilevelHessianMat_le hε K_f hθ x⟩) u
    linarith [inner_bilevelHessianMat_ge hε K_f hθ x, mul_nonneg hε.le (sq_nonneg ‖x‖),
      mul_nonneg hC_pos (sq_nonneg ‖x‖)]

/-- Global linear norm bound on `bilevelHessianMat K_f δ` in terms of `‖δ‖`:
$\|H(\delta) u\|_2 \le (p \|K_f\|_2^2 + m) \|\delta\|_2 \|u\|_2$. -/
theorem norm_bilevelHessianMat_toEuclideanLin_le_of_norm {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    ‖(bilevelHessianMat K_f δ).toEuclideanLin u‖ ≤
      ((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) * ‖δ‖ * ‖u‖ := by
  let C : ℝ := ((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) * ‖δ‖
  have hC : 0 ≤ C :=
    mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _)) (Nat.cast_nonneg m))
      (norm_nonneg δ)
  refine norm_toEuclideanLin_le_of_quad_abs_le (isSymm_bilevelHessianMat K_f δ) hC (fun x ↦ ?_) u
  rw [inner_toEuclideanLin_eq_dotProduct, bilevelHessianMat_eq, Matrix.add_mulVec, dotProduct_add,
    dotProduct_transpose_mul_mul]
  let y : EuclideanSpace ℝ (Fin N × Fin p) := K_f.toEuclideanLin x
  have hQ_abs : |dotProduct y.ofLp (blockDiagWeight N (symmQOfParam δ.ofLp) *ᵥ y.ofLp)| ≤
      (p : ℝ) * ‖δ‖ * ‖y‖ ^ 2 := by
    rw [← dotProduct_eq_norm_sq, dotProduct_blockDiagWeight_mulVec,
      ← sum_dotProduct_unstackSeq, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦
      abs_dotProduct_mulVec_le_card_mul_entry (symmQOfParam δ.ofLp) (norm_nonneg δ)
        (abs_symmQOfParam_le_norm δ) (unstackSeq y.ofLp t))
  have hy_norm : ‖y‖ ^ 2 ≤ Matrix.spectralNorm K_f ^ 2 * ‖x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg y) (Matrix.norm_toEuclideanLin_le_spectralNorm K_f x) 2
      ).trans_eq (mul_pow _ _ 2)
  have hR_abs : |dotProduct x.ofLp (blockDiagWeight N (symmROfParam δ.ofLp) *ᵥ x.ofLp)| ≤
      (m : ℝ) * ‖δ‖ * ‖x‖ ^ 2 := by
    rw [← dotProduct_eq_norm_sq, dotProduct_blockDiagWeight_mulVec,
      ← sum_dotProduct_unstackSeq, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦
      abs_dotProduct_mulVec_le_card_mul_entry (symmROfParam δ.ofLp) (norm_nonneg δ)
        (abs_symmROfParam_le_norm δ) (unstackSeq x.ofLp t))
  have hQ_abs' : |dotProduct y.ofLp (blockDiagWeight N (symmQOfParam δ.ofLp) *ᵥ y.ofLp)| ≤
      (p : ℝ) * ‖δ‖ * (Matrix.spectralNorm K_f ^ 2 * ‖x‖ ^ 2) :=
    hQ_abs.trans (mul_le_mul_of_nonneg_left hy_norm (by positivity))
  change |dotProduct y.ofLp (blockDiagWeight N (symmQOfParam δ.ofLp) *ᵥ y.ofLp) + _| ≤ _
  refine (abs_add_le _ _).trans ?_; dsimp [C]; linarith

/-- Uniform inverse operator-norm bound $\|(H(\theta))^{-1} v\|_2 \le \underline{\varepsilon}^{-1}
\|v\|_2$ on `bilevelParamSet` for $0 < \underline{\varepsilon}$. -/
theorem norm_inv_bilevelHessianMat_toEuclideanLin_le {N m p : ℕ} {ε_low ε_high : ℝ}
    (hε : 0 < ε_low) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (v : EuclideanSpace ℝ (Fin N × Fin m)) :
    ‖((bilevelHessianMat K_f θ)⁻¹).toEuclideanLin v‖ ≤ ε_low⁻¹ * ‖v‖ :=
  norm_inv_toEuclideanLin_le_of_strong
    (isUnit_bilevelHessianMat K_f (bilevelParamSet_subset_posDefParamCone hε hθ)) hε
    (inner_bilevelHessianMat_ge hε K_f hθ) v

private lemma exists_ball_norm_inv_bilevelHessianMat_le {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    ∃ (r M : ℝ), 0 < r ∧ 0 ≤ M ∧ (∀ η ∈ Metric.ball θ r, η ∈ posDefParamCone p m ∧
      ∀ v : EuclideanSpace ℝ (Fin N × Fin m),
        ‖((bilevelHessianMat K_f η)⁻¹).toEuclideanLin v‖ ≤ M * ‖v‖) := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp (isOpen_posDefParamCone p m) θ hθ
  by_cases hm : m = 0
  · refine ⟨r₀, 0, hr₀, le_rfl, fun η hη ↦ ⟨hball₀ hη, fun v ↦ ?_⟩⟩
    subst hm; simp [Subsingleton.elim v 0]
  · let _hm : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    have hθm := mem_posDefParamCone_iff.mp hθ
    let lam := minPosDefEigenvalue hθm.2
    have hlam : 0 < lam := minPosDefEigenvalue_pos hθm.2
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    let r := min r₀ (lam / (2 * (m : ℝ)))
    refine ⟨r, (lam / 2)⁻¹, lt_min hr₀ (div_pos hlam (by positivity)),
      inv_nonneg.mpr (half_pos hlam).le, fun η hη ↦ ?_⟩
    have hη_cone : η ∈ posDefParamCone p m := hball₀ (Metric.ball_subset_ball (min_le_left _ _) hη)
    refine ⟨hη_cone, fun v ↦ norm_inv_toEuclideanLin_le_of_strong
      (isUnit_bilevelHessianMat K_f hη_cone) (half_pos hlam) (fun u ↦ ?_) v⟩
    rw [inner_toEuclideanLin_eq_dotProduct, bilevelHessianMat_eq, Matrix.add_mulVec, dotProduct_add]
    have hQ_nn : 0 ≤ dotProduct u.ofLp
        ((K_fᵀ * blockDiagWeight N (symmQOfParam η.ofLp) * K_f) *ᵥ u.ofLp) := by
      have hpsd : (K_fᵀ * blockDiagWeight N (symmQOfParam η.ofLp) * K_f).PosSemidef := by
        simpa using
          (posSemidef_blockDiagWeight N
            (mem_posDefParamCone_iff.mp hη_cone).1.posSemidef).conjTranspose_mul_mul_same K_f
      simpa using hpsd.dotProduct_mulVec_nonneg u.ofLp
    have hRη : symmROfParam η.ofLp = symmROfParam θ.ofLp + symmROfParam (η - θ).ofLp := by
      rw [← symmROfParam_add]; congr 1; ext x; simp
    have hdist : ‖η - θ‖ ≤ lam / (2 * (m : ℝ)) := by
      rw [Metric.mem_ball, dist_eq_norm] at hη; exact hη.le.trans (min_le_right _ _)
    have hR_low : (lam / 2) * dotProduct u.ofLp u.ofLp ≤
        dotProduct u.ofLp (blockDiagWeight N (symmROfParam η.ofLp) *ᵥ u.ofLp) := by
      rw [dotProduct_blockDiagWeight_mulVec, ← sum_dotProduct_unstackSeq, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [hRη, Matrix.add_mulVec, dotProduct_add]
      have hpert := abs_dotProduct_mulVec_le_card_mul_entry (symmROfParam (η - θ).ofLp)
        (div_nonneg hlam.le (by positivity))
        (fun i j ↦ (abs_symmROfParam_le_norm (η - θ) i j).trans hdist) (unstackSeq u.ofLp t)
      have hprod : (m : ℝ) * (lam / (2 * (m : ℝ))) = lam / 2 := by field_simp
      rw [hprod] at hpert
      linarith [(posDef_quad_bounds hθm.2 (unstackSeq u.ofLp t)).1, (abs_le.mp hpert).1]
    rw [← dotProduct_eq_norm_sq]; linarith

/-- Closed-form unique lower-level optimal control input
$u^*_\theta = -(K_f^T \mathcal{Q}(\theta) K_f + \mathcal{R}(\theta))^{-1}
K_f^T \mathcal{Q}(\theta) K_p z_{\mathrm{ini}}$ in Euclidean input space. -/
noncomputable def innerOptInput {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    EuclideanSpace ℝ (Fin N × Fin m) :=
  WithLp.toLp 2 (-((bilevelHessianMat K_f θ)⁻¹ *ᵥ
    (K_fᵀ *ᵥ (blockDiagWeight N (symmQOfParam θ.ofLp) *ᵥ (K_p *ᵥ z_ini)))))

/-- Unapplied definitional unfolding of `innerOptInput`. -/
theorem innerOptInput_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) :
    innerOptInput K_p K_f z_ini = fun θ ↦ WithLp.toLp 2 (-((bilevelHessianMat K_f θ)⁻¹ *ᵥ
      (K_fᵀ *ᵥ (blockDiagWeight N (symmQOfParam θ.ofLp) *ᵥ (K_p *ᵥ z_ini))))) := by rfl

/-- Applied definitional unfolding of `innerOptInput`. -/
theorem innerOptInput_eq {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    innerOptInput K_p K_f z_ini θ = WithLp.toLp 2 (-((bilevelHessianMat K_f θ)⁻¹ *ᵥ
      (K_fᵀ *ᵥ (blockDiagWeight N (symmQOfParam θ.ofLp) *ᵥ (K_p *ᵥ z_ini))))) := by rfl

@[simp, grind =] theorem innerOptInput_apply {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (q : Fin N × Fin m) :
    (innerOptInput K_p K_f z_ini θ).ofLp q = -(((bilevelHessianMat K_f θ)⁻¹ *ᵥ
      (K_fᵀ *ᵥ (blockDiagWeight N (symmQOfParam θ.ofLp) *ᵥ (K_p *ᵥ z_ini)))) q) := by rfl

/-- Lower-level KKT stationarity `simplifiedResidual Q(θ) R(θ) K_p K_f z_ini u*_θ = 0` on
`posDefParamCone p m`. -/
theorem simplifiedResidual_innerOptInput_eq_zero {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini
      (innerOptInput K_p K_f z_ini θ).ofLp = 0 := by
  rw [simplifiedResidual_def, ← bilevelHessianMat_def,
    (isSymm_blockDiagWeight N (isSymm_symmQOfParam θ.ofLp)).eq]
  change bilevelHessianMat K_f θ *ᵥ (-((bilevelHessianMat K_f θ)⁻¹ *ᵥ
      (K_fᵀ *ᵥ (blockDiagWeight N (symmQOfParam θ.ofLp) *ᵥ (K_p *ᵥ z_ini))))) + _ = 0
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, mul_inv_bilevelHessianMat K_f hθ,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]

/-- Regressor kernel identity $\tilde{\Phi}(u^*_\theta) \theta = 0$ on `posDefParamCone p m`. -/
theorem simplifiedPhiMatrix_mulVec_innerOptInput_eq_zero {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp *ᵥ θ.ofLp = 0 := by
  rw [simplifiedPhiMatrix_mulVec]; exact simplifiedResidual_innerOptInput_eq_zero K_p K_f z_ini hθ

/-- Unique lower-level optimality characterization: for $\theta \in \mathrm{posDefParamCone}$,
$u$ minimizes the unconstrained LQ cost if and only if $u = u^*_\theta$. -/
theorem isSimplifiedLQOptimal_iff_eq_innerOptInput {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) (u : Fin N × Fin m → ℝ) :
    IsSimplifiedLQOptimal (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini u ↔
      WithLp.toLp 2 u = innerOptInput K_p K_f z_ini θ := by
  have hθm := mem_posDefParamCone_iff.mp hθ
  rw [isSimplifiedLQOptimal_iff_eq_neg_inv_mulVec hθm.1.posSemidef hθm.2 K_p K_f z_ini u,
    innerOptInput_eq, ← bilevelHessianMat_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact ⟨fun h ↦ congrArg (WithLp.toLp 2) h, fun h ↦ congrArg WithLp.ofLp h⟩

/-- `innerOptInput K_p K_f z_ini θ` is optimal for the lower-level LQ problem whenever
$\theta \in \mathrm{posDefParamCone}$. -/
theorem isSimplifiedLQOptimal_innerOptInput {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    IsSimplifiedLQOptimal (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini
      (innerOptInput K_p K_f z_ini θ).ofLp :=
  (isSimplifiedLQOptimal_iff_eq_innerOptInput K_p K_f z_ini hθ _).mpr (WithLp.toLp_ofLp 2 _)

/-- Exact expert match: if $\tilde{u}$ satisfies the simplified KKT residual equation at
$\theta \in \mathrm{posDefParamCone}$, then $u^*_\theta = \tilde{u}$. -/
theorem innerOptInput_eq_of_simplifiedResidual_eq_zero {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} {K_p : Matrix (Fin N × Fin p) ι_ini ℝ}
    {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ} {z_ini : ι_ini → ℝ}
    {u_tilde : Fin N × Fin m → ℝ}
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m)
    (hres : simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini
      u_tilde = 0) :
    innerOptInput K_p K_f z_ini θ = WithLp.toLp 2 u_tilde := by
  have hθm := mem_posDefParamCone_iff.mp hθ
  have hopt := (isSimplifiedLQOptimal_iff_simplifiedResidual_eq_zero
    hθm.1.posSemidef hθm.2.posSemidef K_p K_f z_ini u_tilde).mpr hres
  exact ((isSimplifiedLQOptimal_iff_eq_innerOptInput K_p K_f z_ini hθ u_tilde).mp hopt).symm

/-- Closure of `posDefParamCone p m` under positive scalar multiplication. -/
theorem posDefParamCone_smul_mem {p m : ℕ}
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) {α : ℝ} (hα : 0 < α) : α • θ ∈ posDefParamCone p m := by
  have hθm := mem_posDefParamCone_iff.mp hθ
  rw [mem_posDefParamCone_iff]
  change (symmQOfParam (α • θ.ofLp)).PosDef ∧ (symmROfParam (α • θ.ofLp)).PosDef
  rw [symmQOfParam_smul, symmROfParam_smul]; exact ⟨hθm.1.smul hα, hθm.2.smul hα⟩

/-- Positive scale invariance $u^*_{\alpha \theta} = u^*_\theta$ for $\alpha > 0$ and
$\theta \in \mathrm{posDefParamCone}$. -/
theorem innerOptInput_smul_pos {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) {α : ℝ} (hα : 0 < α) :
    innerOptInput K_p K_f z_ini (α • θ) = innerOptInput K_p K_f z_ini θ := by
  refine (innerOptInput_eq_of_simplifiedResidual_eq_zero
    (posDefParamCone_smul_mem hθ hα) ?_).trans (WithLp.toLp_ofLp 2 _)
  have h0 := simplifiedResidual_innerOptInput_eq_zero K_p K_f z_ini hθ
  rw [simplifiedResidual_of_isSymm (isSymm_symmQOfParam (α • θ).ofLp)]
  rw [simplifiedResidual_of_isSymm (isSymm_symmQOfParam θ.ofLp)] at h0
  change blockDiagWeight N (symmROfParam (α • θ.ofLp)) *ᵥ _ +
      K_fᵀ *ᵥ (blockDiagWeight N (symmQOfParam (α • θ.ofLp)) *ᵥ _) = 0
  rw [symmROfParam_smul, symmQOfParam_smul, blockDiagWeight_smul, blockDiagWeight_smul,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, ← smul_add, h0, smul_zero]

/-- Uniform Euclidean norm bound on `innerOptInput` over `bilevelParamSet`. -/
theorem norm_innerOptInput_le {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) :
    ‖innerOptInput K_p K_f z_ini θ‖ ≤
      ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖ := by
  by_cases hm : m = 0
  · subst hm
    have hu0 : innerOptInput K_p K_f z_ini θ = 0 := Subsingleton.elim _ 0
    have hK0 : K_f = 0 := by ext r ⟨_, j⟩; exact Fin.elim0 j
    rw [hu0, hK0, norm_zero, Matrix.spectralNorm_zero, mul_zero, zero_mul]
  · have hθm := mem_bilevelParamSet_iff.mp hθ
    obtain ⟨hlR, huR⟩ := loewner_iff_dotProduct (isSymm_symmROfParam θ.ofLp) ε_low ε_high
    have hε_high_pos : 0 < ε_high := by
      let e0 : Fin m → ℝ := Pi.single ⟨0, Nat.pos_of_ne_zero hm⟩ 1
      have he0 : dotProduct e0 e0 = 1 := by simp [e0]
      have h1 := hlR.mp hθm.2.2.1 e0; have h2 := huR.mp hθm.2.2.2 e0
      rw [he0, mul_one] at h1 h2; linarith
    let y0 : EuclideanSpace ℝ (Fin N × Fin p) := WithLp.toLp 2 (K_p *ᵥ z_ini)
    let w : EuclideanSpace ℝ (Fin N × Fin p) :=
      (blockDiagWeight N (symmQOfParam θ.ofLp)).toEuclideanLin y0
    let v : EuclideanSpace ℝ (Fin N × Fin m) := (K_fᵀ).toEuclideanLin w
    have heq : innerOptInput K_p K_f z_ini θ = -((bilevelHessianMat K_f θ)⁻¹).toEuclideanLin v :=
      by rw [innerOptInput_eq, WithLp.toLp_neg]; rfl
    rw [heq, norm_neg]
    have h1 := norm_inv_bilevelHessianMat_toEuclideanLin_le hε K_f hθ v
    have h2 : ‖v‖ ≤ Matrix.spectralNorm K_f * ‖w‖ := by
      simpa [v, Matrix.spectralNorm_transpose] using
        Matrix.norm_toEuclideanLin_le_spectralNorm K_fᵀ w
    have hcone := mem_posDefParamCone_iff.mp (bilevelParamSet_subset_posDefParamCone hε hθ)
    obtain ⟨_, huQ⟩ := loewner_iff_dotProduct (isSymm_symmQOfParam θ.ofLp) ε_low ε_high
    have h3 : ‖w‖ ≤ ε_high * ‖y0‖ := by
      refine norm_toEuclideanLin_le_of_quad_abs_le
        (isSymm_blockDiagWeight N (isSymm_symmQOfParam θ.ofLp)) hε_high_pos.le (fun y ↦ ?_) y0
      rw [inner_toEuclideanLin_eq_dotProduct]
      have hnn : 0 ≤ dotProduct y.ofLp (blockDiagWeight N (symmQOfParam θ.ofLp) *ᵥ y.ofLp) := by
        simpa using (posSemidef_blockDiagWeight N hcone.1.posSemidef).dotProduct_mulVec_nonneg
          y.ofLp
      have hup : dotProduct y.ofLp (blockDiagWeight N (symmQOfParam θ.ofLp) *ᵥ y.ofLp) ≤
          ε_high * ‖y‖ ^ 2 := by
        rw [← dotProduct_eq_norm_sq, dotProduct_blockDiagWeight_mulVec,
          ← sum_dotProduct_unstackSeq, Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ ↦ huQ.mp hθm.2.1 (unstackSeq y.ofLp t)
      exact abs_le.mpr ⟨by linarith [mul_nonneg hε_high_pos.le (sq_nonneg ‖y‖)], hup⟩
    calc ‖((bilevelHessianMat K_f θ)⁻¹).toEuclideanLin v‖ ≤ ε_low⁻¹ * ‖v‖ := h1
      _ ≤ ε_low⁻¹ * (Matrix.spectralNorm K_f * (ε_high * ‖y0‖)) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
          (Matrix.spectralNorm_nonneg K_f))) (inv_nonneg.mpr hε.le)
      _ = ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f * ‖y0‖ := by ring

/-- Exact finite-difference perturbation identity
$u^*_\eta - u^*_\theta = -(H(\eta))^{-1} \tilde{\Phi}(u^*_\theta) (\eta - \theta)$ for
$\theta, \eta \in \mathrm{posDefParamCone}$. -/
theorem innerOptInput_sub_eq {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ η : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) (hη : η ∈ posDefParamCone p m) :
    innerOptInput K_p K_f z_ini η - innerOptInput K_p K_f z_ini θ =
      -((bilevelHessianMat K_f η)⁻¹).toEuclideanLin
        ((simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp).toEuclideanLin
          (η - θ)) := by
  let uθ := (innerOptInput K_p K_f z_ini θ).ofLp
  let uη := (innerOptInput K_p K_f z_ini η).ofLp
  have hres_η := simplifiedResidual_innerOptInput_eq_zero K_p K_f z_ini hη
  have hphi_θ := simplifiedPhiMatrix_mulVec_innerOptInput_eq_zero K_p K_f z_ini hθ
  have hphi_sub : simplifiedPhiMatrix K_p K_f z_ini uθ *ᵥ (η - θ).ofLp =
      simplifiedResidual (symmQOfParam η.ofLp) (symmROfParam η.ofLp) K_p K_f z_ini uθ := by
    change simplifiedPhiMatrix K_p K_f z_ini uθ *ᵥ (η.ofLp - θ.ofLp) = _
    rw [Matrix.mulVec_sub, hphi_θ, sub_zero, simplifiedPhiMatrix_mulVec]
  have hdiff : bilevelHessianMat K_f η *ᵥ (uη - uθ) =
      -(simplifiedPhiMatrix K_p K_f z_ini uθ *ᵥ (η - θ).ofLp) := by
    rw [hphi_sub, simplifiedResidual_def, ← bilevelHessianMat_def]
    rw [simplifiedResidual_def, ← bilevelHessianMat_def] at hres_η
    rw [Matrix.mulVec_sub]; ext q; have hq := congrFun hres_η q
    simp only [Pi.add_apply, Pi.zero_apply] at hq
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; linarith
  ext q
  change (uη - uθ) q = -(((bilevelHessianMat K_f η)⁻¹ *ᵥ
    (simplifiedPhiMatrix K_p K_f z_ini uθ *ᵥ (η - θ).ofLp)) q)
  have hmul := congrArg ((bilevelHessianMat K_f η)⁻¹ *ᵥ ·) hdiff
  rw [Matrix.mulVec_mulVec, inv_mul_bilevelHessianMat K_f hη, Matrix.one_mulVec,
    Matrix.mulVec_neg] at hmul
  exact congrFun hmul q

/-- Upper-level imitation-learning objective $\mathcal{S}(\theta) = \|\tilde{u} - u^*_\theta\|_2^2$
of the bilevel inverse optimal control problem. -/
noncomputable def bilevelObjective {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) : ℝ :=
  ‖WithLp.toLp 2 u_tilde - innerOptInput K_p K_f z_ini θ‖ ^ 2

/-- Unapplied definitional unfolding of `bilevelObjective`. -/
theorem bilevelObjective_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    bilevelObjective K_p K_f z_ini u_tilde =
      fun θ ↦ ‖WithLp.toLp 2 u_tilde - innerOptInput K_p K_f z_ini θ‖ ^ 2 := by rfl

@[simp, grind =] theorem bilevelObjective_apply {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bilevelObjective K_p K_f z_ini u_tilde θ =
      ‖WithLp.toLp 2 u_tilde - innerOptInput K_p K_f z_ini θ‖ ^ 2 := by rfl

/-- Nonnegativity of `bilevelObjective`. -/
theorem bilevelObjective_nonneg {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    0 ≤ bilevelObjective K_p K_f z_ini u_tilde θ := sq_nonneg _

/-- Zero-loss characterization $\mathcal{S}(\theta) = 0 \iff u^*_\theta = \tilde{u}$. -/
theorem bilevelObjective_eq_zero_iff {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bilevelObjective K_p K_f z_ini u_tilde θ = 0 ↔
      innerOptInput K_p K_f z_ini θ = WithLp.toLp 2 u_tilde := by
  rw [bilevelObjective_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- Equivalence between zero upper-level loss $\mathcal{S}(\theta) = 0$ and zero lower-level KKT
residual at $\tilde{u}$ for $\theta \in \mathrm{posDefParamCone}$. -/
theorem bilevelObjective_eq_zero_iff_simplifiedResidual_eq_zero {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    bilevelObjective K_p K_f z_ini u_tilde θ = 0 ↔
      simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini u_tilde = 0 := by
  have hθm := mem_posDefParamCone_iff.mp hθ
  rw [bilevelObjective_eq_zero_iff, eq_comm,
    ← isSimplifiedLQOptimal_iff_eq_innerOptInput K_p K_f z_ini hθ u_tilde,
    isSimplifiedLQOptimal_iff_simplifiedResidual_eq_zero hθm.1.posSemidef hθm.2.posSemidef]

/-- Positive scale invariance $\mathcal{S}(\alpha \theta) = \mathcal{S}(\theta)$ for $\alpha > 0$
and $\theta \in \mathrm{posDefParamCone}$. -/
theorem bilevelObjective_smul_pos {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) {α : ℝ} (hα : 0 < α) :
    bilevelObjective K_p K_f z_ini u_tilde (α • θ) =
      bilevelObjective K_p K_f z_ini u_tilde θ := by
  rw [bilevelObjective_apply, innerOptInput_smul_pos K_p K_f z_ini hθ hα, bilevelObjective_apply]

/-! ### 3. Implicit Differentiation and Exact Euclidean Hypergradient -/

/-- Implicit Fréchet derivative operator
$\nabla_\theta u^*_\theta = -(K_f^T \mathcal{Q}(\theta) K_f + \mathcal{R}(\theta))^{-1}
\tilde{\Phi}(u^*_\theta)$ of the lower-level optimal control map at $\theta$. -/
noncomputable def innerOptJacobian {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) →L[ℝ]
      EuclideanSpace ℝ (Fin N × Fin m) :=
  LinearMap.toContinuousLinearMap ((-((bilevelHessianMat K_f θ)⁻¹ *
    simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp)).toEuclideanLin)

/-- Definitional unfolding of `innerOptJacobian`. -/
theorem innerOptJacobian_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    innerOptJacobian K_p K_f z_ini θ = LinearMap.toContinuousLinearMap
      ((-((bilevelHessianMat K_f θ)⁻¹ * simplifiedPhiMatrix K_p K_f z_ini
        (innerOptInput K_p K_f z_ini θ).ofLp)).toEuclideanLin) := by rfl

/-- Factored Euclidean linear action of `innerOptJacobian` on a parameter perturbation $\delta$. -/
theorem innerOptJacobian_apply_eq {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    innerOptJacobian K_p K_f z_ini θ δ = -((bilevelHessianMat K_f θ)⁻¹).toEuclideanLin
      ((simplifiedPhiMatrix K_p K_f z_ini
        (innerOptInput K_p K_f z_ini θ).ofLp).toEuclideanLin δ) := by
  ext q
  change ((-((bilevelHessianMat K_f θ)⁻¹ *
      simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp)) *ᵥ δ.ofLp) q =
    -(((bilevelHessianMat K_f θ)⁻¹ *ᵥ
      (simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp *ᵥ δ.ofLp)) q)
  rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]; rfl

@[simp, grind =] theorem innerOptJacobian_apply {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (q : Fin N × Fin m) :
    (innerOptJacobian K_p K_f z_ini θ δ).ofLp q =
      -(((bilevelHessianMat K_f θ)⁻¹ *ᵥ
        (simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp *ᵥ δ.ofLp)) q) :=
  congrArg (fun v ↦ v.ofLp q) (innerOptJacobian_apply_eq K_p K_f z_ini θ δ)

/-- Radial kernel property $\nabla_\theta u^*_\theta(\theta) = 0$ on `posDefParamCone p m`. -/
theorem innerOptJacobian_self_eq_zero {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) : innerOptJacobian K_p K_f z_ini θ θ = 0 := by
  ext q
  rw [innerOptJacobian_apply, simplifiedPhiMatrix_mulVec_innerOptInput_eq_zero K_p K_f z_ini hθ,
    Matrix.mulVec_zero, Pi.zero_apply, neg_zero]; rfl

/-- Implicit Fréchet differentiability of the lower-level optimal control map
$\theta \mapsto u^*_\theta$ at every $\theta \in \mathrm{posDefParamCone}$. -/
theorem hasFDerivAt_innerOptInput {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    HasFDerivAt (innerOptInput K_p K_f z_ini) (innerOptJacobian K_p K_f z_ini θ) θ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨r, M, hr, hM, hball⟩ := exists_ball_norm_inv_bilevelHessianMat_le K_f hθ
  let Φθ := simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp
  let Hθ_inv := (bilevelHessianMat K_f θ)⁻¹
  let C_H : ℝ := (p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)
  have hC_H : 0 ≤ C_H :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _)) (Nat.cast_nonneg m)
  let K : ℝ := M * C_H * Matrix.spectralNorm Hθ_inv * Matrix.spectralNorm Φθ
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg hM hC_H)
    (Matrix.spectralNorm_nonneg Hθ_inv)) (Matrix.spectralNorm_nonneg Φθ)
  have hK1 : 0 < K + 1 := add_pos_of_nonneg_of_pos hK zero_lt_one
  filter_upwards [Metric.ball_mem_nhds
    (0 : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (lt_min hr (div_pos hc hK1))] with δ hδ
  rw [Metric.mem_ball, dist_zero_right] at hδ
  have hη_ball : θ + δ ∈ Metric.ball θ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hδ.trans_le (min_le_left _ _)
  obtain ⟨hη_cone, hinv_η⟩ := hball (θ + δ) hη_ball
  let v : EuclideanSpace ℝ (Fin N × Fin m) := Φθ.toEuclideanLin δ
  let w : EuclideanSpace ℝ (Fin N × Fin m) := Hθ_inv.toEuclideanLin v
  have hrem_eq : innerOptInput K_p K_f z_ini (θ + δ) - innerOptInput K_p K_f z_ini θ -
      innerOptJacobian K_p K_f z_ini θ δ =
      ((bilevelHessianMat K_f (θ + δ))⁻¹).toEuclideanLin
        ((bilevelHessianMat K_f δ).toEuclideanLin w) := by
    rw [innerOptInput_sub_eq K_p K_f z_ini hθ hη_cone, add_sub_cancel_left,
      innerOptJacobian_apply_eq, sub_neg_eq_add, add_comm]
    have hHw : (bilevelHessianMat K_f θ).toEuclideanLin w = v := by
      ext q; change (bilevelHessianMat K_f θ *ᵥ (Hθ_inv *ᵥ v.ofLp)) q = v.ofLp q
      rw [Matrix.mulVec_mulVec, mul_inv_bilevelHessianMat K_f hθ, Matrix.one_mulVec]
    have hηw : ((bilevelHessianMat K_f (θ + δ))⁻¹).toEuclideanLin
        ((bilevelHessianMat K_f (θ + δ)).toEuclideanLin w) = w := by
      ext q; change ((bilevelHessianMat K_f (θ + δ))⁻¹ *ᵥ
        (bilevelHessianMat K_f (θ + δ) *ᵥ w.ofLp)) q = w.ofLp q
      rw [Matrix.mulVec_mulVec, inv_mul_bilevelHessianMat K_f hη_cone, Matrix.one_mulVec]
    have hsubH : (bilevelHessianMat K_f (θ + δ)).toEuclideanLin w -
        (bilevelHessianMat K_f θ).toEuclideanLin w =
        (bilevelHessianMat K_f δ).toEuclideanLin w := by
      ext q; change (bilevelHessianMat K_f (θ + δ) *ᵥ w.ofLp -
        bilevelHessianMat K_f θ *ᵥ w.ofLp) q = (bilevelHessianMat K_f δ *ᵥ w.ofLp) q
      rw [← Matrix.sub_mulVec, ← bilevelHessianMat_sub, add_sub_cancel_left]
    change w - ((bilevelHessianMat K_f (θ + δ))⁻¹).toEuclideanLin v = _
    rw [← hHw, ← hsubH, map_sub, hηw]
  rw [hrem_eq]
  have hw_le : ‖w‖ ≤ (Matrix.spectralNorm Hθ_inv * Matrix.spectralNorm Φθ) * ‖δ‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm Hθ_inv v).trans
      ((mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm Φθ δ)
        (Matrix.spectralNorm_nonneg Hθ_inv)).trans_eq (mul_assoc _ _ _).symm)
  have h1 : ‖((bilevelHessianMat K_f (θ + δ))⁻¹).toEuclideanLin
      ((bilevelHessianMat K_f δ).toEuclideanLin w)‖ ≤ (K * ‖δ‖) * ‖δ‖ := by
    calc ‖((bilevelHessianMat K_f (θ + δ))⁻¹).toEuclideanLin
            ((bilevelHessianMat K_f δ).toEuclideanLin w)‖
        ≤ M * ‖(bilevelHessianMat K_f δ).toEuclideanLin w‖ := hinv_η _
      _ ≤ M * (C_H * ‖δ‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (norm_bilevelHessianMat_toEuclideanLin_le_of_norm K_f δ w) hM
      _ ≤ M * (C_H * ‖δ‖ * ((Matrix.spectralNorm Hθ_inv * Matrix.spectralNorm Φθ) * ‖δ‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw_le (mul_nonneg hC_H (norm_nonneg δ))) hM
      _ = (K * ‖δ‖) * ‖δ‖ := by dsimp [K]; ring
  have h2 : K * ‖δ‖ ≤ c := by
    have hlt := ((lt_div_iff₀' hK1).mp (hδ.trans_le (min_le_right _ _))).le
    nlinarith [norm_nonneg δ]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg δ))

/-- Continuity of `innerOptInput` at every point of `posDefParamCone p m`. -/
theorem continuousAt_innerOptInput {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) : ContinuousAt (innerOptInput K_p K_f z_ini) θ :=
  (hasFDerivAt_innerOptInput K_p K_f z_ini hθ).continuousAt

/-- Continuity of `bilevelObjective` on `bilevelParamSet` when $0 < \underline{\varepsilon}$. -/
theorem continuousOn_bilevelObjective {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    ContinuousOn (bilevelObjective K_p K_f z_ini u_tilde) (bilevelParamSet p m ε_low ε_high) := by
  intro θ hθ
  have hcont := continuousAt_innerOptInput K_p K_f z_ini
    (bilevelParamSet_subset_posDefParamCone hε hθ)
  exact ((continuousAt_const.sub hcont).norm.pow 2).continuousWithinAt

/-- Existence of a global minimizer of `bilevelObjective` over the compact parameter set
`bilevelParamSet` whenever $0 < \underline{\varepsilon} \le \bar{\varepsilon}$. -/
theorem exists_bilevelGlobalMin {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    ∃ θ_star ∈ bilevelParamSet p m ε_low ε_high,
      ∀ θ ∈ bilevelParamSet p m ε_low ε_high,
        bilevelObjective K_p K_f z_ini u_tilde θ_star ≤
          bilevelObjective K_p K_f z_ini u_tilde θ :=
  (isCompact_bilevelParamSet p m ε_low ε_high).exists_isMinOn (bilevelParamSet_nonempty hle)
    (continuousOn_bilevelObjective hε K_p K_f z_ini u_tilde)

/-- Exact Euclidean hypergradient
$\nabla \mathcal{S}(\theta) = 2 \tilde{\Phi}(u^*_\theta)^T
(K_f^T \mathcal{Q}(\theta) K_f + \mathcal{R}(\theta))^{-1} (\tilde{u} - u^*_\theta)$
of the bilevel imitation-learning objective. -/
noncomputable def bilevelGrad {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :=
  WithLp.toLp 2 ((2 : ℝ) •
    ((simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp)ᵀ *ᵥ
      ((bilevelHessianMat K_f θ)⁻¹ *ᵥ (u_tilde - (innerOptInput K_p K_f z_ini θ).ofLp))))

/-- Unapplied definitional unfolding of `bilevelGrad`. -/
theorem bilevelGrad_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    bilevelGrad K_p K_f z_ini u_tilde = fun θ ↦ WithLp.toLp 2 ((2 : ℝ) •
      ((simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp)ᵀ *ᵥ
        ((bilevelHessianMat K_f θ)⁻¹ *ᵥ
          (u_tilde - (innerOptInput K_p K_f z_ini θ).ofLp)))) := by rfl

/-- Applied definitional unfolding of `bilevelGrad`. -/
theorem bilevelGrad_eq {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bilevelGrad K_p K_f z_ini u_tilde θ = WithLp.toLp 2 ((2 : ℝ) •
      ((simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp)ᵀ *ᵥ
        ((bilevelHessianMat K_f θ)⁻¹ *ᵥ
          (u_tilde - (innerOptInput K_p K_f z_ini θ).ofLp)))) := by rfl

@[simp, grind =] theorem bilevelGrad_apply {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (idx : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :
    (bilevelGrad K_p K_f z_ini u_tilde θ).ofLp idx =
      2 * (((simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp)ᵀ *ᵥ
        ((bilevelHessianMat K_f θ)⁻¹ *ᵥ
          (u_tilde - (innerOptInput K_p K_f z_ini θ).ofLp))) idx) := by rfl

/-- Adjoint directional identity
$\langle \nabla \mathcal{S}(\theta), \delta \rangle = -2 \langle \tilde{u} - u^*_\theta,
\nabla_\theta u^*_\theta(\delta) \rangle$. -/
theorem inner_bilevelGrad_eq {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    ⟪bilevelGrad K_p K_f z_ini u_tilde θ, δ⟫_ℝ =
      -2 * ⟪WithLp.toLp 2 u_tilde - innerOptInput K_p K_f z_ini θ,
        innerOptJacobian K_p K_f z_ini θ δ⟫_ℝ := by
  let Φθ := simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp
  let Hinv := (bilevelHessianMat K_f θ)⁻¹
  let e := u_tilde - (innerOptInput K_p K_f z_ini θ).ofLp
  rw [bilevelGrad_eq, innerOptJacobian_apply_eq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
  change dotProduct δ.ofLp ((2 : ℝ) • (Φθᵀ *ᵥ (Hinv *ᵥ e))) =
    -2 * dotProduct (-(Hinv *ᵥ (Φθ *ᵥ δ.ofLp))) e
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm δ.ofLp, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, dotProduct_comm (Hinv *ᵥ e), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (isSymm_inv_bilevelHessianMat K_f θ).eq, neg_dotProduct,
    dotProduct_comm (Hinv *ᵥ (Φθ *ᵥ δ.ofLp)) e]; ring

/-- Exact Euclidean gradient identity `HasGradientAt (bilevelObjective ...) (bilevelGrad ... θ) θ`
on `posDefParamCone p m`. -/
theorem hasGradientAt_bilevelObjective {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    HasGradientAt (bilevelObjective K_p K_f z_ini u_tilde)
      (bilevelGrad K_p K_f z_ini u_tilde θ) θ := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  let uθ := innerOptInput K_p K_f z_ini θ
  let eθ : EuclideanSpace ℝ (Fin N × Fin m) := WithLp.toLp 2 u_tilde - uθ
  let J := innerOptJacobian K_p K_f z_ini θ
  let Δu := fun δ ↦ innerOptInput K_p K_f z_ini (θ + δ) - uθ
  let rem := fun δ ↦ Δu δ - J δ
  have hexp : (fun δ ↦ bilevelObjective K_p K_f z_ini u_tilde (θ + δ) -
      bilevelObjective K_p K_f z_ini u_tilde θ -
      ⟪bilevelGrad K_p K_f z_ini u_tilde θ, δ⟫_ℝ) =
      fun δ ↦ -2 * ⟪eθ, rem δ⟫_ℝ + ‖Δu δ‖ ^ 2 := by
    ext δ
    have hsub : WithLp.toLp 2 u_tilde - innerOptInput K_p K_f z_ini (θ + δ) = eθ - Δu δ := by
      dsimp [eθ, Δu, uθ]; abel
    rw [bilevelObjective_apply, bilevelObjective_apply, hsub, norm_sub_sq_real,
      inner_bilevelGrad_eq]
    have h1 : ⟪eθ, rem δ⟫_ℝ = ⟪eθ, Δu δ⟫_ℝ - ⟪eθ, J δ⟫_ℝ := inner_sub_right _ _ _
    linarith
  rw [hexp, Asymptotics.isLittleO_iff]; intro c hc
  have hfd := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hasFDerivAt_innerOptInput K_p K_f z_ini hθ))
  have hc2 : 0 < c / 2 := half_pos hc
  have hden1 : 0 < 2 * ‖eθ‖ + 1 := by positivity
  have hden2 : 0 < (‖J‖ + 1) ^ 2 + 1 := by positivity
  filter_upwards [hfd (div_pos hc2 hden1), hfd zero_lt_one,
    Metric.ball_mem_nhds
      (0 : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
      (div_pos hc2 hden2)] with δ hrem1 hrem2 hball
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hterm1 : ‖-2 * ⟪eθ, rem δ⟫_ℝ‖ ≤ (c / 2) * ‖δ‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    have hcs : 2 * |⟪eθ, rem δ⟫_ℝ| ≤ 2 * ‖eθ‖ * ‖rem δ‖ := by
      nlinarith [abs_real_inner_le_norm eθ (rem δ)]
    have hm := mul_le_mul_of_nonneg_left hrem1 (by positivity : 0 ≤ 2 * ‖eθ‖)
    have hfrac : 2 * ‖eθ‖ * (c / 2 / (2 * ‖eθ‖ + 1)) ≤ c / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hden1]; nlinarith [norm_nonneg eθ]
    exact hcs.trans (hm.trans ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right hfrac (norm_nonneg δ))))
  have hΔu_norm : ‖Δu δ‖ ≤ (‖J‖ + 1) * ‖δ‖ := by
    have heq : Δu δ = J δ + rem δ := by dsimp [rem]; abel
    rw [heq]; calc ‖J δ + rem δ‖ ≤ ‖J δ‖ + ‖rem δ‖ := norm_add_le _ _
      _ ≤ ‖J‖ * ‖δ‖ + 1 * ‖δ‖ := add_le_add (J.le_opNorm δ) hrem2
      _ = (‖J‖ + 1) * ‖δ‖ := by ring
  have hterm2 : ‖‖Δu δ‖ ^ 2‖ ≤ (c / 2) * ‖δ‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq : ‖Δu δ‖ ^ 2 ≤ ((‖J‖ + 1) ^ 2 * ‖δ‖) * ‖δ‖ := by
      calc ‖Δu δ‖ ^ 2 ≤ ((‖J‖ + 1) * ‖δ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔu_norm 2
        _ = ((‖J‖ + 1) ^ 2 * ‖δ‖) * ‖δ‖ := by ring
    have hlt := ((lt_div_iff₀' hden2).mp hball).le
    have hcoef : (‖J‖ + 1) ^ 2 * ‖δ‖ ≤ c / 2 := by nlinarith [norm_nonneg δ]
    exact hsq.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg δ))
  calc ‖-2 * ⟪eθ, rem δ⟫_ℝ + ‖Δu δ‖ ^ 2‖ ≤ ‖-2 * ⟪eθ, rem δ⟫_ℝ‖ + ‖‖Δu δ‖ ^ 2‖ := norm_add_le _ _
    _ ≤ (c / 2) * ‖δ‖ + (c / 2) * ‖δ‖ := add_le_add hterm1 hterm2
    _ = c * ‖δ‖ := by ring

/-- Necessary and sufficient first-order stationarity characterization
$\nabla \mathcal{S}(\theta) = 0 \iff
\tilde{\Phi}(u^*_\theta)^T (H(\theta))^{-1} (\tilde{u} - u^*_\theta) = 0$. -/
theorem bilevelGrad_eq_zero_iff {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bilevelGrad K_p K_f z_ini u_tilde θ = 0 ↔
      (simplifiedPhiMatrix K_p K_f z_ini (innerOptInput K_p K_f z_ini θ).ofLp)ᵀ *ᵥ
        ((bilevelHessianMat K_f θ)⁻¹ *ᵥ
          (u_tilde - (innerOptInput K_p K_f z_ini θ).ofLp)) = 0 := by
  rw [bilevelGrad_eq, WithLp.toLp_smul, smul_eq_zero_iff_right two_ne_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by ext idx; exact congrFun h idx⟩

/-- Any parameter $\theta \in \mathrm{posDefParamCone}$ satisfying the simplified KKT residual
equation at $\tilde{u}$ is a stationary point $\nabla \mathcal{S}(\theta) = 0$ of the bilevel
objective. -/
theorem bilevelGrad_eq_zero_of_simplifiedResidual_eq_zero {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} {K_p : Matrix (Fin N × Fin p) ι_ini ℝ}
    {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ}
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m)
    (hres : simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini
      u_tilde = 0) :
    bilevelGrad K_p K_f z_ini u_tilde θ = 0 := by
  rw [bilevelGrad_eq_zero_iff, innerOptInput_eq_of_simplifiedResidual_eq_zero hθ hres]
  change _ *ᵥ (_ *ᵥ (u_tilde - u_tilde)) = 0; rw [sub_self, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Radial orthogonality $\langle \nabla \mathcal{S}(\theta), \theta \rangle = 0$ for every
$\theta \in \mathrm{posDefParamCone}$. -/
theorem inner_bilevelGrad_self_eq_zero {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    ⟪bilevelGrad K_p K_f z_ini u_tilde θ, θ⟫_ℝ = 0 := by
  rw [inner_bilevelGrad_eq, innerOptJacobian_self_eq_zero K_p K_f z_ini hθ, inner_zero_right,
    mul_zero]

/-- Positive degree-$(-1)$ homogeneous scaling
$\nabla \mathcal{S}(\alpha \theta) = \alpha^{-1} \nabla \mathcal{S}(\theta)$ for $\alpha > 0$ and
$\theta \in \mathrm{posDefParamCone}$. -/
theorem bilevelGrad_smul_pos {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) {α : ℝ} (hα : 0 < α) :
    bilevelGrad K_p K_f z_ini u_tilde (α • θ) =
      α⁻¹ • bilevelGrad K_p K_f z_ini u_tilde θ := by
  have hinv_smul : (bilevelHessianMat K_f (α • θ))⁻¹ = α⁻¹ • (bilevelHessianMat K_f θ)⁻¹ := by
    have hmul1 : bilevelHessianMat K_f (α • θ) * (α⁻¹ • (bilevelHessianMat K_f θ)⁻¹) = 1 := by
      rw [bilevelHessianMat_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        inv_mul_cancel₀ hα.ne', one_smul, mul_inv_bilevelHessianMat K_f hθ]
    have hmul2 := congrArg ((bilevelHessianMat K_f (α • θ))⁻¹ * ·) hmul1
    rw [← Matrix.mul_assoc, inv_mul_bilevelHessianMat K_f (posDefParamCone_smul_mem hθ hα),
      Matrix.one_mul, Matrix.mul_one] at hmul2
    exact hmul2.symm
  rw [bilevelGrad_eq, bilevelGrad_eq, innerOptInput_smul_pos K_p K_f z_ini hθ hα, hinv_smul,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_comm (2 : ℝ) α⁻¹, WithLp.toLp_smul]

end Papers.arxiv_2409_10884
