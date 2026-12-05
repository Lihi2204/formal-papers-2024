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

import PaperLib.Analysis.Convex.SmoothMin
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Bilevel Smoothness, Strong Convexity, and Ghadimi–Wang Lipschitz Bounds

This module formalizes under standard Lean axioms the smoothness and regularity prerequisites for
the bi-level inverse optimal control problem (`arXiv:2409.10884`):
1. Uniform lower-level strong convexity ($\mu_j = 2 \underline{\varepsilon}$), smoothness
   ($L_u = 2 \bar{\varepsilon} (\|K_f\|_2^2 + 1)$), mixed-derivative operator-norm bounds
   ($C_{j_{u\theta}}$, $L_{j_{u\theta}}$), Hessian Lipschitz continuity ($L_{j_{uu}}$), and
   Lipschitz continuity of $u^*_\theta$ on `bilevelParamSet`.
2. Ghadimi–Wang Lipschitz smoothness of the hypergradient $\nabla \mathcal{S}$ with the explicit
   constant $L_s$ (`ghadimiLipschitzConst`), together with the convex smooth descent inequality
   on `bilevelParamSet`.

## Main declarations

* `Papers.arxiv_2409_10884.innerGrad`, `Papers.arxiv_2409_10884.hasGradientAt_innerCost`,
  `Papers.arxiv_2409_10884.innerGrad_sub_eq`,
  `Papers.arxiv_2409_10884.innerGrad_eq_two_smul_hessian_sub`.
* `Papers.arxiv_2409_10884.upperLossGrad`,
  `Papers.arxiv_2409_10884.innerStrongConvexityConst`,
  `Papers.arxiv_2409_10884.innerSmoothnessConst`,
  `Papers.arxiv_2409_10884.inner_innerGrad_sub_ge`,
  `Papers.arxiv_2409_10884.norm_innerGrad_sub_le`.
* `Papers.arxiv_2409_10884.hessianLipschitzConst`,
  `Papers.arxiv_2409_10884.innerOptRadius`,
  `Papers.arxiv_2409_10884.upperLossGradBound`,
  `Papers.arxiv_2409_10884.mixedGradNormBound`,
  `Papers.arxiv_2409_10884.norm_innerOptInput_sub_le`.
* `Papers.arxiv_2409_10884.ghadimiBarC`, `Papers.arxiv_2409_10884.ghadimiLipschitzConst`,
  `Papers.arxiv_2409_10884.bilevelGradLipschitzConst`,
  `Papers.arxiv_2409_10884.norm_bilevelGrad_sub_le_ghadimiLipschitzConst_of_bounds`,
  `Papers.arxiv_2409_10884.norm_bilevelGrad_sub_le_ghadimiLipschitzConst`,
  `Papers.arxiv_2409_10884.continuousOn_bilevelGrad`,
  `Papers.arxiv_2409_10884.bilevelObjective_descent_le_of_lip`,
  `Papers.arxiv_2409_10884.bilevelObjective_descent_le`.

## Source correspondence

Corresponds to `main.tex` Appendix D (`\label{th-3-pf}`,
smoothness/strong-convexity/boundedness properties and Lemma 7 `\label{contin-s}`,
lines 1227–1245).
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2409_10884

/-! ### 1. Smoothness, Strong Convexity, and Operator-Norm Bounds on `bilevelParamSet` -/

private lemma sum_dotProduct_unstackSeq_local (N k : ℕ) (v : Fin N × Fin k → ℝ) :
    (∑ t : Fin N, dotProduct (unstackSeq v t) (unstackSeq v t)) = dotProduct v v := by
  simp [dotProduct, Fintype.sum_prod_type]

private lemma dotProduct_eq_norm_sq_local {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma inner_toEuclideanLin_eq_dotProduct_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = dotProduct x.ofLp (A *ᵥ x.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma norm_toEuclideanLin_le_of_quad_abs_le_local {ι : Type*} [Fintype ι] [DecidableEq ι]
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

private lemma norm_transpose_toEuclideanLin_le_of_norm_le {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix ι₁ ι₂ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ x : EuclideanSpace ℝ ι₂, ‖A.toEuclideanLin x‖ ≤ C * ‖x‖)
    (y : EuclideanSpace ℝ ι₁) : ‖(Aᵀ).toEuclideanLin y‖ ≤ C * ‖y‖ := by
  let w : EuclideanSpace ℝ ι₂ := (Aᵀ).toEuclideanLin y
  have hinner : ⟪w, w⟫_ℝ = ⟪y, A.toEuclideanLin w⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change dotProduct w.ofLp (Aᵀ *ᵥ y.ofLp) = dotProduct (A *ᵥ w.ofLp) y.ofLp
    rw [Matrix.mulVec_transpose, dotProduct_comm w.ofLp, ← Matrix.dotProduct_mulVec,
      dotProduct_comm]
  have hsq : ‖w‖ ^ 2 ≤ C * ‖y‖ * ‖w‖ := by
    rw [← real_inner_self_eq_norm_sq, hinner]
    calc ⟪y, A.toEuclideanLin w⟫_ℝ
        ≤ ‖y‖ * ‖A.toEuclideanLin w‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (C * ‖w‖) := mul_le_mul_of_nonneg_left (hA w) (norm_nonneg y)
      _ = C * ‖y‖ * ‖w‖ := by ring
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · rw [← hw0]; exact mul_nonneg hC (norm_nonneg y)
  · nlinarith

private lemma toEuclideanLin_smul_local {ι₁ ι₂ : Type*}
    [Fintype ι₂] [DecidableEq ι₂]
    (c : ℝ) (A : Matrix ι₁ ι₂ ℝ) (x : EuclideanSpace ℝ ι₂) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  rw [map_smul, LinearMap.smul_apply]

/-- Lower-level Euclidean gradient $\nabla_u J(u; \theta) = 2 \, \mathrm{simplifiedResidual}(
Q(\theta), R(\theta), K_p, K_f, z_{\mathrm{ini}}, u)$ of the unconstrained LQ cost. -/
noncomputable def innerGrad {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    EuclideanSpace ℝ (Fin N × Fin m) :=
  WithLp.toLp 2 ((2 : ℝ) •
    simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini u.ofLp)

/-- Unapplied definitional unfolding of `innerGrad`. -/
theorem innerGrad_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    innerGrad K_p K_f z_ini θ = fun u ↦ WithLp.toLp 2 ((2 : ℝ) •
      simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini u.ofLp) := by
  rfl

@[simp, grind =] theorem innerGrad_apply {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u : EuclideanSpace ℝ (Fin N × Fin m)) (q : Fin N × Fin m) :
    (innerGrad K_p K_f z_ini θ u).ofLp q =
      2 * simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini u.ofLp q :=
  by rfl

/-- Exact Euclidean gradient identity for the parameterized lower-level LQ cost $u \mapsto
J(u; \theta)$. -/
theorem hasGradientAt_innerCost {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    HasGradientAt
      (fun v : EuclideanSpace ℝ (Fin N × Fin m) ↦
        simplifiedLQCost (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp) K_p K_f z_ini v.ofLp)
      (innerGrad K_p K_f z_ini θ u) u :=
  hasGradientAt_simplifiedLQCost (isSymm_symmQOfParam θ.ofLp) (isSymm_symmROfParam θ.ofLp)
    K_p K_f z_ini u

/-- Affine difference formula $\nabla_u J(u_1; \theta) - \nabla_u J(u_2; \theta) =
2 H(\theta) (u_1 - u_2)$. -/
theorem innerGrad_sub_eq {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u₁ u₂ : EuclideanSpace ℝ (Fin N × Fin m)) :
    innerGrad K_p K_f z_ini θ u₁ - innerGrad K_p K_f z_ini θ u₂ =
      (2 : ℝ) • (bilevelHessianMat K_f θ).toEuclideanLin (u₁ - u₂) := by
  ext q
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, innerGrad_apply]
  change 2 * simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp)
        K_p K_f z_ini u₁.ofLp q -
      2 * simplifiedResidual (symmQOfParam θ.ofLp) (symmROfParam θ.ofLp)
        K_p K_f z_ini u₂.ofLp q =
    2 * (bilevelHessianMat K_f θ *ᵥ (u₁.ofLp - u₂.ofLp)) q
  rw [simplifiedResidual_def, simplifiedResidual_def, ← bilevelHessianMat_def, Matrix.mulVec_sub]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Stationarity $\nabla_u J(u^*_\theta; \theta) = 0$ at the lower-level minimizer on
`posDefParamCone`. -/
@[simp] theorem innerGrad_innerOptInput_eq_zero {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) :
    innerGrad K_p K_f z_ini θ (innerOptInput K_p K_f z_ini θ) = 0 := by
  ext q
  rw [innerGrad_apply, simplifiedResidual_innerOptInput_eq_zero K_p K_f z_ini hθ, Pi.zero_apply,
    mul_zero]
  rfl

/-- Centered Hessian identity $\nabla_u J(u; \theta) = 2 H(\theta) (u - u^*_\theta)$ on
`posDefParamCone`. -/
theorem innerGrad_eq_two_smul_hessian_sub {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ posDefParamCone p m) (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    innerGrad K_p K_f z_ini θ u =
      (2 : ℝ) • (bilevelHessianMat K_f θ).toEuclideanLin (u - innerOptInput K_p K_f z_ini θ) := by
  have h := innerGrad_sub_eq K_p K_f z_ini θ u (innerOptInput K_p K_f z_ini θ)
  rwa [innerGrad_innerOptInput_eq_zero K_p K_f z_ini hθ, sub_zero] at h

/-- Upper-level squared-error loss gradient $\nabla_u l(u) = 2 (u - \tilde{u})$ with respect to the
lower-level control input $u$. -/
noncomputable def upperLossGrad {N m : ℕ} (u_tilde : Fin N × Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin N × Fin m)) : EuclideanSpace ℝ (Fin N × Fin m) :=
  (2 : ℝ) • (u - WithLp.toLp 2 u_tilde)

/-- Unapplied definitional unfolding of `upperLossGrad`. -/
theorem upperLossGrad_def {N m : ℕ} (u_tilde : Fin N × Fin m → ℝ) :
    upperLossGrad u_tilde = fun u ↦ (2 : ℝ) • (u - WithLp.toLp 2 u_tilde) := by rfl

@[simp, grind =] theorem upperLossGrad_apply {N m : ℕ} (u_tilde : Fin N × Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin N × Fin m)) (q : Fin N × Fin m) :
    (upperLossGrad u_tilde u).ofLp q = 2 * (u.ofLp q - u_tilde q) := by rfl

/-- Exact 2-Lipschitz continuity of the upper-level loss gradient $\nabla_u l$ ($L_{l_u} = 2$). -/
theorem norm_upperLossGrad_sub_le {N m : ℕ} (u_tilde : Fin N × Fin m → ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin N × Fin m)) :
    ‖upperLossGrad u_tilde u₁ - upperLossGrad u_tilde u₂‖ ≤ 2 * ‖u₁ - u₂‖ := by
  have hsub : upperLossGrad u_tilde u₁ - upperLossGrad u_tilde u₂ = (2 : ℝ) • (u₁ - u₂) := by
    rw [upperLossGrad_def]; dsimp only; rw [← smul_sub, sub_sub_sub_cancel_right]
  rw [hsub, norm_smul, Real.norm_ofNat]

/-- Uniform strong convexity parameter $\mu_j = 2 \underline{\varepsilon}$ of the lower-level LQ
objective on `bilevelParamSet`. -/
def innerStrongConvexityConst (ε_low : ℝ) : ℝ := 2 * ε_low

/-- Definitional unfolding of `innerStrongConvexityConst`. -/
theorem innerStrongConvexityConst_def (ε_low : ℝ) :
    innerStrongConvexityConst ε_low = 2 * ε_low := by rfl

/-- Uniform smoothness upper bound $L_u = 2 \bar{\varepsilon} (\|K_f\|_2^2 + 1)$ of the
lower-level LQ objective on `bilevelParamSet`. -/
noncomputable def innerSmoothnessConst {N m p : ℕ} (ε_high : ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) : ℝ :=
  2 * ε_high * (Matrix.spectralNorm K_f ^ 2 + 1)

/-- Definitional unfolding of `innerSmoothnessConst`. -/
theorem innerSmoothnessConst_def {N m p : ℕ} (ε_high : ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) :
    innerSmoothnessConst ε_high K_f = 2 * ε_high * (Matrix.spectralNorm K_f ^ 2 + 1) := by rfl

/-- Strong monotonicity $\langle u_1 - u_2, \nabla_u J(u_1; \theta) - \nabla_u J(u_2; \theta)
\rangle \ge 2 \underline{\varepsilon} \|u_1 - u_2\|_2^2$ on `bilevelParamSet`. -/
theorem inner_innerGrad_sub_ge {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ} {ε_low ε_high : ℝ}
    (hε : 0 < ε_low) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u₁ u₂ : EuclideanSpace ℝ (Fin N × Fin m)) :
    innerStrongConvexityConst ε_low * ‖u₁ - u₂‖ ^ 2 ≤
      ⟪u₁ - u₂, innerGrad K_p K_f z_ini θ u₁ - innerGrad K_p K_f z_ini θ u₂⟫_ℝ := by
  rw [innerGrad_sub_eq, real_inner_smul_right, innerStrongConvexityConst_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left (inner_bilevelHessianMat_ge hε K_f hθ (u₁ - u₂)) (by norm_num)

/-- Lower-level gradient Lipschitz bound $\|\nabla_u J(u_1; \theta) - \nabla_u J(u_2; \theta)\|_2
\le 2 \bar{\varepsilon} (\|K_f\|_2^2 + 1) \|u_1 - u_2\|_2$ on `bilevelParamSet`. -/
theorem norm_innerGrad_sub_le {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ} {ε_low ε_high : ℝ}
    (hε : 0 < ε_low) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u₁ u₂ : EuclideanSpace ℝ (Fin N × Fin m)) :
    ‖innerGrad K_p K_f z_ini θ u₁ - innerGrad K_p K_f z_ini θ u₂‖ ≤
      innerSmoothnessConst ε_high K_f * ‖u₁ - u₂‖ := by
  rw [innerGrad_sub_eq, norm_smul, Real.norm_ofNat, innerSmoothnessConst_def]
  calc 2 * ‖(bilevelHessianMat K_f θ).toEuclideanLin (u₁ - u₂)‖
      ≤ 2 * (ε_high * (Matrix.spectralNorm K_f ^ 2 + 1) * ‖u₁ - u₂‖) :=
        mul_le_mul_of_nonneg_left (norm_bilevelHessianMat_toEuclideanLin_le hε K_f hθ (u₁ - u₂))
          (by norm_num)
    _ = 2 * ε_high * (Matrix.spectralNorm K_f ^ 2 + 1) * ‖u₁ - u₂‖ := by ring

/-- Explicit Lipschitz constant $L_{j_{uu}} = L_{j_{u\theta}} = 2(p \|K_f\|_2^2 + m)$ for the
lower-level second derivatives $\nabla_{uu} J = 2 H(\theta)$ and $\nabla_{u\theta} J =
2 \tilde{\Phi}(u)$. -/
noncomputable def hessianLipschitzConst (p m : ℕ) {N : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) : ℝ :=
  2 * ((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ))

/-- Definitional unfolding of `hessianLipschitzConst`. -/
theorem hessianLipschitzConst_def (p m : ℕ) {N : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) :
    hessianLipschitzConst p m K_f = 2 * ((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) := by rfl

/-- Nonnegativity of `hessianLipschitzConst`. -/
theorem hessianLipschitzConst_nonneg (p m : ℕ) {N : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) :
    0 ≤ hessianLipschitzConst p m K_f := by
  rw [hessianLipschitzConst_def]; positivity

/-- Lipschitz bound on the lower-level Hessian $\nabla_{uu} J = 2 H(\theta)$ with respect to
$\theta$. -/
theorem norm_bilevelHessianMat_sub_toEuclideanLin_le {N m p : ℕ}
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    ‖((2 : ℝ) • (bilevelHessianMat K_f θ₁ - bilevelHessianMat K_f θ₂)).toEuclideanLin u‖ ≤
      hessianLipschitzConst p m K_f * ‖θ₁ - θ₂‖ * ‖u‖ := by
  have heq : ((2 : ℝ) • (bilevelHessianMat K_f θ₁ - bilevelHessianMat K_f θ₂)).toEuclideanLin u =
      (2 : ℝ) • (bilevelHessianMat K_f (θ₁ - θ₂)).toEuclideanLin u := by
    rw [← bilevelHessianMat_sub, toEuclideanLin_smul_local]
  rw [heq, norm_smul, Real.norm_ofNat, hessianLipschitzConst_def]
  calc 2 * ‖(bilevelHessianMat K_f (θ₁ - θ₂)).toEuclideanLin u‖
      ≤ 2 * (((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) * ‖θ₁ - θ₂‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_bilevelHessianMat_toEuclideanLin_le_of_norm K_f (θ₁ - θ₂) u)
          (by norm_num)
    _ = 2 * ((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) * ‖θ₁ - θ₂‖ * ‖u‖ := by ring

/-- Exact difference identity $(\tilde{\Phi}(u_1) - \tilde{\Phi}(u_2)) \delta =
H(\delta) (u_1 - u_2)$. -/
theorem simplifiedPhiMatrix_sub_toEuclideanLin_eq {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin N × Fin m))
    (δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    (simplifiedPhiMatrix K_p K_f z_ini u₁.ofLp -
        simplifiedPhiMatrix K_p K_f z_ini u₂.ofLp).toEuclideanLin δ =
      (bilevelHessianMat K_f δ).toEuclideanLin (u₁ - u₂) := by
  ext q
  change ((simplifiedPhiMatrix K_p K_f z_ini u₁.ofLp -
      simplifiedPhiMatrix K_p K_f z_ini u₂.ofLp) *ᵥ δ.ofLp) q =
    (bilevelHessianMat K_f δ *ᵥ (u₁.ofLp - u₂.ofLp)) q
  rw [Matrix.sub_mulVec, simplifiedPhiMatrix_mulVec, simplifiedPhiMatrix_mulVec,
    simplifiedResidual_def, simplifiedResidual_def, ← bilevelHessianMat_def, Matrix.mulVec_sub]
  simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- Operator-norm Lipschitz bound on $u \mapsto \tilde{\Phi}(u)$. -/
theorem norm_simplifiedPhiMatrix_sub_toEuclideanLin_le {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin N × Fin m))
    (δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    ‖(simplifiedPhiMatrix K_p K_f z_ini u₁.ofLp -
        simplifiedPhiMatrix K_p K_f z_ini u₂.ofLp).toEuclideanLin δ‖ ≤
      ((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) * ‖u₁ - u₂‖ * ‖δ‖ := by
  rw [simplifiedPhiMatrix_sub_toEuclideanLin_eq]
  exact (norm_bilevelHessianMat_toEuclideanLin_le_of_norm K_f δ (u₁ - u₂)).trans_eq (by ring)

/-- Operator-norm Lipschitz bound on the mixed second derivative $u \mapsto \nabla_{u\theta} J =
2 \tilde{\Phi}(u)$. -/
theorem norm_two_smul_simplifiedPhiMatrix_sub_le {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u₁ u₂ : EuclideanSpace ℝ (Fin N × Fin m))
    (δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    ‖((2 : ℝ) • (simplifiedPhiMatrix K_p K_f z_ini u₁.ofLp -
        simplifiedPhiMatrix K_p K_f z_ini u₂.ofLp)).toEuclideanLin δ‖ ≤
      hessianLipschitzConst p m K_f * ‖u₁ - u₂‖ * ‖δ‖ := by
  have heq : ((2 : ℝ) • (simplifiedPhiMatrix K_p K_f z_ini u₁.ofLp -
        simplifiedPhiMatrix K_p K_f z_ini u₂.ofLp)).toEuclideanLin δ =
      (2 : ℝ) • (simplifiedPhiMatrix K_p K_f z_ini u₁.ofLp -
        simplifiedPhiMatrix K_p K_f z_ini u₂.ofLp).toEuclideanLin δ :=
    toEuclideanLin_smul_local 2 _ δ
  rw [heq, norm_smul, Real.norm_ofNat, hessianLipschitzConst_def]
  calc 2 * ‖(simplifiedPhiMatrix K_p K_f z_ini u₁.ofLp -
          simplifiedPhiMatrix K_p K_f z_ini u₂.ofLp).toEuclideanLin δ‖
      ≤ 2 * (((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) * ‖u₁ - u₂‖ * ‖δ‖) :=
        mul_le_mul_of_nonneg_left
          (norm_simplifiedPhiMatrix_sub_toEuclideanLin_le K_p K_f z_ini u₁ u₂ δ) (by norm_num)
    _ = 2 * ((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) * ‖u₁ - u₂‖ * ‖δ‖ := by ring

/-- Transpose operator-norm Lipschitz bound on $u \mapsto \tilde{\Phi}(u)^T$. -/
theorem norm_transpose_simplifiedPhiMatrix_sub_le {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u₁ u₂ v : EuclideanSpace ℝ (Fin N × Fin m)) :
    ‖((simplifiedPhiMatrix K_p K_f z_ini u₁.ofLp -
        simplifiedPhiMatrix K_p K_f z_ini u₂.ofLp)ᵀ).toEuclideanLin v‖ ≤
      ((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) * ‖u₁ - u₂‖ * ‖v‖ :=
  norm_transpose_toEuclideanLin_le_of_norm_le _ (by positivity)
    (norm_simplifiedPhiMatrix_sub_toEuclideanLin_le K_p K_f z_ini u₁ u₂) v

/-- Explicit operator-norm upper bound on $\tilde{\Phi}(u)$ in terms of $\|u\|_2$. -/
theorem norm_simplifiedPhiMatrix_toEuclideanLin_le {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u : EuclideanSpace ℝ (Fin N × Fin m))
    (δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    ‖(simplifiedPhiMatrix K_p K_f z_ini u.ofLp).toEuclideanLin δ‖ ≤
      (((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) * ‖u‖ +
        (p : ℝ) * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖) * ‖δ‖ := by
  let y0 : EuclideanSpace ℝ (Fin N × Fin p) := WithLp.toLp 2 (K_p *ᵥ z_ini)
  let w : EuclideanSpace ℝ (Fin N × Fin p) :=
    (blockDiagWeight N (symmQOfParam δ.ofLp)).toEuclideanLin y0
  have hsplit : (simplifiedPhiMatrix K_p K_f z_ini u.ofLp).toEuclideanLin δ =
      (bilevelHessianMat K_f δ).toEuclideanLin u + (K_fᵀ).toEuclideanLin w := by
    ext q
    change (simplifiedPhiMatrix K_p K_f z_ini u.ofLp *ᵥ δ.ofLp) q =
      (bilevelHessianMat K_f δ *ᵥ u.ofLp) q +
        (K_fᵀ *ᵥ (blockDiagWeight N (symmQOfParam δ.ofLp) *ᵥ (K_p *ᵥ z_ini))) q
    rw [simplifiedPhiMatrix_mulVec, simplifiedResidual_def, ← bilevelHessianMat_def,
      (isSymm_blockDiagWeight N (isSymm_symmQOfParam δ.ofLp)).eq, Pi.add_apply,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hw : ‖w‖ ≤ (p : ℝ) * ‖δ‖ * ‖y0‖ := by
    refine norm_toEuclideanLin_le_of_quad_abs_le_local
      (isSymm_blockDiagWeight N (isSymm_symmQOfParam δ.ofLp)) (by positivity) (fun y ↦ ?_) y0
    rw [inner_toEuclideanLin_eq_dotProduct_local, ← dotProduct_eq_norm_sq_local,
      dotProduct_blockDiagWeight_mulVec, ← sum_dotProduct_unstackSeq_local, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦
      abs_dotProduct_mulVec_le_card_mul_entry (symmQOfParam δ.ofLp) (norm_nonneg δ)
        (abs_symmQOfParam_le_norm δ) (unstackSeq y.ofLp t))
  have hKw : ‖(K_fᵀ).toEuclideanLin w‖ ≤
      Matrix.spectralNorm K_f * ((p : ℝ) * ‖δ‖ * ‖y0‖) := by
    have h1 : ‖(K_fᵀ).toEuclideanLin w‖ ≤ Matrix.spectralNorm K_f * ‖w‖ := by
      simpa [Matrix.spectralNorm_transpose] using Matrix.norm_toEuclideanLin_le_spectralNorm K_fᵀ w
    exact h1.trans (mul_le_mul_of_nonneg_left hw (Matrix.spectralNorm_nonneg K_f))
  rw [hsplit]
  calc ‖(bilevelHessianMat K_f δ).toEuclideanLin u + (K_fᵀ).toEuclideanLin w‖
      ≤ ‖(bilevelHessianMat K_f δ).toEuclideanLin u‖ + ‖(K_fᵀ).toEuclideanLin w‖ := norm_add_le _ _
    _ ≤ ((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) * ‖δ‖ * ‖u‖ +
        Matrix.spectralNorm K_f * ((p : ℝ) * ‖δ‖ * ‖y0‖) :=
        add_le_add (norm_bilevelHessianMat_toEuclideanLin_le_of_norm K_f δ u) hKw
    _ = (((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) * ‖u‖ +
        (p : ℝ) * Matrix.spectralNorm K_f * ‖y0‖) * ‖δ‖ := by ring

/-- Uniform Euclidean radius $R_u = \underline{\varepsilon}^{-1} \bar{\varepsilon} \|K_f\|_2
\|K_p z_{\mathrm{ini}}\|_2$ bounding $\|u^*_\theta\|_2$ on `bilevelParamSet`. -/
noncomputable def innerOptRadius {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ) : ℝ :=
  ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖

/-- Definitional unfolding of `innerOptRadius`. -/
theorem innerOptRadius_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ) :
    innerOptRadius ε_low ε_high K_p K_f z_ini =
      ε_low⁻¹ * ε_high * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖ := by rfl

/-- Nonnegativity of `innerOptRadius` whenever $0 < \underline{\varepsilon} \le \bar{\varepsilon}$.
-/
theorem innerOptRadius_nonneg {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) : 0 ≤ innerOptRadius ε_low ε_high K_p K_f z_ini := by
  have hhigh : 0 ≤ ε_high := hε.le.trans hle
  rw [innerOptRadius_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) hhigh)
    (Matrix.spectralNorm_nonneg K_f)) (norm_nonneg _)

/-- Explicit uniform upper bound $C_{l_u} = 2(\|\tilde{u}\|_2 + R_u)$ on
$\|\nabla_u l(u^*_\theta)\|_2$ over `bilevelParamSet`. -/
noncomputable def upperLossGradBound {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) : ℝ :=
  2 * (‖WithLp.toLp 2 u_tilde‖ + innerOptRadius ε_low ε_high K_p K_f z_ini)

/-- Definitional unfolding of `upperLossGradBound`. -/
theorem upperLossGradBound_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) :
    upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde =
      2 * (‖WithLp.toLp 2 u_tilde‖ + innerOptRadius ε_low ε_high K_p K_f z_ini) := by rfl

/-- Uniform upper bound $\|\nabla_u l(u^*_\theta)\|_2 \le C_{l_u}$ on `bilevelParamSet`. -/
theorem norm_upperLossGrad_innerOptInput_le {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) :
    ‖upperLossGrad u_tilde (innerOptInput K_p K_f z_ini θ)‖ ≤
      upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde := by
  rw [upperLossGrad_def]; dsimp only
  rw [norm_smul, Real.norm_ofNat, upperLossGradBound_def, innerOptRadius_def]
  have h1 : ‖innerOptInput K_p K_f z_ini θ - WithLp.toLp 2 u_tilde‖ ≤
      ‖WithLp.toLp 2 u_tilde‖ + ‖innerOptInput K_p K_f z_ini θ‖ := by
    rw [add_comm]; exact norm_sub_le _ _
  have h2 := norm_innerOptInput_le hε K_p K_f z_ini hθ
  linarith

/-- Explicit uniform upper bound $C_{j_{u\theta}}$ on the Euclidean operator norm of
$\nabla_{u\theta} J(u^*_\theta; \theta) = 2 \tilde{\Phi}(u^*_\theta)$ over `bilevelParamSet`. -/
noncomputable def mixedGradNormBound {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ) : ℝ :=
  2 * (((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) *
      innerOptRadius ε_low ε_high K_p K_f z_ini +
    (p : ℝ) * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖)

/-- Definitional unfolding of `mixedGradNormBound`. -/
theorem mixedGradNormBound_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ) :
    mixedGradNormBound ε_low ε_high K_p K_f z_ini =
      2 * (((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) *
          innerOptRadius ε_low ε_high K_p K_f z_ini +
        (p : ℝ) * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖) := by rfl

/-- Nonnegativity of `mixedGradNormBound` whenever $0 < \underline{\varepsilon} \le
\bar{\varepsilon}$. -/
theorem mixedGradNormBound_nonneg {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) : 0 ≤ mixedGradNormBound ε_low ε_high K_p K_f z_ini := by
  have hR := innerOptRadius_nonneg hε hle K_p K_f z_ini
  rw [mixedGradNormBound_def]
  have hK := Matrix.spectralNorm_nonneg K_f
  positivity

/-- Uniform operator-norm bound on $\nabla_{u\theta} J(u^*_\theta; \theta) =
2 \tilde{\Phi}(u^*_\theta)$ over `bilevelParamSet`. -/
theorem norm_two_smul_simplifiedPhiMatrix_innerOptInput_le {ι_ini : Type*} [Fintype ι_ini]
    {N m p : ℕ} {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high)
    (δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    ‖((2 : ℝ) • simplifiedPhiMatrix K_p K_f z_ini
        (innerOptInput K_p K_f z_ini θ).ofLp).toEuclideanLin δ‖ ≤
      mixedGradNormBound ε_low ε_high K_p K_f z_ini * ‖δ‖ := by
  have heq : ((2 : ℝ) • simplifiedPhiMatrix K_p K_f z_ini
        (innerOptInput K_p K_f z_ini θ).ofLp).toEuclideanLin δ =
      (2 : ℝ) • (simplifiedPhiMatrix K_p K_f z_ini
        (innerOptInput K_p K_f z_ini θ).ofLp).toEuclideanLin δ :=
    toEuclideanLin_smul_local 2 _ δ
  rw [heq, norm_smul, Real.norm_ofNat, mixedGradNormBound_def]
  have h1 := norm_simplifiedPhiMatrix_toEuclideanLin_le K_p K_f z_ini
    (innerOptInput K_p K_f z_ini θ) δ
  have hu : ‖innerOptInput K_p K_f z_ini θ‖ ≤ innerOptRadius ε_low ε_high K_p K_f z_ini :=
    norm_innerOptInput_le hε K_p K_f z_ini hθ
  have hcoeff : ((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) *
        ‖innerOptInput K_p K_f z_ini θ‖ +
      (p : ℝ) * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖ ≤
      ((p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ)) *
        innerOptRadius ε_low ε_high K_p K_f z_ini +
      (p : ℝ) * Matrix.spectralNorm K_f * ‖WithLp.toLp 2 (K_p *ᵥ z_ini)‖ := by
    have hnn : 0 ≤ (p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hu hnn]
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg δ))
  linarith

/-- Lipschitz continuity of the lower-level optimal control map $\theta \mapsto u^*_\theta$ on
`bilevelParamSet`: $\|u^*_{\theta_1} - u^*_{\theta_2}\|_2 \le (C_{j_{u\theta}} / \mu_j)
\|\theta_1 - \theta_2\|_2$. -/
theorem norm_innerOptInput_sub_le_of_bound {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high C_jut : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ₁ θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ₁ : θ₁ ∈ bilevelParamSet p m ε_low ε_high) (hθ₂ : θ₂ ∈ bilevelParamSet p m ε_low ε_high)
    (hC_jut : ∀ δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m),
      ‖((2 : ℝ) • simplifiedPhiMatrix K_p K_f z_ini
        (innerOptInput K_p K_f z_ini θ₂).ofLp).toEuclideanLin δ‖ ≤ C_jut * ‖δ‖) :
    ‖innerOptInput K_p K_f z_ini θ₁ - innerOptInput K_p K_f z_ini θ₂‖ ≤
      (C_jut / innerStrongConvexityConst ε_low) * ‖θ₁ - θ₂‖ := by
  rw [innerOptInput_sub_eq K_p K_f z_ini (bilevelParamSet_subset_posDefParamCone hε hθ₂)
    (bilevelParamSet_subset_posDefParamCone hε hθ₁), norm_neg]
  have h1 := norm_inv_bilevelHessianMat_toEuclideanLin_le hε K_f hθ₁
    ((simplifiedPhiMatrix K_p K_f z_ini
      (innerOptInput K_p K_f z_ini θ₂).ofLp).toEuclideanLin (θ₁ - θ₂))
  have h2 : 2 * ‖(simplifiedPhiMatrix K_p K_f z_ini
        (innerOptInput K_p K_f z_ini θ₂).ofLp).toEuclideanLin (θ₁ - θ₂)‖ ≤
      C_jut * ‖θ₁ - θ₂‖ := by
    have hsm := hC_jut (θ₁ - θ₂)
    have heq : ((2 : ℝ) • simplifiedPhiMatrix K_p K_f z_ini
          (innerOptInput K_p K_f z_ini θ₂).ofLp).toEuclideanLin (θ₁ - θ₂) =
        (2 : ℝ) • (simplifiedPhiMatrix K_p K_f z_ini
          (innerOptInput K_p K_f z_ini θ₂).ofLp).toEuclideanLin (θ₁ - θ₂) :=
      toEuclideanLin_smul_local 2 _ (θ₁ - θ₂)
    rwa [heq, norm_smul, Real.norm_ofNat] at hsm
  have h3 : ‖(simplifiedPhiMatrix K_p K_f z_ini
        (innerOptInput K_p K_f z_ini θ₂).ofLp).toEuclideanLin (θ₁ - θ₂)‖ ≤
      (C_jut / 2) * ‖θ₁ - θ₂‖ := by linarith
  rw [innerStrongConvexityConst_def]
  calc ‖((bilevelHessianMat K_f θ₁)⁻¹).toEuclideanLin _‖
      ≤ ε_low⁻¹ * ‖(simplifiedPhiMatrix K_p K_f z_ini
          (innerOptInput K_p K_f z_ini θ₂).ofLp).toEuclideanLin (θ₁ - θ₂)‖ := h1
    _ ≤ ε_low⁻¹ * ((C_jut / 2) * ‖θ₁ - θ₂‖) :=
        mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hε.le)
    _ = C_jut / (2 * ε_low) * ‖θ₁ - θ₂‖ := by field_simp

/-- Concrete Lipschitz bound on `innerOptInput` over `bilevelParamSet`. -/
theorem norm_innerOptInput_sub_le {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ₁ θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ₁ : θ₁ ∈ bilevelParamSet p m ε_low ε_high) (hθ₂ : θ₂ ∈ bilevelParamSet p m ε_low ε_high) :
    ‖innerOptInput K_p K_f z_ini θ₁ - innerOptInput K_p K_f z_ini θ₂‖ ≤
      (mixedGradNormBound ε_low ε_high K_p K_f z_ini / innerStrongConvexityConst ε_low) *
        ‖θ₁ - θ₂‖ :=
  norm_innerOptInput_sub_le_of_bound hε K_p K_f z_ini hθ₁ hθ₂
    (norm_two_smul_simplifiedPhiMatrix_innerOptInput_le hε K_p K_f z_ini hθ₂)

/-! ### 2. Lemma 7 (Ghadimi–Wang Smoothness) and Smooth Descent on `bilevelParamSet` -/

/-- Auxiliary constant $\bar{C}$ in Lemma 7 (Ghadimi–Wang 2018, Lemma 2.2). -/
noncomputable def ghadimiBarC (L_lu C_lu C_jut L_jut L_juu μ_j : ℝ) : ℝ :=
  L_lu * C_jut / μ_j + C_lu * (L_jut / μ_j + L_juu * C_jut / μ_j ^ 2)

/-- Definitional unfolding of `ghadimiBarC`. -/
theorem ghadimiBarC_def (L_lu C_lu C_jut L_jut L_juu μ_j : ℝ) :
    ghadimiBarC L_lu C_lu C_jut L_jut L_juu μ_j =
      L_lu * C_jut / μ_j + C_lu * (L_jut / μ_j + L_juu * C_jut / μ_j ^ 2) := by rfl

/-- Lipschitz constant $L_s$ of $\nabla \mathcal{S}$ in Lemma 7 (Ghadimi–Wang 2018, Lemma 2.2). -/
noncomputable def ghadimiLipschitzConst (L_lu C_lu C_jut L_jut L_juu μ_j : ℝ) : ℝ :=
  (L_lu + ghadimiBarC L_lu C_lu C_jut L_jut L_juu μ_j) * C_jut / μ_j +
    C_lu * (L_jut * C_lu / μ_j + L_juu * C_jut / μ_j ^ 2)

/-- Definitional unfolding of `ghadimiLipschitzConst`. -/
theorem ghadimiLipschitzConst_def (L_lu C_lu C_jut L_jut L_juu μ_j : ℝ) :
    ghadimiLipschitzConst L_lu C_lu C_jut L_jut L_juu μ_j =
      (L_lu + ghadimiBarC L_lu C_lu C_jut L_jut L_juu μ_j) * C_jut / μ_j +
        C_lu * (L_jut * C_lu / μ_j + L_juu * C_jut / μ_j ^ 2) := by rfl

/-- Nonnegativity of `ghadimiLipschitzConst` for nonnegative smoothness/norm bounds and $\mu_j > 0$.
-/
theorem ghadimiLipschitzConst_nonneg {L_lu C_lu C_jut L_jut L_juu μ_j : ℝ}
    (hL_lu : 0 ≤ L_lu) (hC_lu : 0 ≤ C_lu) (hC_jut : 0 ≤ C_jut) (hL_jut : 0 ≤ L_jut)
    (hL_juu : 0 ≤ L_juu) (hμ : 0 < μ_j) :
    0 ≤ ghadimiLipschitzConst L_lu C_lu C_jut L_jut L_juu μ_j := by
  rw [ghadimiLipschitzConst_def, ghadimiBarC_def]; positivity

/-- Concrete Ghadimi–Wang Lipschitz constant $L_s$ for $\nabla \mathcal{S}$ on
`bilevelParamSet`. -/
noncomputable def bilevelGradLipschitzConst {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) : ℝ :=
  ghadimiLipschitzConst 2 (upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde)
    (mixedGradNormBound ε_low ε_high K_p K_f z_ini) (hessianLipschitzConst p m K_f)
    (hessianLipschitzConst p m K_f) (innerStrongConvexityConst ε_low)

/-- Definitional unfolding of `bilevelGradLipschitzConst`. -/
theorem bilevelGradLipschitzConst_def {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) :
    bilevelGradLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde =
      ghadimiLipschitzConst 2 (upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde)
        (mixedGradNormBound ε_low ε_high K_p K_f z_ini) (hessianLipschitzConst p m K_f)
        (hessianLipschitzConst p m K_f) (innerStrongConvexityConst ε_low) := by rfl

/-- Nonnegativity of `bilevelGradLipschitzConst` whenever $0 < \underline{\varepsilon} \le
\bar{\varepsilon}$. -/
theorem bilevelGradLipschitzConst_nonneg {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    0 ≤ bilevelGradLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde := by
  rw [bilevelGradLipschitzConst_def]
  have hR := innerOptRadius_nonneg hε hle K_p K_f z_ini
  refine ghadimiLipschitzConst_nonneg (by norm_num) ?_
    (mixedGradNormBound_nonneg hε hle K_p K_f z_ini) (hessianLipschitzConst_nonneg p m K_f)
    (hessianLipschitzConst_nonneg p m K_f) (by rw [innerStrongConvexityConst_def]; linarith)
  rw [upperLossGradBound_def]; positivity

/-- Abstract Lemma 7 (Ghadimi–Wang 2018, Lemma 2.2): for any valid nonnegative upper-bound
constants $C_{l_u}, C_{j_{u\theta}}, L_{j_{u\theta}}, L_{j_{uu}}$ on `bilevelParamSet`, the
hypergradient $\nabla \mathcal{S}$ is Lipschitz continuous with constant
`ghadimiLipschitzConst 2 C_lu C_jut L_jut L_juu (2 * ε_low)`. -/
theorem norm_bilevelGrad_sub_le_ghadimiLipschitzConst_of_bounds
    {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high C_lu C_jut L_jut L_juu : ℝ} (hε : 0 < ε_low)
    (hC_lu_nn : 0 ≤ C_lu) (hC_jut_nn : 0 ≤ C_jut) (hL_jut_nn : 0 ≤ L_jut) (hL_juu_nn : 0 ≤ L_juu)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (hC_lu : ∀ θ ∈ bilevelParamSet p m ε_low ε_high,
      ‖upperLossGrad u_tilde (innerOptInput K_p K_f z_ini θ)‖ ≤ C_lu)
    (hC_jut : ∀ θ ∈ bilevelParamSet p m ε_low ε_high,
      ∀ δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m),
        ‖((2 : ℝ) • simplifiedPhiMatrix K_p K_f z_ini
          (innerOptInput K_p K_f z_ini θ).ofLp).toEuclideanLin δ‖ ≤ C_jut * ‖δ‖)
    (hL_jut : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin N × Fin m),
      ∀ δ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m),
        ‖((2 : ℝ) • (simplifiedPhiMatrix K_p K_f z_ini u₁.ofLp -
          simplifiedPhiMatrix K_p K_f z_ini u₂.ofLp)).toEuclideanLin δ‖ ≤
          L_jut * ‖u₁ - u₂‖ * ‖δ‖)
    (hL_juu : ∀ θ₁ θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m),
      ∀ u : EuclideanSpace ℝ (Fin N × Fin m),
        ‖((2 : ℝ) • (bilevelHessianMat K_f θ₁ - bilevelHessianMat K_f θ₂)).toEuclideanLin u‖ ≤
          L_juu * ‖θ₁ - θ₂‖ * ‖u‖)
    {θ₁ θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ₁ : θ₁ ∈ bilevelParamSet p m ε_low ε_high) (hθ₂ : θ₂ ∈ bilevelParamSet p m ε_low ε_high) :
    ‖bilevelGrad K_p K_f z_ini u_tilde θ₁ - bilevelGrad K_p K_f z_ini u_tilde θ₂‖ ≤
      ghadimiLipschitzConst 2 C_lu C_jut L_jut L_juu (2 * ε_low) * ‖θ₁ - θ₂‖ := by
  let μ_j : ℝ := 2 * ε_low
  have hμ : 0 < μ_j := by dsimp [μ_j]; linarith
  let u₁ := innerOptInput K_p K_f z_ini θ₁
  let u₂ := innerOptInput K_p K_f z_ini θ₂
  let Φ₁ := simplifiedPhiMatrix K_p K_f z_ini u₁.ofLp
  let Φ₂ := simplifiedPhiMatrix K_p K_f z_ini u₂.ofLp
  let H₁ := bilevelHessianMat K_f θ₁
  let H₂ := bilevelHessianMat K_f θ₂
  let g₁ := upperLossGrad u_tilde u₁
  let g₂ := upperLossGrad u_tilde u₂
  have hg_expr : ∀ (Φ : Matrix (Fin N × Fin m)
      (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) ℝ)
      (H : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)
      (u : EuclideanSpace ℝ (Fin N × Fin m)),
      WithLp.toLp 2 ((2 : ℝ) • (Φᵀ *ᵥ (H⁻¹ *ᵥ (u_tilde - u.ofLp)))) =
        -((Φᵀ).toEuclideanLin ((H⁻¹).toEuclideanLin (upperLossGrad u_tilde u))) := by
    intro Φ H u; ext idx
    change 2 * ((Φᵀ *ᵥ (H⁻¹ *ᵥ (u_tilde - u.ofLp))) idx) =
      -((Φᵀ *ᵥ (H⁻¹ *ᵥ ((2 : ℝ) • (u.ofLp - u_tilde)))) idx)
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← neg_sub u_tilde,
      Matrix.mulVec_neg, Matrix.mulVec_neg, Pi.neg_apply]
    ring
  have hdiff : bilevelGrad K_p K_f z_ini u_tilde θ₁ - bilevelGrad K_p K_f z_ini u_tilde θ₂ =
      -(((Φ₁ - Φ₂)ᵀ).toEuclideanLin ((H₁⁻¹).toEuclideanLin g₁) +
        (Φ₂ᵀ).toEuclideanLin (((H₁⁻¹ - H₂⁻¹)).toEuclideanLin g₁) +
        (Φ₂ᵀ).toEuclideanLin ((H₂⁻¹).toEuclideanLin (g₁ - g₂))) := by
    rw [bilevelGrad_eq, bilevelGrad_eq, hg_expr Φ₁ H₁ u₁, hg_expr Φ₂ H₂ u₂]
    ext idx
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply]
    change -(Φ₁ᵀ *ᵥ (H₁⁻¹ *ᵥ g₁.ofLp)) idx - -(Φ₂ᵀ *ᵥ (H₂⁻¹ *ᵥ g₂.ofLp)) idx =
      -((((Φ₁ - Φ₂)ᵀ *ᵥ (H₁⁻¹ *ᵥ g₁.ofLp)) idx +
        (Φ₂ᵀ *ᵥ ((H₁⁻¹ - H₂⁻¹) *ᵥ g₁.ofLp)) idx) +
        (Φ₂ᵀ *ᵥ (H₂⁻¹ *ᵥ (g₁.ofLp - g₂.ofLp))) idx)
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_sub, Matrix.mulVec_sub]
    simp only [Pi.sub_apply]; ring
  have hΦ_sub_tr : ∀ v : EuclideanSpace ℝ (Fin N × Fin m),
      ‖((Φ₁ - Φ₂)ᵀ).toEuclideanLin v‖ ≤ (L_jut / 2) * ‖u₁ - u₂‖ * ‖v‖ := by
    refine norm_transpose_toEuclideanLin_le_of_norm_le (Φ₁ - Φ₂) (by positivity) fun δ ↦ ?_
    have hsm := hL_jut u₁ u₂ δ
    rw [toEuclideanLin_smul_local, norm_smul, Real.norm_ofNat] at hsm; linarith
  have hΦ₂_tr : ∀ v : EuclideanSpace ℝ (Fin N × Fin m),
      ‖(Φ₂ᵀ).toEuclideanLin v‖ ≤ (C_jut / 2) * ‖v‖ := by
    refine norm_transpose_toEuclideanLin_le_of_norm_le Φ₂ (by positivity) fun δ ↦ ?_
    have hsm := hC_jut θ₂ hθ₂ δ
    rw [toEuclideanLin_smul_local, norm_smul, Real.norm_ofNat] at hsm; linarith
  have hu_lip : ‖u₁ - u₂‖ ≤ (C_jut / μ_j) * ‖θ₁ - θ₂‖ := by
    simpa [u₁, u₂, μ_j, innerStrongConvexityConst_def] using
      norm_innerOptInput_sub_le_of_bound hε K_p K_f z_ini hθ₁ hθ₂ (hC_jut θ₂ hθ₂)
  have hHinv_diff : (H₁⁻¹ - H₂⁻¹).toEuclideanLin g₁ =
      (H₁⁻¹).toEuclideanLin ((H₂ - H₁).toEuclideanLin ((H₂⁻¹).toEuclideanLin g₁)) := by
    have hc₁ := bilevelParamSet_subset_posDefParamCone hε hθ₁
    have hc₂ := bilevelParamSet_subset_posDefParamCone hε hθ₂
    have hmat : H₁⁻¹ - H₂⁻¹ = H₁⁻¹ * (H₂ - H₁) * H₂⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_inv_bilevelHessianMat K_f hc₂,
        Matrix.mul_one, inv_mul_bilevelHessianMat K_f hc₁, Matrix.one_mul]
    ext q; change ((H₁⁻¹ - H₂⁻¹) *ᵥ g₁.ofLp) q = (H₁⁻¹ *ᵥ ((H₂ - H₁) *ᵥ (H₂⁻¹ *ᵥ g₁.ofLp))) q
    rw [hmat, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hH_lip : ∀ v : EuclideanSpace ℝ (Fin N × Fin m),
      ‖(H₂ - H₁).toEuclideanLin v‖ ≤ (L_juu / 2) * ‖θ₁ - θ₂‖ * ‖v‖ := fun v ↦ by
    have hsm := hL_juu θ₂ θ₁ v
    rw [toEuclideanLin_smul_local, norm_smul, Real.norm_ofNat, norm_sub_rev] at hsm; linarith
  have hg₁_bd : ‖g₁‖ ≤ C_lu := hC_lu θ₁ hθ₁
  have hinv₁ : ‖(H₁⁻¹).toEuclideanLin g₁‖ ≤ ε_low⁻¹ * C_lu :=
    (norm_inv_bilevelHessianMat_toEuclideanLin_le hε K_f hθ₁ g₁).trans
      (mul_le_mul_of_nonneg_left hg₁_bd (inv_nonneg.mpr hε.le))
  have hinv₂ : ‖(H₂⁻¹).toEuclideanLin g₁‖ ≤ ε_low⁻¹ * C_lu :=
    (norm_inv_bilevelHessianMat_toEuclideanLin_le hε K_f hθ₂ g₁).trans
      (mul_le_mul_of_nonneg_left hg₁_bd (inv_nonneg.mpr hε.le))
  have hT1 : ‖((Φ₁ - Φ₂)ᵀ).toEuclideanLin ((H₁⁻¹).toEuclideanLin g₁)‖ ≤
      (C_lu * L_jut * C_jut / μ_j ^ 2) * ‖θ₁ - θ₂‖ := by
    calc ‖((Φ₁ - Φ₂)ᵀ).toEuclideanLin ((H₁⁻¹).toEuclideanLin g₁)‖
        ≤ (L_jut / 2) * ‖u₁ - u₂‖ * ‖(H₁⁻¹).toEuclideanLin g₁‖ := hΦ_sub_tr _
      _ ≤ (L_jut / 2) * ((C_jut / μ_j) * ‖θ₁ - θ₂‖) * (ε_low⁻¹ * C_lu) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu_lip (by positivity)) hinv₁
            (norm_nonneg _) (by positivity)
      _ = (C_lu * L_jut * C_jut / μ_j ^ 2) * ‖θ₁ - θ₂‖ := by dsimp [μ_j]; field_simp
  have hT2 : ‖(Φ₂ᵀ).toEuclideanLin ((H₁⁻¹ - H₂⁻¹).toEuclideanLin g₁)‖ ≤
      (C_lu * L_juu * C_jut / μ_j ^ 2) * ‖θ₁ - θ₂‖ := by
    rw [hHinv_diff]
    calc ‖(Φ₂ᵀ).toEuclideanLin ((H₁⁻¹).toEuclideanLin ((H₂ - H₁).toEuclideanLin
            ((H₂⁻¹).toEuclideanLin g₁)))‖
        ≤ (C_jut / 2) * ‖(H₁⁻¹).toEuclideanLin ((H₂ - H₁).toEuclideanLin
            ((H₂⁻¹).toEuclideanLin g₁))‖ := hΦ₂_tr _
      _ ≤ (C_jut / 2) * (ε_low⁻¹ * ‖(H₂ - H₁).toEuclideanLin ((H₂⁻¹).toEuclideanLin g₁)‖) :=
          mul_le_mul_of_nonneg_left
            (norm_inv_bilevelHessianMat_toEuclideanLin_le hε K_f hθ₁ _) (by positivity)
      _ ≤ (C_jut / 2) * (ε_low⁻¹ * ((L_juu / 2) * ‖θ₁ - θ₂‖ * ‖(H₂⁻¹).toEuclideanLin g₁‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hH_lip _) (inv_nonneg.mpr hε.le)) (by positivity)
      _ ≤ (C_jut / 2) * (ε_low⁻¹ * ((L_juu / 2) * ‖θ₁ - θ₂‖ * (ε_low⁻¹ * C_lu))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv₂ (by positivity))
            (inv_nonneg.mpr hε.le)) (by positivity)
      _ = (C_lu * L_juu * C_jut / μ_j ^ 2) * ‖θ₁ - θ₂‖ := by dsimp [μ_j]; field_simp
  have hT3 : ‖(Φ₂ᵀ).toEuclideanLin ((H₂⁻¹).toEuclideanLin (g₁ - g₂))‖ ≤
      (2 * C_jut ^ 2 / μ_j ^ 2) * ‖θ₁ - θ₂‖ := by
    calc ‖(Φ₂ᵀ).toEuclideanLin ((H₂⁻¹).toEuclideanLin (g₁ - g₂))‖
        ≤ (C_jut / 2) * ‖(H₂⁻¹).toEuclideanLin (g₁ - g₂)‖ := hΦ₂_tr _
      _ ≤ (C_jut / 2) * (ε_low⁻¹ * ‖g₁ - g₂‖) :=
          mul_le_mul_of_nonneg_left
            (norm_inv_bilevelHessianMat_toEuclideanLin_le hε K_f hθ₂ _) (by positivity)
      _ ≤ (C_jut / 2) * (ε_low⁻¹ * (2 * ‖u₁ - u₂‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (norm_upperLossGrad_sub_le u_tilde u₁ u₂) (inv_nonneg.mpr hε.le)) (by positivity)
      _ ≤ (C_jut / 2) * (ε_low⁻¹ * (2 * ((C_jut / μ_j) * ‖θ₁ - θ₂‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu_lip (by norm_num)) (inv_nonneg.mpr hε.le)) (by positivity)
      _ = (2 * C_jut ^ 2 / μ_j ^ 2) * ‖θ₁ - θ₂‖ := by dsimp [μ_j]; field_simp
  have hK_le : C_lu * L_jut * C_jut / μ_j ^ 2 + C_lu * L_juu * C_jut / μ_j ^ 2 +
      2 * C_jut ^ 2 / μ_j ^ 2 ≤ ghadimiLipschitzConst 2 C_lu C_jut L_jut L_juu μ_j := by
    have hdiff_c : ghadimiLipschitzConst 2 C_lu C_jut L_jut L_juu μ_j -
        (C_lu * L_jut * C_jut / μ_j ^ 2 + C_lu * L_juu * C_jut / μ_j ^ 2 +
          2 * C_jut ^ 2 / μ_j ^ 2) =
        2 * C_jut / μ_j + C_lu * L_juu * C_jut ^ 2 / μ_j ^ 3 + C_lu ^ 2 * L_jut / μ_j := by
      rw [ghadimiLipschitzConst_def, ghadimiBarC_def]; field_simp; ring
    have hnn : 0 ≤ 2 * C_jut / μ_j + C_lu * L_juu * C_jut ^ 2 / μ_j ^ 3 +
        C_lu ^ 2 * L_jut / μ_j := by positivity
    linarith
  rw [hdiff, norm_neg]
  calc ‖((Φ₁ - Φ₂)ᵀ).toEuclideanLin ((H₁⁻¹).toEuclideanLin g₁) +
          (Φ₂ᵀ).toEuclideanLin ((H₁⁻¹ - H₂⁻¹).toEuclideanLin g₁) +
          (Φ₂ᵀ).toEuclideanLin ((H₂⁻¹).toEuclideanLin (g₁ - g₂))‖
      ≤ ‖((Φ₁ - Φ₂)ᵀ).toEuclideanLin ((H₁⁻¹).toEuclideanLin g₁)‖ +
          ‖(Φ₂ᵀ).toEuclideanLin ((H₁⁻¹ - H₂⁻¹).toEuclideanLin g₁)‖ +
          ‖(Φ₂ᵀ).toEuclideanLin ((H₂⁻¹).toEuclideanLin (g₁ - g₂))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C_lu * L_jut * C_jut / μ_j ^ 2) * ‖θ₁ - θ₂‖ +
          (C_lu * L_juu * C_jut / μ_j ^ 2) * ‖θ₁ - θ₂‖ +
          (2 * C_jut ^ 2 / μ_j ^ 2) * ‖θ₁ - θ₂‖ :=
        add_le_add (add_le_add hT1 hT2) hT3
    _ = (C_lu * L_jut * C_jut / μ_j ^ 2 + C_lu * L_juu * C_jut / μ_j ^ 2 +
          2 * C_jut ^ 2 / μ_j ^ 2) * ‖θ₁ - θ₂‖ := by ring
    _ ≤ ghadimiLipschitzConst 2 C_lu C_jut L_jut L_juu μ_j * ‖θ₁ - θ₂‖ :=
        mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)

/-- Concrete Lemma 7 (Ghadimi–Wang 2018, Lemma 2.2): Lipschitz continuity of $\nabla \mathcal{S}$
on `bilevelParamSet` with explicit constant `bilevelGradLipschitzConst`. -/
theorem norm_bilevelGrad_sub_le_ghadimiLipschitzConst
    {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ₁ θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ₁ : θ₁ ∈ bilevelParamSet p m ε_low ε_high) (hθ₂ : θ₂ ∈ bilevelParamSet p m ε_low ε_high) :
    ‖bilevelGrad K_p K_f z_ini u_tilde θ₁ - bilevelGrad K_p K_f z_ini u_tilde θ₂‖ ≤
      bilevelGradLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde * ‖θ₁ - θ₂‖ := by
  have hR := innerOptRadius_nonneg hε hle K_p K_f z_ini
  rw [bilevelGradLipschitzConst_def, innerStrongConvexityConst_def]
  exact norm_bilevelGrad_sub_le_ghadimiLipschitzConst_of_bounds hε
    (by rw [upperLossGradBound_def]; positivity)
    (mixedGradNormBound_nonneg hε hle K_p K_f z_ini)
    (hessianLipschitzConst_nonneg p m K_f) (hessianLipschitzConst_nonneg p m K_f)
    K_p K_f z_ini u_tilde
    (fun _ hθ ↦ norm_upperLossGrad_innerOptInput_le hε K_p K_f z_ini u_tilde hθ)
    (fun _ hθ ↦ norm_two_smul_simplifiedPhiMatrix_innerOptInput_le hε K_p K_f z_ini hθ)
    (norm_two_smul_simplifiedPhiMatrix_sub_le K_p K_f z_ini)
    (norm_bilevelHessianMat_sub_toEuclideanLin_le K_f) hθ₁ hθ₂

/-- Continuity of the exact hypergradient `bilevelGrad` on `bilevelParamSet`. -/
theorem continuousOn_bilevelGrad {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) :
    ContinuousOn (bilevelGrad K_p K_f z_ini u_tilde) (bilevelParamSet p m ε_low ε_high) := by
  let L : NNReal := ⟨bilevelGradLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde,
    bilevelGradLipschitzConst_nonneg hε hle K_p K_f z_ini u_tilde⟩
  have hlip : LipschitzOnWith L (bilevelGrad K_p K_f z_ini u_tilde)
      (bilevelParamSet p m ε_low ε_high) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro θ₁ hθ₁ θ₂ hθ₂
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_bilevelGrad_sub_le_ghadimiLipschitzConst hε hle K_p K_f z_ini u_tilde hθ₁ hθ₂
  exact hlip.continuousOn

private lemma smooth_descent_upper_bound_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {φ : E → ℝ} {dφ : E → (E →L[ℝ] ℝ)} {L : ℝ}
    (hS : Convex ℝ S)
    (hφ : ∀ z ∈ S, HasFDerivAt φ (dφ z) z)
    (hL : ∀ x ∈ S, ∀ y ∈ S, ‖dφ x - dφ y‖ ≤ L * ‖x - y‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    φ y ≤ φ x + dφ x (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let g : ℝ → ℝ := fun t ↦ φ (γ t) - t * dφ x (y - x) - (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := by
    intro t ht
    have hmem := hS hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • x + t • y = γ t := by
      dsimp [γ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [heq] at hmem
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (dφ (γ t) (y - x) - dφ x (y - x) - L * t * ‖y - x‖ ^ 2) t := by
    intro t ht
    have h1 := (hφ (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hγ_deriv t)
    have h2 : HasDerivAt (fun s ↦ s * dφ x (y - x)) (dφ x (y - x)) t := by
      simpa using (hasDerivAt_id t).mul_const (dφ x (y - x))
    have h3 : HasDerivAt (fun s ↦ (L / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        (L * t * ‖y - x‖ ^ 2) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖y - x‖ ^ 2)
      convert hp using 1
      ring
    exact (h1.sub h2).sub h3
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ (by norm_num : (0 : ℝ) < 1)
    hg_cont (fun t ht ↦ hg_deriv t (Set.Ioo_subset_Icc_self ht))
  have hslope' : dφ (γ c) (y - x) - dφ x (y - x) - L * c * ‖y - x‖ ^ 2 = g 1 - g 0 := by
    simpa using hslope
  have hle : dφ (γ c) (y - x) - dφ x (y - x) ≤ L * c * ‖y - x‖ ^ 2 := by
    have hsub : dφ (γ c) (y - x) - dφ x (y - x) = (dφ (γ c) - dφ x) (y - x) := rfl
    rw [hsub]
    calc (dφ (γ c) - dφ x) (y - x)
        ≤ ‖(dφ (γ c) - dφ x) (y - x)‖ := Real.le_norm_self _
      _ ≤ ‖dφ (γ c) - dφ x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖γ c - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right
          (hL (γ c) (hγ_mem c (Set.Ioo_subset_Icc_self hc)) x hx) (norm_nonneg _)
      _ = L * c * ‖y - x‖ ^ 2 := by
          have hγc : γ c - x = c • (y - x) := by dsimp [γ]; abel
          rw [hγc, norm_smul, Real.norm_of_nonneg hc.1.le]
          ring
  have hg_le : g 1 ≤ g 0 := by linarith
  have hg1 : g 1 = φ y - dφ x (y - x) - (L / 2) * ‖y - x‖ ^ 2 := by
    dsimp [g, γ]
    simp
  have hg0 : g 0 = φ x := by
    dsimp [g, γ]
    simp
  linarith

/-- Smooth quadratic descent inequality on the convex constraint set `bilevelParamSet` for any
valid gradient Lipschitz constant $L_s$. -/
theorem bilevelObjective_descent_le_of_lip {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high L_s : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (hL : ∀ θ₁ ∈ bilevelParamSet p m ε_low ε_high, ∀ θ₂ ∈ bilevelParamSet p m ε_low ε_high,
      ‖bilevelGrad K_p K_f z_ini u_tilde θ₁ - bilevelGrad K_p K_f z_ini u_tilde θ₂‖ ≤
        L_s * ‖θ₁ - θ₂‖)
    {θ₁ θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ₁ : θ₁ ∈ bilevelParamSet p m ε_low ε_high) (hθ₂ : θ₂ ∈ bilevelParamSet p m ε_low ε_high) :
    bilevelObjective K_p K_f z_ini u_tilde θ₂ ≤
      bilevelObjective K_p K_f z_ini u_tilde θ₁ +
        ⟪bilevelGrad K_p K_f z_ini u_tilde θ₁, θ₂ - θ₁⟫_ℝ + (L_s / 2) * ‖θ₂ - θ₁‖ ^ 2 := by
  let toD := InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
  have hfd : ∀ z ∈ bilevelParamSet p m ε_low ε_high,
      HasFDerivAt (bilevelObjective K_p K_f z_ini u_tilde)
        (toD (bilevelGrad K_p K_f z_ini u_tilde z)) z := fun z hz ↦
    hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_bilevelObjective K_p K_f z_ini u_tilde
        (bilevelParamSet_subset_posDefParamCone hε hz))
  have hlip : ∀ x ∈ bilevelParamSet p m ε_low ε_high, ∀ y ∈ bilevelParamSet p m ε_low ε_high,
      ‖toD (bilevelGrad K_p K_f z_ini u_tilde x) -
        toD (bilevelGrad K_p K_f z_ini u_tilde y)‖ ≤ L_s * ‖x - y‖ := by
    intro x hx y hy
    rw [← map_sub, toD.norm_map]
    exact hL x hx y hy
  simpa [toD, InnerProductSpace.toDual_apply_apply] using
    smooth_descent_upper_bound_local (convex_bilevelParamSet p m ε_low ε_high)
      hfd hlip hθ₁ hθ₂

/-- Smooth quadratic descent inequality on `bilevelParamSet` with the explicit Ghadimi–Wang
Lipschitz constant `bilevelGradLipschitzConst`. -/
theorem bilevelObjective_descent_le {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}
    {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ₁ θ₂ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ₁ : θ₁ ∈ bilevelParamSet p m ε_low ε_high) (hθ₂ : θ₂ ∈ bilevelParamSet p m ε_low ε_high) :
    bilevelObjective K_p K_f z_ini u_tilde θ₂ ≤
      bilevelObjective K_p K_f z_ini u_tilde θ₁ +
        ⟪bilevelGrad K_p K_f z_ini u_tilde θ₁, θ₂ - θ₁⟫_ℝ +
        (bilevelGradLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde / 2) * ‖θ₂ - θ₁‖ ^ 2 :=
  bilevelObjective_descent_le_of_lip hε K_p K_f z_ini u_tilde
    (fun _ h₁ _ h₂ ↦ norm_bilevelGrad_sub_le_ghadimiLipschitzConst hε hle K_p K_f z_ini u_tilde
      h₁ h₂) hθ₁ hθ₂

end Papers.arxiv_2409_10884
