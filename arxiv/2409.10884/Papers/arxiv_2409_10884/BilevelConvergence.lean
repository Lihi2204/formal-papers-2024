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

public import Papers.arxiv_2409_10884.BilevelSmoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bi-Level IOC Algorithm 2, Inner Linear Convergence, and Projected Convergence

This module formalizes under standard Lean axioms the algorithmic convergence theory for
Algorithm 2 and Theorem 2 of `arXiv:2409.10884`:
1. Lower-level gradient descent (`bloInnerStep`, `bloInnerIter`), the strong-convexity error bound
   `norm_sub_innerOptInput_le_of_innerGrad`, geometric contraction for $0 < \beta < 2 / L_u$, and
   finite inner-loop termination (`exists_bloInnerIter_grad_lt`).
2. Approximate hypergradients (`approxBilevelGrad`, `approxHalfBilevelGrad`), their explicit
   linear-plus-quadratic error bound (`norm_approxBilevelGrad_sub_bilevelGrad_le`), error
   summability, projected gradient mapping (`projGradMapping`), and Algorithm 2 iterate predicate
   (`IsBLOIterateSeq`, `exists_bloIterateSeq`).
3. Sharp repaired projected convergence (`blo_projected_convergence_of_lip`,
   `blo_projected_convergence`) for $0 < \alpha$ with $\alpha L_s < 2$: square-summable step
   increments, $\|G_\alpha(\theta_k)\|_2 \to 0$, and constrained first-order stationarity of every
   cluster point, plus interior recovery (`blo_grad_tendsto_zero_of_eventually_step_mem`,
   `blo_grad_tendsto_zero_of_eventually_interior`).
4. Genuine minimal-LTI boundary counterexample (`theorem2_boundary_counterexample`) showing that
   literal $\|\nabla \mathcal{S}(\theta_k)\|_2 \to 0$ fails on $\partial \mathcal{D}$ for a
   controllable, observable $1$D system with persistently exciting data and a forward-LQ-optimal
   expert trajectory.

## Source correspondence & errata

Corresponds to `main.tex` Algorithm 2 (`\label{blo-alg}`, lines
702–731), Theorem 2 (`\label{blo-conv}`, lines 738–747), and Appendix D (`\label{th-3-pf}`, lines
1246–1255). Two discrepancies are formalized: (1) line 725 omits the factor of $2$ from
$\nabla_u l(u) = 2(u - \tilde{u})$ (related via `isBLOIterateSeq_iff_halfGrad`); (2) lines 738–744
claim unconstrained $\|\nabla \mathcal{S}(\theta_k)\| \to 0$ without step-size or interior
conditions, refuted on $\partial \mathcal{D}$ by `theorem2_boundary_counterexample` and repaired
sharply by `blo_projected_convergence`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2409_10884

variable {ι_ini : Type*} [Fintype ι_ini] {N m p : ℕ}

/-! ### 1. Algorithm 2 Inner Loop, Strong-Convexity Error Bound, and Linear Convergence -/

private lemma norm_transpose_toEuclideanLin_le_local {ι₁ ι₂ : Type*}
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
    calc ⟪y, A.toEuclideanLin w⟫_ℝ ≤ ‖y‖ * ‖A.toEuclideanLin w‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (C * ‖w‖) := mul_le_mul_of_nonneg_left (hA w) (norm_nonneg y)
      _ = C * ‖y‖ * ‖w‖ := by ring
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · rw [← hw0]; exact mul_nonneg hC (norm_nonneg y)
  · nlinarith

/-- One gradient descent step $u \mapsto u - \beta \nabla_u J(u; \theta)$ of the lower-level
LQ optimization loop in Algorithm 2. -/
noncomputable def bloInnerStep
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (β : ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u : EuclideanSpace ℝ (Fin N × Fin m)) : EuclideanSpace ℝ (Fin N × Fin m) :=
  u - β • innerGrad K_p K_f z_ini θ u

/-- Unapplied definitional unfolding of `bloInnerStep`. -/
theorem bloInnerStep_def (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ) (β : ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    bloInnerStep K_p K_f z_ini β θ = fun u ↦ u - β • innerGrad K_p K_f z_ini θ u := by rfl

@[simp, grind =] theorem bloInnerStep_apply (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ) (β : ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u : EuclideanSpace ℝ (Fin N × Fin m)) (q : Fin N × Fin m) :
    (bloInnerStep K_p K_f z_ini β θ u).ofLp q =
      u.ofLp q - β * (innerGrad K_p K_f z_ini θ u).ofLp q := by rfl

/-- Lower-level gradient descent iterates $u_{i, k}$ generated by iterating `bloInnerStep`. -/
noncomputable def bloInnerIter (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ) (β : ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u₀ : EuclideanSpace ℝ (Fin N × Fin m)) (i : ℕ) : EuclideanSpace ℝ (Fin N × Fin m) :=
  (bloInnerStep K_p K_f z_ini β θ)^[i] u₀

/-- Unapplied definitional unfolding of `bloInnerIter`. -/
theorem bloInnerIter_def (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ) (β : ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u₀ : EuclideanSpace ℝ (Fin N × Fin m)) :
    bloInnerIter K_p K_f z_ini β θ u₀ =
      fun i ↦ (bloInnerStep K_p K_f z_ini β θ)^[i] u₀ := by rfl

@[simp, grind =] theorem bloInnerIter_zero (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ) (β : ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u₀ : EuclideanSpace ℝ (Fin N × Fin m)) :
    bloInnerIter K_p K_f z_ini β θ u₀ 0 = u₀ := by rfl

@[simp, grind =] theorem bloInnerIter_succ (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ) (β : ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u₀ : EuclideanSpace ℝ (Fin N × Fin m)) (i : ℕ) :
    bloInnerIter K_p K_f z_ini β θ u₀ (i + 1) =
      bloInnerStep K_p K_f z_ini β θ (bloInnerIter K_p K_f z_ini β θ u₀ i) := by
  rw [bloInnerIter_def]; dsimp only; exact Function.iterate_succ_apply' _ i u₀

/-- Strong-convexity error bound on the lower-level LQ problem:
$\|u - u^*_\theta\|_2 \le (2 \underline{\varepsilon})^{-1} \|\nabla_u J(u; \theta)\|_2$
for every $\theta \in \mathcal{D}$ and every control input $u$. -/
theorem norm_sub_innerOptInput_le_of_innerGrad {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    ‖u - innerOptInput K_p K_f z_ini θ‖ ≤
      (2 * ε_low)⁻¹ * ‖innerGrad K_p K_f z_ini θ u‖ := by
  have hcone := bilevelParamSet_subset_posDefParamCone hε hθ
  have hmono := inner_innerGrad_sub_ge hε K_p K_f z_ini hθ u (innerOptInput K_p K_f z_ini θ)
  rw [innerGrad_innerOptInput_eq_zero K_p K_f z_ini hcone, sub_zero,
    innerStrongConvexityConst_def] at hmono
  have hle : 2 * ε_low * ‖u - innerOptInput K_p K_f z_ini θ‖ ^ 2 ≤
      ‖u - innerOptInput K_p K_f z_ini θ‖ * ‖innerGrad K_p K_f z_ini θ u‖ :=
    hmono.trans (real_inner_le_norm _ _)
  rcases eq_or_lt_of_le (norm_nonneg (u - innerOptInput K_p K_f z_ini θ)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (inv_nonneg.mpr (by linarith)) (norm_nonneg _)
  · have hmul : 2 * ε_low * ‖u - innerOptInput K_p K_f z_ini θ‖ ≤
        ‖innerGrad K_p K_f z_ini θ u‖ := by nlinarith
    calc ‖u - innerOptInput K_p K_f z_ini θ‖
        = (2 * ε_low)⁻¹ * (2 * ε_low * ‖u - innerOptInput K_p K_f z_ini θ‖) := by field_simp
      _ ≤ (2 * ε_low)⁻¹ * ‖innerGrad K_p K_f z_ini θ u‖ :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (by linarith))

/-- Tolerance-form strong-convexity error bound on `bilevelParamSet`. -/
theorem norm_sub_innerOptInput_le_of_innerGrad_le {ε_low ε_high ε_k : ℝ} (hε : 0 < ε_low)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) {u : EuclideanSpace ℝ (Fin N × Fin m)}
    (hgrad : ‖innerGrad K_p K_f z_ini θ u‖ ≤ ε_k) :
    ‖u - innerOptInput K_p K_f z_ini θ‖ ≤ (2 * ε_low)⁻¹ * ε_k :=
  (norm_sub_innerOptInput_le_of_innerGrad hε K_p K_f z_ini hθ u).trans
    (mul_le_mul_of_nonneg_left hgrad (inv_nonneg.mpr (by linarith)))

/-- Spectral contraction factor $\rho = \max(|1 - \beta \mu_j|, |1 - \beta L_u|)$ of lower-level
gradient descent with step size $\beta$ on `bilevelParamSet`. -/
noncomputable def innerContractionRate (ε_low ε_high : ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (β : ℝ) : ℝ :=
  max |1 - β * innerStrongConvexityConst ε_low| |1 - β * innerSmoothnessConst ε_high K_f|

/-- Definitional unfolding of `innerContractionRate`. -/
theorem innerContractionRate_def (ε_low ε_high : ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (β : ℝ) :
    innerContractionRate ε_low ε_high K_f β =
      max |1 - β * innerStrongConvexityConst ε_low|
        |1 - β * innerSmoothnessConst ε_high K_f| := by rfl

/-- Nonnegativity of `innerContractionRate`. -/
theorem innerContractionRate_nonneg (ε_low ε_high : ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (β : ℝ) :
    0 ≤ innerContractionRate ε_low ε_high K_f β := by
  rw [innerContractionRate_def]; exact le_max_of_le_left (abs_nonneg _)

/-- Strict contractivity `innerContractionRate ε_low ε_high K_f β < 1` for $0 < \beta < 2 / L_u$. -/
theorem innerContractionRate_lt_one {ε_low ε_high β : ℝ}
    (hε : 0 < ε_low) (hle : ε_low ≤ ε_high) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (hβ_pos : 0 < β) (hβ_lt : β < 2 / innerSmoothnessConst ε_high K_f) :
    innerContractionRate ε_low ε_high K_f β < 1 := by
  have hK : 0 ≤ Matrix.spectralNorm K_f ^ 2 := sq_nonneg _
  have hLu_pos : 0 < innerSmoothnessConst ε_high K_f := by
    rw [innerSmoothnessConst_def]; nlinarith
  have hμ_le_Lu : innerStrongConvexityConst ε_low ≤ innerSmoothnessConst ε_high K_f := by
    rw [innerStrongConvexityConst_def, innerSmoothnessConst_def]; nlinarith
  have hβLu : β * innerSmoothnessConst ε_high K_f < 2 := (lt_div_iff₀ hLu_pos).mp hβ_lt
  have hβμ_pos : 0 < β * innerStrongConvexityConst ε_low := by
    rw [innerStrongConvexityConst_def]; positivity
  have hβμ_le := mul_le_mul_of_nonneg_left hμ_le_Lu hβ_pos.le
  rw [innerContractionRate_def, max_lt_iff, abs_lt, abs_lt]
  constructor <;> constructor <;> linarith

/-- One-step contraction of `bloInnerStep` around $u^*_\theta$ with rate `innerContractionRate`. -/
theorem norm_bloInnerStep_sub_innerOptInput_le {ε_low ε_high β : ℝ} (hε : 0 < ε_low) (hβ_nn : 0 ≤ β)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u : EuclideanSpace ℝ (Fin N × Fin m)) :
    ‖bloInnerStep K_p K_f z_ini β θ u - innerOptInput K_p K_f z_ini θ‖ ≤
      innerContractionRate ε_low ε_high K_f β * ‖u - innerOptInput K_p K_f z_ini θ‖ := by
  let H := bilevelHessianMat K_f θ
  let e := u - innerOptInput K_p K_f z_ini θ
  let ρ := innerContractionRate ε_low ε_high K_f β
  have hcone := bilevelParamSet_subset_posDefParamCone hε hθ
  have hsymm : H.IsSymm := (posDef_bilevelHessianMat K_f hcone).isHermitian
  let T : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ := 1 - (2 * β) • H
  have hTsymm : T.IsSymm := by
    dsimp [T]; rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, hsymm.eq]
  have hstep : bloInnerStep K_p K_f z_ini β θ u - innerOptInput K_p K_f z_ini θ =
      T.toEuclideanLin e := by
    rw [bloInnerStep_def]; dsimp only
    rw [sub_right_comm, innerGrad_eq_two_smul_hessian_sub K_p K_f z_ini hcone u]
    ext q
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change e.ofLp q - β * (2 * (H *ᵥ e.ofLp) q) = ((1 - (2 * β) • H) *ᵥ e.ofLp) q
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hstep]
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hTsymm)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin N × Fin m)) =
      Fintype.card (Fin N × Fin m) := finrank_euclideanSpace
  let b := hS.eigenvectorBasis hfin
  have hsq : ‖T.toEuclideanLin e‖ ^ 2 ≤ (ρ * ‖e‖) ^ 2 := by
    rw [LinearMap.sq_norm_apply_eq_sum_of_eigenbasis _ b
      (fun i ↦ hS.apply_eigenvectorBasis hfin i) e, mul_pow]
    have hnorm : ∑ i : Fin (Fintype.card (Fin N × Fin m)), ‖b.repr e i‖ ^ 2 = ‖e‖ ^ 2 := by
      simp_rw [b.repr_apply_apply]; exact b.sum_sq_norm_inner_right e
    rw [← hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hbi : ‖b i‖ = 1 := b.norm_eq_one i
    have heig : ⟪b i, T.toEuclideanLin (b i)⟫_ℝ = hS.eigenvalues hfin i := by
      rw [hS.apply_eigenvectorBasis hfin i, RCLike.real_smul_eq_coe_smul (K := ℝ),
        real_inner_smul_right, real_inner_self_eq_norm_sq, hbi, one_pow, mul_one]; rfl
    have hTquad : ⟪b i, T.toEuclideanLin (b i)⟫_ℝ =
        1 - 2 * β * ⟪b i, H.toEuclideanLin (b i)⟫_ℝ := by
      have hTv : T.toEuclideanLin (b i) = b i - (2 * β) • H.toEuclideanLin (b i) := by
        ext q
        change ((1 - (2 * β) • H) *ᵥ (b i).ofLp) q = (b i).ofLp q - 2 * β * (H *ᵥ (b i).ofLp) q
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hTv, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hbi, one_pow]
    have hlow : ε_low ≤ ⟪b i, H.toEuclideanLin (b i)⟫_ℝ := by
      simpa [hbi] using inner_bilevelHessianMat_ge hε K_f hθ (b i)
    have hhigh : ⟪b i, H.toEuclideanLin (b i)⟫_ℝ ≤
        ε_high * (Matrix.spectralNorm K_f ^ 2 + 1) := by
      simpa [hbi] using inner_bilevelHessianMat_le hε K_f hθ (b i)
    have habs : |(hS.eigenvalues hfin i : ℝ)| ≤ ρ := by
      rw [← heig, hTquad, abs_le]
      have h1 : 1 - β * innerSmoothnessConst ε_high K_f ≤
          1 - 2 * β * ⟪b i, H.toEuclideanLin (b i)⟫_ℝ := by
        rw [innerSmoothnessConst_def]; nlinarith
      have h2 : 1 - 2 * β * ⟪b i, H.toEuclideanLin (b i)⟫_ℝ ≤
          1 - β * innerStrongConvexityConst ε_low := by
        rw [innerStrongConvexityConst_def]; nlinarith
      have hρ1 : -ρ ≤ 1 - β * innerStrongConvexityConst ε_low ∧
          1 - β * innerStrongConvexityConst ε_low ≤ ρ :=
        abs_le.mp (le_max_left _ _)
      have hρ2 : -ρ ≤ 1 - β * innerSmoothnessConst ε_high K_f ∧
          1 - β * innerSmoothnessConst ε_high K_f ≤ ρ :=
        abs_le.mp (le_max_right _ _)
      constructor <;> linarith
    change ‖(hS.eigenvalues hfin i : ℝ)‖ ^ 2 ≤ ρ ^ 2
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (innerContractionRate_nonneg ε_low ε_high K_f β) (norm_nonneg e))).mp hsq

/-- Geometric linear convergence bound $\|u_i - u^*_\theta\|_2 \le \rho^i \|u_0 - u^*_\theta\|_2$
for `bloInnerIter`. -/
theorem norm_bloInnerIter_sub_innerOptInput_le {ε_low ε_high β : ℝ} (hε : 0 < ε_low) (hβ_nn : 0 ≤ β)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u₀ : EuclideanSpace ℝ (Fin N × Fin m)) (i : ℕ) :
    ‖bloInnerIter K_p K_f z_ini β θ u₀ i - innerOptInput K_p K_f z_ini θ‖ ≤
      innerContractionRate ε_low ε_high K_f β ^ i * ‖u₀ - innerOptInput K_p K_f z_ini θ‖ := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [bloInnerIter_succ, pow_succ', mul_assoc]
    exact (norm_bloInnerStep_sub_innerOptInput_le hε hβ_nn K_p K_f z_ini hθ _).trans
      (mul_le_mul_of_nonneg_left ih (innerContractionRate_nonneg ε_low ε_high K_f β))

/-- Convergence of `bloInnerIter` to $u^*_\theta$ for any step size $0 < \beta < 2 / L_u$. -/
theorem tendsto_bloInnerIter {ε_low ε_high β : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 2 / innerSmoothnessConst ε_high K_f)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u₀ : EuclideanSpace ℝ (Fin N × Fin m)) :
    Filter.Tendsto (bloInnerIter K_p K_f z_ini β θ u₀) Filter.atTop
      (𝓝 (innerOptInput K_p K_f z_ini θ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_bloInnerIter_sub_innerOptInput_le hε hβ_pos.le K_p K_f z_ini hθ u₀) ?_
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (innerContractionRate_nonneg ε_low ε_high K_f β)
    (innerContractionRate_lt_one hε hle K_f hβ_pos hβ_lt)
  simpa using hpow.mul_const ‖u₀ - innerOptInput K_p K_f z_ini θ‖

/-- Geometric decay bound on the lower-level gradient norm along `bloInnerIter`. -/
theorem norm_innerGrad_bloInnerIter_le {ε_low ε_high β : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (hβ_nn : 0 ≤ β) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u₀ : EuclideanSpace ℝ (Fin N × Fin m)) (i : ℕ) :
    ‖innerGrad K_p K_f z_ini θ (bloInnerIter K_p K_f z_ini β θ u₀ i)‖ ≤
      innerSmoothnessConst ε_high K_f * innerContractionRate ε_low ε_high K_f β ^ i *
        ‖u₀ - innerOptInput K_p K_f z_ini θ‖ := by
  have hLu_nn : 0 ≤ innerSmoothnessConst ε_high K_f := by
    rw [innerSmoothnessConst_def]; have := sq_nonneg (Matrix.spectralNorm K_f); nlinarith
  have hlip := norm_innerGrad_sub_le hε K_p K_f z_ini hθ
    (bloInnerIter K_p K_f z_ini β θ u₀ i) (innerOptInput K_p K_f z_ini θ)
  rw [innerGrad_innerOptInput_eq_zero K_p K_f z_ini
    (bilevelParamSet_subset_posDefParamCone hε hθ), sub_zero] at hlip
  calc ‖innerGrad K_p K_f z_ini θ (bloInnerIter K_p K_f z_ini β θ u₀ i)‖
      ≤ innerSmoothnessConst ε_high K_f *
          ‖bloInnerIter K_p K_f z_ini β θ u₀ i - innerOptInput K_p K_f z_ini θ‖ := hlip
    _ ≤ innerSmoothnessConst ε_high K_f *
          (innerContractionRate ε_low ε_high K_f β ^ i *
            ‖u₀ - innerOptInput K_p K_f z_ini θ‖) :=
        mul_le_mul_of_nonneg_left
          (norm_bloInnerIter_sub_innerOptInput_le hε hβ_nn K_p K_f z_ini hθ u₀ i) hLu_nn
    _ = innerSmoothnessConst ε_high K_f * innerContractionRate ε_low ε_high K_f β ^ i *
          ‖u₀ - innerOptInput K_p K_f z_ini θ‖ := by ring

/-- Finite termination of the inner while-loop in Algorithm 2: for every $\epsilon > 0$ and
$0 < \beta < 2 / L_u$, there exists $i \in \mathbb{N}$ with
$\|\nabla_u J(u_i; \theta)\|_2 < \epsilon$. -/
theorem exists_bloInnerIter_grad_lt {ε_low ε_high β ε : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 2 / innerSmoothnessConst ε_high K_f)
    (hε_tol : 0 < ε)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u₀ : EuclideanSpace ℝ (Fin N × Fin m)) :
    ∃ i : ℕ, ‖innerGrad K_p K_f z_ini θ (bloInnerIter K_p K_f z_ini β θ u₀ i)‖ < ε := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (innerContractionRate_nonneg ε_low ε_high K_f β)
    (innerContractionRate_lt_one hε hle K_f hβ_pos hβ_lt)
  have htend : Filter.Tendsto (fun i : ℕ ↦ innerSmoothnessConst ε_high K_f *
        innerContractionRate ε_low ε_high K_f β ^ i * ‖u₀ - innerOptInput K_p K_f z_ini θ‖)
      Filter.atTop (𝓝 0) := by
    simpa using (hpow.const_mul (innerSmoothnessConst ε_high K_f)).mul_const
      ‖u₀ - innerOptInput K_p K_f z_ini θ‖
  obtain ⟨i, hi⟩ := (htend.eventually (gt_mem_nhds hε_tol)).exists
  exact ⟨i, (norm_innerGrad_bloInnerIter_le hε hle hβ_pos.le K_p K_f z_ini hθ u₀ i).trans_lt hi⟩

/-! ### 2. Approximate Hypergradient, Projected Gradient Mapping, and Algorithm 2 Iterates -/

/-- Approximate hypergradient $\hat{g}(\theta, \bar{u}) = 2 \tilde{\Phi}(\bar{u})^T H(\theta)^{-1}
(\tilde{u} - \bar{u})$ evaluated at an approximate inner minimizer $\bar{u}$. -/
noncomputable def approxBilevelGrad (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u_bar : EuclideanSpace ℝ (Fin N × Fin m)) :
    EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :=
  WithLp.toLp 2 ((2 : ℝ) • ((simplifiedPhiMatrix K_p K_f z_ini u_bar.ofLp)ᵀ *ᵥ
    ((bilevelHessianMat K_f θ)⁻¹ *ᵥ (u_tilde - u_bar.ofLp))))

/-- Unapplied definitional unfolding of `approxBilevelGrad`. -/
theorem approxBilevelGrad_def (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    approxBilevelGrad K_p K_f z_ini u_tilde θ = fun u_bar ↦ WithLp.toLp 2 ((2 : ℝ) •
      ((simplifiedPhiMatrix K_p K_f z_ini u_bar.ofLp)ᵀ *ᵥ
        ((bilevelHessianMat K_f θ)⁻¹ *ᵥ (u_tilde - u_bar.ofLp)))) := by rfl

@[simp, grind =] theorem approxBilevelGrad_apply (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u_bar : EuclideanSpace ℝ (Fin N × Fin m))
    (idx : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :
    (approxBilevelGrad K_p K_f z_ini u_tilde θ u_bar).ofLp idx =
      2 * (((simplifiedPhiMatrix K_p K_f z_ini u_bar.ofLp)ᵀ *ᵥ
        ((bilevelHessianMat K_f θ)⁻¹ *ᵥ (u_tilde - u_bar.ofLp))) idx) := by rfl

/-- Exact consistency: at $\bar{u} = u^*_\theta$, `approxBilevelGrad` coincides with `bilevelGrad`.
-/
@[simp] theorem approxBilevelGrad_innerOptInput (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    approxBilevelGrad K_p K_f z_ini u_tilde θ (innerOptInput K_p K_f z_ini θ) =
      bilevelGrad K_p K_f z_ini u_tilde θ := by ext idx; simp

/-- Literal unscaled outer step direction $\tilde{\Phi}(\bar{u})^T H(\theta)^{-1}
(\tilde{u} - \bar{u})$ in Algorithm 2 (omitting the factor of $2$ from $\nabla_u l$). -/
noncomputable def approxHalfBilevelGrad (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u_bar : EuclideanSpace ℝ (Fin N × Fin m)) :
    EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :=
  WithLp.toLp 2 ((simplifiedPhiMatrix K_p K_f z_ini u_bar.ofLp)ᵀ *ᵥ
    ((bilevelHessianMat K_f θ)⁻¹ *ᵥ (u_tilde - u_bar.ofLp)))

/-- Unapplied definitional unfolding of `approxHalfBilevelGrad`. -/
theorem approxHalfBilevelGrad_def (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    approxHalfBilevelGrad K_p K_f z_ini u_tilde θ = fun u_bar ↦ WithLp.toLp 2
      ((simplifiedPhiMatrix K_p K_f z_ini u_bar.ofLp)ᵀ *ᵥ
        ((bilevelHessianMat K_f θ)⁻¹ *ᵥ (u_tilde - u_bar.ofLp))) := by rfl

@[simp, grind =] theorem approxHalfBilevelGrad_apply (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u_bar : EuclideanSpace ℝ (Fin N × Fin m))
    (idx : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :
    (approxHalfBilevelGrad K_p K_f z_ini u_tilde θ u_bar).ofLp idx =
      ((simplifiedPhiMatrix K_p K_f z_ini u_bar.ofLp)ᵀ *ᵥ
        ((bilevelHessianMat K_f θ)⁻¹ *ᵥ (u_tilde - u_bar.ofLp))) idx := by rfl

/-- Exact factor-of-$2$ identity relating `approxHalfBilevelGrad` to `approxBilevelGrad`. -/
theorem approxHalfBilevelGrad_eq_half_smul (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u_bar : EuclideanSpace ℝ (Fin N × Fin m)) :
    approxHalfBilevelGrad K_p K_f z_ini u_tilde θ u_bar =
      (2 : ℝ)⁻¹ • approxBilevelGrad K_p K_f z_ini u_tilde θ u_bar := by ext idx; simp

/-- Re-parameterization identity: a step $\alpha_{\mathrm{alg}}$ along `approxHalfBilevelGrad`
equals a step $\alpha_{\mathrm{alg}} / 2$ along `approxBilevelGrad`. -/
theorem sub_smul_approxHalfBilevelGrad (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (α_alg : ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u_bar : EuclideanSpace ℝ (Fin N × Fin m)) :
    θ - α_alg • approxHalfBilevelGrad K_p K_f z_ini u_tilde θ u_bar =
      θ - (α_alg / 2) • approxBilevelGrad K_p K_f z_ini u_tilde θ u_bar := by
  rw [approxHalfBilevelGrad_eq_half_smul, smul_smul, div_eq_mul_inv]

/-- Explicit linear coefficient $C_1$ in the hypergradient approximation error bound. -/
noncomputable def approxGradLinErrConst (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) : ℝ :=
  (hessianLipschitzConst p m K_f * upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde +
    2 * mixedGradNormBound ε_low ε_high K_p K_f z_ini) / innerStrongConvexityConst ε_low

/-- Definitional unfolding of `approxGradLinErrConst`. -/
theorem approxGradLinErrConst_def (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) :
    approxGradLinErrConst ε_low ε_high K_p K_f z_ini u_tilde =
      (hessianLipschitzConst p m K_f * upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde +
        2 * mixedGradNormBound ε_low ε_high K_p K_f z_ini) /
      innerStrongConvexityConst ε_low := by rfl

/-- Explicit quadratic coefficient $C_2 = 2 L_{j_{u\theta}} / \mu_j$ in the hypergradient
approximation error bound. -/
noncomputable def approxGradQuadErrConst (p m : ℕ) (ε_low : ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) : ℝ :=
  2 * hessianLipschitzConst p m K_f / innerStrongConvexityConst ε_low

/-- Definitional unfolding of `approxGradQuadErrConst`. -/
theorem approxGradQuadErrConst_def (p m : ℕ) (ε_low : ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) :
    approxGradQuadErrConst p m ε_low K_f =
      2 * hessianLipschitzConst p m K_f / innerStrongConvexityConst ε_low := by rfl

/-- Explicit global hypergradient approximation error bound for every $\theta \in \mathcal{D}$
and every approximate inner solution $\bar{u}$:
$\|\hat{g}(\theta, \bar{u}) - \nabla \mathcal{S}(\theta)\|_2 \le C_1 \|\bar{u} - u^*_\theta\|_2 +
C_2 \|\bar{u} - u^*_\theta\|_2^2$. -/
theorem norm_approxBilevelGrad_sub_bilevelGrad_le {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (hle : ε_low ≤ ε_high) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) (u_bar : EuclideanSpace ℝ (Fin N × Fin m)) :
    ‖approxBilevelGrad K_p K_f z_ini u_tilde θ u_bar -
        bilevelGrad K_p K_f z_ini u_tilde θ‖ ≤
      approxGradLinErrConst ε_low ε_high K_p K_f z_ini u_tilde *
          ‖u_bar - innerOptInput K_p K_f z_ini θ‖ +
        approxGradQuadErrConst p m ε_low K_f *
          ‖u_bar - innerOptInput K_p K_f z_ini θ‖ ^ 2 := by
  let u_star := innerOptInput K_p K_f z_ini θ
  let e := u_bar - u_star
  let d : EuclideanSpace ℝ (Fin N × Fin m) := WithLp.toLp 2 u_tilde - u_star
  let Φ_bar := simplifiedPhiMatrix K_p K_f z_ini u_bar.ofLp
  let Φ_star := simplifiedPhiMatrix K_p K_f z_ini u_star.ofLp
  let Hinv := (bilevelHessianMat K_f θ)⁻¹
  let t1 := ((Φ_bar - Φ_star)ᵀ).toEuclideanLin (Hinv.toEuclideanLin d)
  let t2 := (Φ_starᵀ).toEuclideanLin (Hinv.toEuclideanLin e)
  let t3 := ((Φ_bar - Φ_star)ᵀ).toEuclideanLin (Hinv.toEuclideanLin e)
  have hsplit : approxBilevelGrad K_p K_f z_ini u_tilde θ u_bar -
      bilevelGrad K_p K_f z_ini u_tilde θ = (2 : ℝ) • (t1 - t2 - t3) := by
    ext idx
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, approxBilevelGrad_apply,
      bilevelGrad_apply]
    change 2 * ((Φ_barᵀ *ᵥ (Hinv *ᵥ (u_tilde - u_bar.ofLp))) idx) -
        2 * ((Φ_starᵀ *ᵥ (Hinv *ᵥ (u_tilde - u_star.ofLp))) idx) =
      2 * ((((Φ_bar - Φ_star)ᵀ *ᵥ (Hinv *ᵥ (u_tilde - u_star.ofLp))) idx -
        (Φ_starᵀ *ᵥ (Hinv *ᵥ (u_bar.ofLp - u_star.ofLp))) idx) -
        ((Φ_bar - Φ_star)ᵀ *ᵥ (Hinv *ᵥ (u_bar.ofLp - u_star.ofLp))) idx)
    have hvec : u_tilde - u_bar.ofLp = (u_tilde - u_star.ofLp) - (u_bar.ofLp - u_star.ofLp) := by
      ext q; simp only [Pi.sub_apply]; ring
    rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.transpose_sub, Matrix.sub_mulVec,
      Matrix.sub_mulVec]; simp only [Pi.sub_apply]; ring
  have hΦ_star_tr : ∀ v : EuclideanSpace ℝ (Fin N × Fin m),
      ‖(Φ_starᵀ).toEuclideanLin v‖ ≤
        (mixedGradNormBound ε_low ε_high K_p K_f z_ini / 2) * ‖v‖ := by
    refine norm_transpose_toEuclideanLin_le_local Φ_star
      (div_nonneg (mixedGradNormBound_nonneg hε hle K_p K_f z_ini) (by norm_num)) fun δ ↦ ?_
    have hsm := norm_two_smul_simplifiedPhiMatrix_innerOptInput_le hε K_p K_f z_ini hθ δ
    rw [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_ofNat] at hsm; linarith
  have hd_le : ‖d‖ ≤ upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde / 2 := by
    have hg := norm_upperLossGrad_innerOptInput_le hε K_p K_f z_ini u_tilde hθ
    rw [upperLossGrad_def] at hg; dsimp only at hg
    rw [norm_smul, Real.norm_ofNat, norm_sub_rev] at hg; linarith
  have hHinv_d : ‖Hinv.toEuclideanLin d‖ ≤
      ε_low⁻¹ * (upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde / 2) :=
    (norm_inv_bilevelHessianMat_toEuclideanLin_le hε K_f hθ d).trans
      (mul_le_mul_of_nonneg_left hd_le (inv_nonneg.mpr hε.le))
  have hHinv_e : ‖Hinv.toEuclideanLin e‖ ≤ ε_low⁻¹ * ‖e‖ :=
    norm_inv_bilevelHessianMat_toEuclideanLin_le hε K_f hθ e
  have hL : (p : ℝ) * Matrix.spectralNorm K_f ^ 2 + (m : ℝ) =
      hessianLipschitzConst p m K_f / 2 := by rw [hessianLipschitzConst_def]; ring
  have hT1 : ‖t1‖ ≤ (hessianLipschitzConst p m K_f / 2) * ‖e‖ *
      (ε_low⁻¹ * (upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde / 2)) := by
    have h1 := norm_transpose_simplifiedPhiMatrix_sub_le K_p K_f z_ini u_bar u_star
      (Hinv.toEuclideanLin d)
    rw [hL] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hHinv_d
      (mul_nonneg (div_nonneg (hessianLipschitzConst_nonneg p m K_f) (by norm_num))
        (norm_nonneg e)))
  have hT2 : ‖t2‖ ≤ (mixedGradNormBound ε_low ε_high K_p K_f z_ini / 2) * (ε_low⁻¹ * ‖e‖) :=
    (hΦ_star_tr _).trans (mul_le_mul_of_nonneg_left hHinv_e
      (div_nonneg (mixedGradNormBound_nonneg hε hle K_p K_f z_ini) (by norm_num)))
  have hT3 : ‖t3‖ ≤ (hessianLipschitzConst p m K_f / 2) * ‖e‖ * (ε_low⁻¹ * ‖e‖) := by
    have h1 := norm_transpose_simplifiedPhiMatrix_sub_le K_p K_f z_ini u_bar u_star
      (Hinv.toEuclideanLin e)
    rw [hL] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hHinv_e
      (mul_nonneg (div_nonneg (hessianLipschitzConst_nonneg p m K_f) (by norm_num))
        (norm_nonneg e)))
  rw [hsplit, norm_smul, Real.norm_ofNat, approxGradLinErrConst_def, approxGradQuadErrConst_def,
    innerStrongConvexityConst_def]
  have htri : ‖t1 - t2 - t3‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ :=
    (norm_sub_le (t1 - t2) t3).trans (add_le_add (norm_sub_le t1 t2) le_rfl)
  have hε_ne : ε_low ≠ 0 := hε.ne'
  calc 2 * ‖t1 - t2 - t3‖
      ≤ 2 * ((hessianLipschitzConst p m K_f / 2) * ‖e‖ *
            (ε_low⁻¹ * (upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde / 2)) +
          (mixedGradNormBound ε_low ε_high K_p K_f z_ini / 2) * (ε_low⁻¹ * ‖e‖) +
          (hessianLipschitzConst p m K_f / 2) * ‖e‖ * (ε_low⁻¹ * ‖e‖)) := by
        linarith [htri, hT1, hT2, hT3]
    _ = (hessianLipschitzConst p m K_f *
            upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde +
          2 * mixedGradNormBound ε_low ε_high K_p K_f z_ini) / (2 * ε_low) * ‖e‖ +
        2 * hessianLipschitzConst p m K_f / (2 * ε_low) * ‖e‖ ^ 2 := by field_simp

/-- Linear hypergradient error bound whenever $\|\bar{u} - u^*_\theta\|_2 \le R$. -/
theorem norm_approxBilevelGrad_sub_bilevelGrad_le_of_norm_le {ε_low ε_high R : ℝ} (hε : 0 < ε_low)
    (hle : ε_low ≤ ε_high) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) {u_bar : EuclideanSpace ℝ (Fin N × Fin m)}
    (hR : ‖u_bar - innerOptInput K_p K_f z_ini θ‖ ≤ R) :
    ‖approxBilevelGrad K_p K_f z_ini u_tilde θ u_bar -
        bilevelGrad K_p K_f z_ini u_tilde θ‖ ≤
      (approxGradLinErrConst ε_low ε_high K_p K_f z_ini u_tilde +
        approxGradQuadErrConst p m ε_low K_f * R) *
        ‖u_bar - innerOptInput K_p K_f z_ini θ‖ := by
  have hC2_nn : 0 ≤ approxGradQuadErrConst p m ε_low K_f := by
    rw [approxGradQuadErrConst_def, innerStrongConvexityConst_def]
    have hL := hessianLipschitzConst_nonneg p m K_f; positivity
  have hquad : ‖u_bar - innerOptInput K_p K_f z_ini θ‖ ^ 2 ≤
      R * ‖u_bar - innerOptInput K_p K_f z_ini θ‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  have h1 := norm_approxBilevelGrad_sub_bilevelGrad_le hε hle K_p K_f z_ini u_tilde hθ u_bar
  calc ‖approxBilevelGrad K_p K_f z_ini u_tilde θ u_bar -
          bilevelGrad K_p K_f z_ini u_tilde θ‖
      ≤ approxGradLinErrConst ε_low ε_high K_p K_f z_ini u_tilde *
            ‖u_bar - innerOptInput K_p K_f z_ini θ‖ +
          approxGradQuadErrConst p m ε_low K_f *
            (R * ‖u_bar - innerOptInput K_p K_f z_ini θ‖) :=
        h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hquad hC2_nn))
    _ = (approxGradLinErrConst ε_low ε_high K_p K_f z_ini u_tilde +
          approxGradQuadErrConst p m ε_low K_f * R) *
          ‖u_bar - innerOptInput K_p K_f z_ini θ‖ := by ring

/-- Summability of hypergradient approximation errors under nonnegative summable tolerances. -/
theorem summable_norm_approxBilevelGrad_sub_bilevelGrad {ε_low ε_high : ℝ} (hε : 0 < ε_low)
    (hle : ε_low ≤ ε_high) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) {ε : ℕ → ℝ} (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    {θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    {u_bar : ℕ → EuclideanSpace ℝ (Fin N × Fin m)}
    (hθ : ∀ k, θ k ∈ bilevelParamSet p m ε_low ε_high)
    (hgrad : ∀ k, ‖innerGrad K_p K_f z_ini (θ k) (u_bar k)‖ ≤ ε k) :
    Summable (fun k ↦ ‖approxBilevelGrad K_p K_f z_ini u_tilde (θ k) (u_bar k) -
      bilevelGrad K_p K_f z_ini u_tilde (θ k)‖) := by
  let R : ℝ := (2 * ε_low)⁻¹ * ∑' k, ε k
  let C : ℝ := (approxGradLinErrConst ε_low ε_high K_p K_f z_ini u_tilde +
    approxGradQuadErrConst p m ε_low K_f * R) * (2 * ε_low)⁻¹
  have hR_nn : 0 ≤ R := mul_nonneg (inv_nonneg.mpr (by linarith)) (tsum_nonneg hε_nn)
  have hC1_nn : 0 ≤ approxGradLinErrConst ε_low ε_high K_p K_f z_ini u_tilde := by
    rw [approxGradLinErrConst_def, innerStrongConvexityConst_def]
    have h1 := hessianLipschitzConst_nonneg p m K_f
    have h2 : 0 ≤ upperLossGradBound ε_low ε_high K_p K_f z_ini u_tilde := by
      rw [upperLossGradBound_def]
      have := innerOptRadius_nonneg hε hle K_p K_f z_ini; positivity
    have h3 := mixedGradNormBound_nonneg hε hle K_p K_f z_ini; positivity
  have hC2_nn : 0 ≤ approxGradQuadErrConst p m ε_low K_f := by
    rw [approxGradQuadErrConst_def, innerStrongConvexityConst_def]
    have := hessianLipschitzConst_nonneg p m K_f; positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hε_sum.mul_left C)
  have he_le := norm_sub_innerOptInput_le_of_innerGrad_le hε K_p K_f z_ini (hθ k) (hgrad k)
  have he_R : ‖u_bar k - innerOptInput K_p K_f z_ini (θ k)‖ ≤ R :=
    he_le.trans (mul_le_mul_of_nonneg_left (hε_sum.le_tsum k fun j _ ↦ hε_nn j)
      (inv_nonneg.mpr (by linarith)))
  have hlin := norm_approxBilevelGrad_sub_bilevelGrad_le_of_norm_le hε hle K_p K_f z_ini
    u_tilde (hθ k) he_R
  calc ‖approxBilevelGrad K_p K_f z_ini u_tilde (θ k) (u_bar k) -
          bilevelGrad K_p K_f z_ini u_tilde (θ k)‖
      ≤ (approxGradLinErrConst ε_low ε_high K_p K_f z_ini u_tilde +
          approxGradQuadErrConst p m ε_low K_f * R) * ((2 * ε_low)⁻¹ * ε k) :=
        hlin.trans (mul_le_mul_of_nonneg_left he_le (add_nonneg hC1_nn (mul_nonneg hC2_nn hR_nn)))
    _ = C * ε k := by dsimp [C]; ring

/-- Projected gradient mapping $G_\alpha(\theta) = \alpha^{-1}(\theta - \mathcal{P}_{\mathcal{D}}
(\theta - \alpha \nabla \mathcal{S}(\theta)))$ on `bilevelParamSet`. -/
noncomputable def projGradMapping (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (α : ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)) :
    EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :=
  α⁻¹ • (θ - Optimization.metricProj (bilevelParamSet p m ε_low ε_high)
    (θ - α • bilevelGrad K_p K_f z_ini u_tilde θ))

/-- Unapplied definitional unfolding of `projGradMapping`. -/
theorem projGradMapping_def (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (α : ℝ) :
    projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α = fun θ ↦
      α⁻¹ • (θ - Optimization.metricProj (bilevelParamSet p m ε_low ε_high)
        (θ - α • bilevelGrad K_p K_f z_ini u_tilde θ)) := by rfl

@[simp, grind =] theorem projGradMapping_apply (ε_low ε_high : ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) (α : ℝ)
    (θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (idx : TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :
    (projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α θ).ofLp idx =
      α⁻¹ * (θ.ofLp idx - (Optimization.metricProj (bilevelParamSet p m ε_low ε_high)
        (θ - α • bilevelGrad K_p K_f z_ini u_tilde θ)).ofLp idx) := by rfl

/-- Characterization of zeros of `projGradMapping` as normal-cone first-order stationarity
$-\nabla \mathcal{S}(\theta) \in N_{\mathcal{D}}(\theta)$. -/
theorem projGradMapping_eq_zero_iff_mem_normalCone {ε_low ε_high α : ℝ} (hle : ε_low ≤ ε_high)
    (hα : 0 < α) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) :
    projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α θ = 0 ↔
      -bilevelGrad K_p K_f z_ini u_tilde θ ∈
        Optimization.normalCone (bilevelParamSet p m ε_low ε_high) θ := by
  rw [projGradMapping_def]; dsimp only
  rw [smul_eq_zero, inv_eq_zero, or_iff_right hα.ne', sub_eq_zero,
    Optimization.eq_metricProj_iff (bilevelParamSet_nonempty hle)
      (isClosed_bilevelParamSet p m ε_low ε_high) (convex_bilevelParamSet p m ε_low ε_high),
    Optimization.mem_normalCone_iff]
  constructor <;> rintro ⟨_, h⟩ <;> refine ⟨hθ, fun η hη ↦ ?_⟩
  · have h1 := h η hη
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left] at h1
    rw [inner_neg_left]; nlinarith
  · have h1 := h η hη
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left]
    rw [inner_neg_left] at h1; nlinarith

/-- Variational-inequality characterization of zeros of `projGradMapping`. -/
theorem projGradMapping_eq_zero_iff_variational {ε_low ε_high α : ℝ} (hle : ε_low ≤ ε_high)
    (hα : 0 < α) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ : θ ∈ bilevelParamSet p m ε_low ε_high) :
    projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α θ = 0 ↔
      ∀ η ∈ bilevelParamSet p m ε_low ε_high,
        0 ≤ ⟪bilevelGrad K_p K_f z_ini u_tilde θ, η - θ⟫_ℝ := by
  rw [projGradMapping_eq_zero_iff_mem_normalCone hle hα K_p K_f z_ini u_tilde hθ,
    Optimization.mem_normalCone_iff, and_iff_right hθ]
  exact forall₂_congr fun η _ ↦ by rw [inner_neg_left, neg_nonpos]

/-- Whenever $\theta - \alpha \nabla \mathcal{S}(\theta) \in \mathcal{D}$, `projGradMapping`
equals `bilevelGrad`. -/
theorem projGradMapping_eq_bilevelGrad_of_mem {ε_low ε_high α : ℝ} (hα : α ≠ 0)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    {θ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hstep : θ - α • bilevelGrad K_p K_f z_ini u_tilde θ ∈ bilevelParamSet p m ε_low ε_high) :
    projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α θ =
      bilevelGrad K_p K_f z_ini u_tilde θ := by
  rw [projGradMapping_def]; dsimp only
  rw [Optimization.metricProj_eq_self hstep, sub_sub_cancel, inv_smul_smul₀ hα]

/-- Continuity of `projGradMapping` on `bilevelParamSet`. -/
theorem continuousOn_projGradMapping {ε_low ε_high : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) (α : ℝ) :
    ContinuousOn (projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α)
      (bilevelParamSet p m ε_low ε_high) := by
  rw [projGradMapping_def]
  have hstep : ContinuousOn (fun θ ↦ θ - α • bilevelGrad K_p K_f z_ini u_tilde θ)
      (bilevelParamSet p m ε_low ε_high) :=
    continuousOn_id.sub ((continuousOn_bilevelGrad hε hle K_p K_f z_ini u_tilde).const_smul α)
  exact (continuousOn_id.sub ((Optimization.continuous_metricProj
    (bilevelParamSet p m ε_low ε_high)).comp_continuousOn hstep)).const_smul α⁻¹

/-- Predicate characterizing an outer/inner iterate sequence $(\theta_k, \bar{u}_k)$ produced by
Algorithm 2 with outer learning rate $\alpha$ and inner tolerance sequence $(\epsilon_k)$. -/
def IsBLOIterateSeq (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (α : ℝ) (ε : ℕ → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u_bar : ℕ → EuclideanSpace ℝ (Fin N × Fin m)) : Prop :=
  θ 0 ∈ bilevelParamSet p m ε_low ε_high ∧
  (∀ k, ‖innerGrad K_p K_f z_ini (θ k) (u_bar k)‖ ≤ ε k) ∧
  (∀ k, θ (k + 1) = Optimization.metricProj (bilevelParamSet p m ε_low ε_high)
    (θ k - α • approxBilevelGrad K_p K_f z_ini u_tilde (θ k) (u_bar k)))

/-- Definitional unfolding of `IsBLOIterateSeq`. -/
theorem isBLOIterateSeq_def (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (α : ℝ) (ε : ℕ → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u_bar : ℕ → EuclideanSpace ℝ (Fin N × Fin m)) :
    IsBLOIterateSeq ε_low ε_high K_p K_f z_ini u_tilde α ε θ u_bar =
      (θ 0 ∈ bilevelParamSet p m ε_low ε_high ∧
        (∀ k, ‖innerGrad K_p K_f z_ini (θ k) (u_bar k)‖ ≤ ε k) ∧
        (∀ k, θ (k + 1) = Optimization.metricProj (bilevelParamSet p m ε_low ε_high)
          (θ k - α • approxBilevelGrad K_p K_f z_ini u_tilde (θ k) (u_bar k)))) := by rfl

@[simp, grind =] theorem isBLOIterateSeq_iff (ε_low ε_high : ℝ)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) (α : ℝ) (ε : ℕ → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u_bar : ℕ → EuclideanSpace ℝ (Fin N × Fin m)) :
    IsBLOIterateSeq ε_low ε_high K_p K_f z_ini u_tilde α ε θ u_bar ↔
      θ 0 ∈ bilevelParamSet p m ε_low ε_high ∧
      (∀ k, ‖innerGrad K_p K_f z_ini (θ k) (u_bar k)‖ ≤ ε k) ∧
      (∀ k, θ (k + 1) = Optimization.metricProj (bilevelParamSet p m ε_low ε_high)
        (θ k - α • approxBilevelGrad K_p K_f z_ini u_tilde (θ k) (u_bar k))) := by rfl

/-- Every iterate of an `IsBLOIterateSeq` sequence stays inside `bilevelParamSet`. -/
theorem IsBLOIterateSeq.mem_bilevelParamSet {ε_low ε_high α : ℝ} (hle : ε_low ≤ ε_high)
    {K_p : Matrix (Fin N × Fin p) ι_ini ℝ} {K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ}
    {z_ini : ι_ini → ℝ} {u_tilde : Fin N × Fin m → ℝ} {ε : ℕ → ℝ}
    {θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    {u_bar : ℕ → EuclideanSpace ℝ (Fin N × Fin m)}
    (hseq : IsBLOIterateSeq ε_low ε_high K_p K_f z_ini u_tilde α ε θ u_bar) (k : ℕ) :
    θ k ∈ bilevelParamSet p m ε_low ε_high := by
  induction k with
  | zero => exact hseq.1
  | succ n _ =>
    rw [hseq.2.2 n]
    exact Optimization.metricProj_mem (bilevelParamSet_nonempty hle)
      (isClosed_bilevelParamSet p m ε_low ε_high) (convex_bilevelParamSet p m ε_low ε_high) _

/-- Equivalence between `IsBLOIterateSeq` with step size $\alpha_{\mathrm{alg}} / 2$ and the
unscaled `approxHalfBilevelGrad` outer update with learning rate $\alpha_{\mathrm{alg}}$. -/
theorem isBLOIterateSeq_iff_halfGrad (ε_low ε_high : ℝ) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (α_alg : ℝ) (ε : ℕ → ℝ)
    (θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
    (u_bar : ℕ → EuclideanSpace ℝ (Fin N × Fin m)) :
    IsBLOIterateSeq ε_low ε_high K_p K_f z_ini u_tilde (α_alg / 2) ε θ u_bar ↔
      θ 0 ∈ bilevelParamSet p m ε_low ε_high ∧
      (∀ k, ‖innerGrad K_p K_f z_ini (θ k) (u_bar k)‖ ≤ ε k) ∧
      (∀ k, θ (k + 1) = Optimization.metricProj (bilevelParamSet p m ε_low ε_high)
        (θ k - α_alg • approxHalfBilevelGrad K_p K_f z_ini u_tilde (θ k) (u_bar k))) := by
  rw [isBLOIterateSeq_iff]; simp_rw [sub_smul_approxHalfBilevelGrad]

/-- Warm-start realizability of Algorithm 2: for any $\theta_0 \in \mathcal{D}$, $u_{0,0}$,
$\alpha$, $0 < \beta < 2 / L_u$, and positive tolerances $(\epsilon_k)$, iterating `bloInnerIter`
with warm-start resets $u_{0, k+1} = \bar{u}_{\theta_k}$ yields an `IsBLOIterateSeq` sequence. -/
theorem exists_bloIterateSeq {ε_low ε_high α β : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ)
    (hβ_pos : 0 < β) (hβ_lt : β < 2 / innerSmoothnessConst ε_high K_f)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    {θ₀ : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    (hθ₀ : θ₀ ∈ bilevelParamSet p m ε_low ε_high) (u₀ : EuclideanSpace ℝ (Fin N × Fin m)) :
    ∃ (θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m))
      (u_bar : ℕ → EuclideanSpace ℝ (Fin N × Fin m)) (iters : ℕ → ℕ),
      θ 0 = θ₀ ∧
      u_bar 0 = bloInnerIter K_p K_f z_ini β (θ 0) u₀ (iters 0) ∧
      (∀ k, u_bar (k + 1) =
        bloInnerIter K_p K_f z_ini β (θ (k + 1)) (u_bar k) (iters (k + 1))) ∧
      IsBLOIterateSeq ε_low ε_high K_p K_f z_ini u_tilde α ε θ u_bar := by
  let D := bilevelParamSet p m ε_low ε_high
  let S := {q : EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) ×
      EuclideanSpace ℝ (Fin N × Fin m) × ℕ // q.1 ∈ D}
  let i0 : ℕ :=
    (exists_bloInnerIter_grad_lt hε hle K_p K_f z_ini hβ_pos hβ_lt (hε_pos 0) hθ₀ u₀).choose
  let s0 : S := ⟨(θ₀, bloInnerIter K_p K_f z_ini β θ₀ u₀ i0, i0), hθ₀⟩
  let step : ℕ → S → S := fun k prev ↦
    let θ_next := Optimization.metricProj D
      (prev.1.1 - α • approxBilevelGrad K_p K_f z_ini u_tilde prev.1.1 prev.1.2.1)
    let hθ_next : θ_next ∈ D := Optimization.metricProj_mem (bilevelParamSet_nonempty hle)
      (isClosed_bilevelParamSet p m ε_low ε_high) (convex_bilevelParamSet p m ε_low ε_high) _
    let ik : ℕ := (exists_bloInnerIter_grad_lt hε hle K_p K_f z_ini hβ_pos hβ_lt
      (hε_pos (k + 1)) hθ_next prev.1.2.1).choose
    ⟨(θ_next, bloInnerIter K_p K_f z_ini β θ_next prev.1.2.1 ik, ik), hθ_next⟩
  let state : ℕ → S := Nat.rec s0 step
  refine ⟨fun k ↦ (state k).1.1, fun k ↦ (state k).1.2.1, fun k ↦ (state k).1.2.2,
    rfl, rfl, fun _ ↦ rfl, hθ₀, fun k ↦ ?_, fun _ ↦ rfl⟩
  cases k with
  | zero =>
    exact (exists_bloInnerIter_grad_lt hε hle K_p K_f z_ini hβ_pos hβ_lt (hε_pos 0) hθ₀
      u₀).choose_spec.le
  | succ n =>
    exact (exists_bloInnerIter_grad_lt hε hle K_p K_f z_ini hβ_pos hβ_lt (hε_pos (n + 1))
      (Optimization.metricProj_mem (bilevelParamSet_nonempty hle)
        (isClosed_bilevelParamSet p m ε_low ε_high) (convex_bilevelParamSet p m ε_low ε_high) _)
      (state n).1.2.1).choose_spec.le

/-! ### 3. Sharp Repaired Projected Convergence and Interior Stationarity Recovery -/

/-- Sharp repaired convergence theorem for Algorithm 2 with any valid Lipschitz constant $L_s$
of $\nabla \mathcal{S}$ on `bilevelParamSet`, outer step size $0 < \alpha$ with $\alpha L_s < 2$,
and nonnegative summable tolerances $(\epsilon_k)$:
1. $\sum_k \|\theta_{k+1} - \theta_k\|_2^2 < \infty$ and $\|\theta_{k+1} - \theta_k\|_2 \to 0$;
2. the projected gradient mapping vanishes: $\|G_\alpha(\theta_k)\|_2 \to 0$;
3. at least one cluster point $\theta^* \in \mathcal{D}$ exists, and every cluster point satisfies
   $-\nabla \mathcal{S}(\theta^*) \in N_{\mathcal{D}}(\theta^*)$ (variational stationarity). -/
theorem blo_projected_convergence_of_lip {ε_low ε_high L_s α : ℝ} (hε : 0 < ε_low)
    (hle : ε_low ≤ ε_high) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ)
    (hL : ∀ θ₁ ∈ bilevelParamSet p m ε_low ε_high, ∀ θ₂ ∈ bilevelParamSet p m ε_low ε_high,
      ‖bilevelGrad K_p K_f z_ini u_tilde θ₁ - bilevelGrad K_p K_f z_ini u_tilde θ₂‖ ≤
        L_s * ‖θ₁ - θ₂‖)
    (hα_pos : 0 < α) (hαL : α * L_s < 2)
    {ε : ℕ → ℝ} (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    {θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    {u_bar : ℕ → EuclideanSpace ℝ (Fin N × Fin m)}
    (hseq : IsBLOIterateSeq ε_low ε_high K_p K_f z_ini u_tilde α ε θ u_bar) :
    Summable (fun k ↦ ‖θ (k + 1) - θ k‖ ^ 2) ∧
    Filter.Tendsto (fun k ↦ ‖θ (k + 1) - θ k‖) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun k ↦ ‖projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α (θ k)‖)
      Filter.atTop (𝓝 0) ∧
    (∃ θ_star ∈ bilevelParamSet p m ε_low ε_high, MapClusterPt θ_star Filter.atTop θ) ∧
    (∀ θ_star, MapClusterPt θ_star Filter.atTop θ →
      θ_star ∈ bilevelParamSet p m ε_low ε_high ∧
      -bilevelGrad K_p K_f z_ini u_tilde θ_star ∈
        Optimization.normalCone (bilevelParamSet p m ε_low ε_high) θ_star ∧
      ∀ η ∈ bilevelParamSet p m ε_low ε_high,
        0 ≤ ⟪bilevelGrad K_p K_f z_ini u_tilde θ_star, η - θ_star⟫_ℝ) := by
  let D := bilevelParamSet p m ε_low ε_high
  have hD_closed : IsClosed D := isClosed_bilevelParamSet p m ε_low ε_high
  have hD_conv : Convex ℝ D := convex_bilevelParamSet p m ε_low ε_high
  have hD_comp : IsCompact D := isCompact_bilevelParamSet p m ε_low ε_high
  have hθ_mem : ∀ k, θ k ∈ D := hseq.mem_bilevelParamSet hle
  let e : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m) :=
    fun k ↦ approxBilevelGrad K_p K_f z_ini u_tilde (θ k) (u_bar k) -
      bilevelGrad K_p K_f z_ini u_tilde (θ k)
  have he_sum : Summable (fun k ↦ ‖e k‖) :=
    summable_norm_approxBilevelGrad_sub_bilevelGrad hε hle K_p K_f z_ini u_tilde hε_nn hε_sum
      hθ_mem hseq.2.1
  obtain ⟨R, hR⟩ := hD_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ _)
  let B : ℝ := 2 * max R 0
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hstep_bd : ∀ k, ‖θ (k + 1) - θ k‖ ≤ B := fun k ↦ by
    have hbd : ∀ j, ‖θ j‖ ≤ max R 0 := fun j ↦ by
      have hm := Metric.mem_closedBall.mp (hR (hθ_mem j))
      rw [dist_zero_right] at hm; exact hm.trans (le_max_left R 0)
    calc ‖θ (k + 1) - θ k‖ ≤ ‖θ (k + 1)‖ + ‖θ k‖ := norm_sub_le _ _
      _ ≤ max R 0 + max R 0 := add_le_add (hbd (k + 1)) (hbd k)
      _ = B := by dsimp [B]; ring
  let c : ℝ := α⁻¹ - L_s / 2
  have hc_pos : 0 < c := by
    have hpos : 0 < (2 - α * L_s) / (2 * α) := div_pos (by linarith) (by linarith)
    have heq : c = (2 - α * L_s) / (2 * α) := by dsimp [c]; field_simp [hα_pos.ne']
    rwa [heq]
  have hdesc_step : ∀ k, c * ‖θ (k + 1) - θ k‖ ^ 2 ≤
      bilevelObjective K_p K_f z_ini u_tilde (θ k) -
        bilevelObjective K_p K_f z_ini u_tilde (θ (k + 1)) + B * ‖e k‖ := fun k ↦ by
    have hs := bilevelObjective_descent_le_of_lip hε K_p K_f z_ini u_tilde hL
      (hθ_mem k) (hθ_mem (k + 1))
    have hproj := Optimization.inner_neg_smul_metricProj_le hD_closed hD_conv (hθ_mem k)
      (approxBilevelGrad K_p K_f z_ini u_tilde (θ k) (u_bar k)) hα_pos
    rw [← hseq.2.2 k, one_div] at hproj
    have hinner_split : ⟪bilevelGrad K_p K_f z_ini u_tilde (θ k), θ (k + 1) - θ k⟫_ℝ =
        ⟪approxBilevelGrad K_p K_f z_ini u_tilde (θ k) (u_bar k), θ (k + 1) - θ k⟫_ℝ -
          ⟪e k, θ (k + 1) - θ k⟫_ℝ := by
      have hg : bilevelGrad K_p K_f z_ini u_tilde (θ k) =
          approxBilevelGrad K_p K_f z_ini u_tilde (θ k) (u_bar k) - e k := by dsimp [e]; abel
      rw [hg, inner_sub_left]
    have herr : -⟪e k, θ (k + 1) - θ k⟫_ℝ ≤ B * ‖e k‖ := by
      calc -⟪e k, θ (k + 1) - θ k⟫_ℝ
          = ⟪-e k, θ (k + 1) - θ k⟫_ℝ := (inner_neg_left _ _).symm
        _ ≤ ‖-e k‖ * ‖θ (k + 1) - θ k‖ := real_inner_le_norm _ _
        _ = ‖e k‖ * ‖θ (k + 1) - θ k‖ := by rw [norm_neg]
        _ ≤ ‖e k‖ * B := mul_le_mul_of_nonneg_left (hstep_bd k) (norm_nonneg _)
        _ = B * ‖e k‖ := mul_comm _ _
    dsimp [c]; linarith
  have hsum_sq : Summable (fun k ↦ ‖θ (k + 1) - θ k‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := c⁻¹ *
      (bilevelObjective K_p K_f z_ini u_tilde (θ 0) + B * ∑' k, ‖e k‖)) fun n ↦ ?_
    have hsum_step : ∑ k ∈ Finset.range n, c * ‖θ (k + 1) - θ k‖ ^ 2 ≤
        ∑ k ∈ Finset.range n, (bilevelObjective K_p K_f z_ini u_tilde (θ k) -
          bilevelObjective K_p K_f z_ini u_tilde (θ (k + 1)) + B * ‖e k‖) :=
      Finset.sum_le_sum fun k _ ↦ hdesc_step k
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun k ↦ bilevelObjective K_p K_f z_ini u_tilde (θ k)) n] at hsum_step
    have hobj_nn := bilevelObjective_nonneg K_p K_f z_ini u_tilde (θ n)
    have he_part : ∑ k ∈ Finset.range n, ‖e k‖ ≤ ∑' k, ‖e k‖ :=
      he_sum.sum_le_tsum (Finset.range n) fun k _ ↦ norm_nonneg _
    have hmul_le : c * ∑ k ∈ Finset.range n, ‖θ (k + 1) - θ k‖ ^ 2 ≤
        bilevelObjective K_p K_f z_ini u_tilde (θ 0) + B * ∑' k, ‖e k‖ := by
      linarith [mul_le_mul_of_nonneg_left he_part hB_nn]
    calc ∑ k ∈ Finset.range n, ‖θ (k + 1) - θ k‖ ^ 2
        = c⁻¹ * (c * ∑ k ∈ Finset.range n, ‖θ (k + 1) - θ k‖ ^ 2) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * (bilevelObjective K_p K_f z_ini u_tilde (θ 0) + B * ∑' k, ‖e k‖) :=
          mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hc_pos.le)
  have hstep_zero : Filter.Tendsto (fun k ↦ ‖θ (k + 1) - θ k‖) Filter.atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsum_sq.tendsto_atTop_zero
  have hpg_zero : Filter.Tendsto
      (fun k ↦ ‖projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α (θ k)‖)
      Filter.atTop (𝓝 0) := by
    have hbound : ∀ k, ‖projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α (θ k)‖ ≤
        α⁻¹ * ‖θ (k + 1) - θ k‖ + ‖e k‖ := fun k ↦ by
      rw [projGradMapping_def]; dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)]
      have hlip_proj := (Optimization.lipschitzWith_one_metricProj D).norm_sub_le
        (θ k - α • approxBilevelGrad K_p K_f z_ini u_tilde (θ k) (u_bar k))
        (θ k - α • bilevelGrad K_p K_f z_ini u_tilde (θ k))
      rw [← hseq.2.2 k, NNReal.coe_one, one_mul, sub_sub_sub_cancel_left, ← smul_sub,
        norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos,
        norm_sub_rev (bilevelGrad K_p K_f z_ini u_tilde (θ k))] at hlip_proj
      have htri : ‖θ k - Optimization.metricProj D
            (θ k - α • bilevelGrad K_p K_f z_ini u_tilde (θ k))‖ ≤
          ‖θ (k + 1) - θ k‖ + α * ‖e k‖ := by
        calc ‖θ k - Optimization.metricProj D
                (θ k - α • bilevelGrad K_p K_f z_ini u_tilde (θ k))‖
            = ‖(θ k - θ (k + 1)) + (θ (k + 1) - Optimization.metricProj D
                (θ k - α • bilevelGrad K_p K_f z_ini u_tilde (θ k)))‖ := by congr 1; abel
          _ ≤ ‖θ k - θ (k + 1)‖ + ‖θ (k + 1) - Optimization.metricProj D
                (θ k - α • bilevelGrad K_p K_f z_ini u_tilde (θ k))‖ := norm_add_le _ _
          _ ≤ ‖θ (k + 1) - θ k‖ + α * ‖e k‖ := by
              rw [norm_sub_rev (θ k)]; exact add_le_add le_rfl hlip_proj
      calc α⁻¹ * ‖θ k - Optimization.metricProj D
              (θ k - α • bilevelGrad K_p K_f z_ini u_tilde (θ k))‖
          ≤ α⁻¹ * (‖θ (k + 1) - θ k‖ + α * ‖e k‖) :=
            mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hα_pos.le)
        _ = α⁻¹ * ‖θ (k + 1) - θ k‖ + ‖e k‖ := by field_simp [hα_pos.ne']
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa using (hstep_zero.const_mul α⁻¹).add he_sum.tendsto_atTop_zero)
  have hex_cluster : ∃ θ_star ∈ D, MapClusterPt θ_star Filter.atTop θ := by
    obtain ⟨θ_star, hθ_star, φ, hφ_mono, hφ_tend⟩ := hD_comp.tendsto_subseq hθ_mem
    exact ⟨θ_star, hθ_star, MapClusterPt.of_comp hφ_mono.tendsto_atTop hφ_tend.mapClusterPt⟩
  have hstat : ∀ θ_star, MapClusterPt θ_star Filter.atTop θ →
      θ_star ∈ D ∧
      -bilevelGrad K_p K_f z_ini u_tilde θ_star ∈ Optimization.normalCone D θ_star ∧
      ∀ η ∈ D, 0 ≤ ⟪bilevelGrad K_p K_f z_ini u_tilde θ_star, η - θ_star⟫_ℝ := by
    intro θ_star hcl
    have hθ_star : θ_star ∈ D :=
      hD_closed.mem_of_mapClusterPt hcl (Filter.Eventually.of_forall hθ_mem)
    obtain ⟨φ, hφ_mono, hφ_tend⟩ := hcl.tendsto_subseq
    have hcont := (continuousOn_projGradMapping hε hle K_p K_f z_ini u_tilde α).norm
    have hlim1 : Filter.Tendsto
        (fun k ↦ ‖projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α (θ (φ k))‖)
        Filter.atTop (𝓝 ‖projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α θ_star‖) :=
      (hcont θ_star hθ_star).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
          (Filter.Eventually.of_forall fun k ↦ hθ_mem (φ k)))
    have hpg_zero_star : projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α θ_star = 0 :=
      norm_eq_zero.mp (tendsto_nhds_unique hlim1 (hpg_zero.comp hφ_mono.tendsto_atTop))
    exact ⟨hθ_star,
      (projGradMapping_eq_zero_iff_mem_normalCone hle hα_pos K_p K_f z_ini u_tilde hθ_star).mp
        hpg_zero_star,
      (projGradMapping_eq_zero_iff_variational hle hα_pos K_p K_f z_ini u_tilde hθ_star).mp
        hpg_zero_star⟩
  exact ⟨hsum_sq, hstep_zero, hpg_zero, hex_cluster, hstat⟩

/-- Concrete sharp repaired Theorem 2 with the explicit Ghadimi–Wang Lipschitz constant
`bilevelGradLipschitzConst`. -/
theorem blo_projected_convergence {ε_low ε_high α : ℝ} (hε : 0 < ε_low) (hle : ε_low ≤ ε_high)
    (K_p : Matrix (Fin N × Fin p) ι_ini ℝ) (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (z_ini : ι_ini → ℝ) (u_tilde : Fin N × Fin m → ℝ) (hα_pos : 0 < α)
    (hαL : α * bilevelGradLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde < 2)
    {ε : ℕ → ℝ} (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    {θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    {u_bar : ℕ → EuclideanSpace ℝ (Fin N × Fin m)}
    (hseq : IsBLOIterateSeq ε_low ε_high K_p K_f z_ini u_tilde α ε θ u_bar) :
    Summable (fun k ↦ ‖θ (k + 1) - θ k‖ ^ 2) ∧
    Filter.Tendsto (fun k ↦ ‖θ (k + 1) - θ k‖) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun k ↦ ‖projGradMapping ε_low ε_high K_p K_f z_ini u_tilde α (θ k)‖)
      Filter.atTop (𝓝 0) ∧
    (∃ θ_star ∈ bilevelParamSet p m ε_low ε_high, MapClusterPt θ_star Filter.atTop θ) ∧
    (∀ θ_star, MapClusterPt θ_star Filter.atTop θ →
      θ_star ∈ bilevelParamSet p m ε_low ε_high ∧
      -bilevelGrad K_p K_f z_ini u_tilde θ_star ∈
        Optimization.normalCone (bilevelParamSet p m ε_low ε_high) θ_star ∧
      ∀ η ∈ bilevelParamSet p m ε_low ε_high,
        0 ≤ ⟪bilevelGrad K_p K_f z_ini u_tilde θ_star, η - θ_star⟫_ℝ) :=
  blo_projected_convergence_of_lip hε hle K_p K_f z_ini u_tilde
    (fun _ h₁ _ h₂ ↦ norm_bilevelGrad_sub_le_ghadimiLipschitzConst hε hle K_p K_f z_ini u_tilde
      h₁ h₂)
    hα_pos hαL hε_nn hε_sum hseq

/-- Unconstrained-step recovery of literal Theorem 2: if $\theta_k - \alpha \nabla \mathcal{S}
(\theta_k) \in \mathcal{D}$ eventually, then $\|\nabla \mathcal{S}(\theta_k)\|_2 \to 0$. -/
theorem blo_grad_tendsto_zero_of_eventually_step_mem {ε_low ε_high α : ℝ} (hε : 0 < ε_low)
    (hle : ε_low ≤ ε_high) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (hα_pos : 0 < α)
    (hαL : α * bilevelGradLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde < 2)
    {ε : ℕ → ℝ} (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    {θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    {u_bar : ℕ → EuclideanSpace ℝ (Fin N × Fin m)}
    (hseq : IsBLOIterateSeq ε_low ε_high K_p K_f z_ini u_tilde α ε θ u_bar)
    (hstep : ∀ᶠ k in Filter.atTop,
      θ k - α • bilevelGrad K_p K_f z_ini u_tilde (θ k) ∈ bilevelParamSet p m ε_low ε_high) :
    Filter.Tendsto (fun k ↦ ‖bilevelGrad K_p K_f z_ini u_tilde (θ k)‖) Filter.atTop (𝓝 0) := by
  have hpg := (blo_projected_convergence hε hle K_p K_f z_ini u_tilde hα_pos hαL hε_nn hε_sum
    hseq).2.2.1
  refine hpg.congr' ?_
  filter_upwards [hstep] with k hk
  rw [projGradMapping_eq_bilevelGrad_of_mem hα_pos.ne' K_p K_f z_ini u_tilde hk]

/-- Interior cluster-point recovery of literal Theorem 2: if every cluster point of $(\theta_k)$
lies in `interior (bilevelParamSet p m ε_low ε_high)`, then
$\|\nabla \mathcal{S}(\theta_k)\|_2 \to 0$. -/
theorem blo_grad_tendsto_zero_of_eventually_interior {ε_low ε_high α : ℝ} (hε : 0 < ε_low)
    (hle : ε_low ≤ ε_high) (K_p : Matrix (Fin N × Fin p) ι_ini ℝ)
    (K_f : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ) (z_ini : ι_ini → ℝ)
    (u_tilde : Fin N × Fin m → ℝ) (hα_pos : 0 < α)
    (hαL : α * bilevelGradLipschitzConst ε_low ε_high K_p K_f z_ini u_tilde < 2)
    {ε : ℕ → ℝ} (hε_nn : ∀ k, 0 ≤ ε k) (hε_sum : Summable ε)
    {θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle p ⊕ TauCeti.upperTriangle m)}
    {u_bar : ℕ → EuclideanSpace ℝ (Fin N × Fin m)}
    (hseq : IsBLOIterateSeq ε_low ε_high K_p K_f z_ini u_tilde α ε θ u_bar)
    (hint : ∀ θ_star, MapClusterPt θ_star Filter.atTop θ →
      θ_star ∈ interior (bilevelParamSet p m ε_low ε_high)) :
    Filter.Tendsto (fun k ↦ ‖bilevelGrad K_p K_f z_ini u_tilde (θ k)‖) Filter.atTop (𝓝 0) := by
  have hstat := (blo_projected_convergence hε hle K_p K_f z_ini u_tilde hα_pos hαL hε_nn hε_sum
    hseq).2.2.2.2
  have hθ_mem := hseq.mem_bilevelParamSet hle
  have hD_comp := isCompact_bilevelParamSet p m ε_low ε_high
  have hgrad_zero_of_cluster : ∀ θ_star, MapClusterPt θ_star Filter.atTop θ →
      bilevelGrad K_p K_f z_ini u_tilde θ_star = 0 := by
    intro θ_star hcl
    have hvi := (hstat θ_star hcl).2.2
    obtain ⟨r, hr_pos, hball⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hint θ_star hcl))
    by_contra hne
    let g := bilevelGrad K_p K_f z_ini u_tilde θ_star
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hne
    let η := θ_star - (r / (2 * ‖g‖)) • g
    have hsub : η - θ_star = -((r / (2 * ‖g‖)) • g) := by dsimp [η]; abel
    have hη_mem : η ∈ bilevelParamSet p m ε_low ε_high := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have heq : r / (2 * ‖g‖) * ‖g‖ = r / 2 := by field_simp [hg_pos.ne']
      rw [heq]; linarith
    have hneg : ⟪g, η - θ_star⟫_ℝ < 0 := by
      rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have heq : r / (2 * ‖g‖) * ‖g‖ ^ 2 = r * ‖g‖ / 2 := by field_simp [hg_pos.ne']
      rw [heq]; nlinarith
    linarith [hvi η hη_mem]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  by_contra hnot
  push Not at hnot
  have hfreq : ∃ᶠ k in Filter.atTop, δ ≤ ‖bilevelGrad K_p K_f z_ini u_tilde (θ k)‖ := by
    rw [Filter.frequently_atTop]
    intro n; obtain ⟨k, hkn, hlt⟩ := hnot n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact ⟨k, hkn, hlt⟩
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨θ_star, hθ_star, ψ, hψ_mono, hψ_tend⟩ :=
    hD_comp.tendsto_subseq (fun k ↦ hθ_mem (φ k))
  have hcl : MapClusterPt θ_star Filter.atTop θ :=
    MapClusterPt.of_comp (hφ_mono.comp hψ_mono).tendsto_atTop hψ_tend.mapClusterPt
  have hcont := (continuousOn_bilevelGrad hε hle K_p K_f z_ini u_tilde).norm
  have hlim : Filter.Tendsto (fun k ↦ ‖bilevelGrad K_p K_f z_ini u_tilde (θ (φ (ψ k)))‖)
      Filter.atTop (𝓝 0) := by
    have h0 := (hcont θ_star hθ_star).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_tend
        (Filter.Eventually.of_forall fun k ↦ hθ_mem (φ (ψ k))))
    rwa [hgrad_zero_of_cluster θ_star hcl, norm_zero] at h0
  have hδ_le : δ ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hφ_ge (ψ k))
  linarith

/-! ### 4. Genuine Minimal-LTI Boundary Counterexample to Literal Theorem 2 -/

private lemma ltiOutput_zero_one_one_one (x₀ : Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ) :
    (ltiOutput (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 x₀ u 0 = x₀ + u 0) ∧
    (∀ k : ℕ, ltiOutput (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 x₀ u (k + 1) = u k + u (k + 1)) := by
  refine ⟨by rw [ltiOutput_def, Matrix.controlTrajectory_zero]; simp,
    fun k ↦ by rw [ltiOutput_def, Matrix.controlTrajectory_succ]; simp⟩

private lemma symmQ_one_apply (θ : TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1 → ℝ) :
    symmQOfParam θ 0 0 = θ (Sum.inl ⟨(0, 0), le_rfl⟩) := by
  simp [symmQOfParam_apply, symmOfVech_apply]

private lemma symmR_one_apply (θ : TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1 → ℝ) :
    symmROfParam θ 0 0 = θ (Sum.inr ⟨(0, 0), le_rfl⟩) := by
  simp [symmROfParam_apply, symmOfVech_apply]

private lemma sum_upperTriangle_one (f : TauCeti.upperTriangle 1 → ℝ) :
    ∑ i : TauCeti.upperTriangle 1, f i = f ⟨(0, 0), le_rfl⟩ := by
  refine Finset.sum_eq_single (⟨(0, 0), le_rfl⟩ : TauCeti.upperTriangle 1) (fun b _ hb ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ _)).elim)
  rcases b with ⟨⟨a, c⟩, hac⟩
  obtain rfl : a = 0 := Subsingleton.elim _ _; obtain rfl : c = 0 := Subsingleton.elim _ _
  exact (hb rfl).elim

/-- Genuine minimal-LTI boundary counterexample to literal Theorem 2 (`arXiv:2409.10884`, lines
738–744): for the controllable and observable $1$D minimal LTI system $(A, B, C, D) =
(0, 1, 1, 1)$ (`systemLag = 1`), persistently exciting offline trajectory $w^d$ of order
$L + n = 3$ ($T = 5$, full generalized PE rank $3$), exact data-driven predictors $(K_p, K_f)$,
full-horizon forward-LQ-optimal expert trajectory $w^o$ under $(Q_{\mathrm{true}},
R_{\mathrm{true}}) = (9, 1)$, and compact PSD box $\mathcal{D} = [1, 2] \times [1, 2]$, the
boundary global minimizer $\theta_0 = (2, 1) \in \partial \mathcal{D}$ yields a constant
`IsBLOIterateSeq` sequence (with exact zero inner gradient and vanishing `projGradMapping`) for
every $\alpha > 0$, $\beta > 0$, and positive summable $(\epsilon_k)$, yet
$\|\nabla \mathcal{S}(\theta_k)\|_2 > 0$ stays constant and does not converge to $0$. -/
theorem theorem2_boundary_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (u_d : Fin 5 → Fin 1 → ℝ) (y_d : Fin 5 → Fin 1 → ℝ)
      (Q_true : Matrix (Fin 1) (Fin 1) ℝ) (R_true : Matrix (Fin 1) (Fin 1) ℝ)
      (x_bar : Fin 1 → ℝ) (u_o : Fin 2 → Fin 1 → ℝ) (y_o : Fin 2 → Fin 1 → ℝ)
      (θ₀ : EuclideanSpace ℝ (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1))
      (u₀ : EuclideanSpace ℝ (Fin 1 × Fin 1)),
      let K_p := predictorKp 1 1 5 (by omega) u_d y_d
      let K_f := predictorKf 1 1 5 (by omega) u_d y_d
      let z_ini := stackInitIO (prefixSeq (L₁ := 1) (L₂ := 1) u_o)
        (prefixSeq (L₁ := 1) (L₂ := 1) y_o)
      let u_tilde := stackSeq (suffixSeq (L₁ := 1) (L₂ := 1) u_o)
      IsMinimalRealization A B C ∧
      systemLag A C = 1 ∧
      IsLTITrajectory A B C D 5 u_d y_d ∧
      IsPersistentlyExciting 3 5 (by omega) (by omega) u_d ∧
      (offlineDataMatrix 1 1 5 (by omega) u_d y_d).rank = 1 * (1 + 1) + 1 ∧
      Q_true.PosDef ∧ R_true.PosDef ∧
      IsForwardLQOptimal A B C D Q_true R_true x_bar u_o y_o ∧
      IsSimplifiedLQOptimal Q_true R_true K_p K_f z_ini u_tilde ∧
      θ₀ ∈ bilevelParamSet 1 1 1 2 ∧
      (∀ η ∈ bilevelParamSet 1 1 1 2,
        bilevelObjective K_p K_f z_ini u_tilde θ₀ ≤
          bilevelObjective K_p K_f z_ini u_tilde η) ∧
      (∀ (α β : ℝ) (ε : ℕ → ℝ), 0 < α → 0 < β → (∀ k, 0 < ε k) → Summable ε →
        let θ : ℕ → EuclideanSpace ℝ (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1) :=
          fun _ ↦ θ₀
        let u_bar : ℕ → EuclideanSpace ℝ (Fin 1 × Fin 1) := fun _ ↦ u₀
        (∀ k, bloInnerIter K_p K_f z_ini β (θ k) u₀ 0 = u_bar k ∧
          ‖innerGrad K_p K_f z_ini (θ k) (u_bar k)‖ = 0) ∧
        IsBLOIterateSeq 1 2 K_p K_f z_ini u_tilde α ε θ u_bar ∧
        projGradMapping 1 2 K_p K_f z_ini u_tilde α θ₀ = 0 ∧
        -bilevelGrad K_p K_f z_ini u_tilde θ₀ ∈
          Optimization.normalCone (bilevelParamSet 1 1 1 2) θ₀ ∧
        (∀ k, 0 < ‖bilevelGrad K_p K_f z_ini u_tilde (θ k)‖) ∧
        ¬ Filter.Tendsto (fun k ↦ ‖bilevelGrad K_p K_f z_ini u_tilde (θ k)‖)
            Filter.atTop (𝓝 0)) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  let u_d : Fin 5 → Fin 1 → ℝ := fun t _ ↦ if (t : ℕ) = 2 then 1 else 0
  let y_d : Fin 5 → Fin 1 → ℝ := fun k ↦ ltiOutput A B C D 0 (extendFinSeq u_d) k
  let Q_true : Matrix (Fin 1) (Fin 1) ℝ := (9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let R_true : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x_bar : Fin 1 → ℝ := fun _ ↦ -109 / 90
  let u_o : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if (k : ℕ) = 0 then 1 else -9 / 10
  let y_o : Fin 2 → Fin 1 → ℝ := fun k ↦ ltiOutput A B C D x_bar (extendFinSeq u_o) k
  let θ₀ : EuclideanSpace ℝ (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ)))
  let u₀ : EuclideanSpace ℝ (Fin 1 × Fin 1) := WithLp.toLp 2 (fun _ ↦ (-2 / 3 : ℝ))
  let K_p := predictorKp 1 1 5 (by omega) u_d y_d
  let K_f := predictorKf 1 1 5 (by omega) u_d y_d
  let u_ini : Fin 1 → Fin 1 → ℝ := prefixSeq (L₁ := 1) (L₂ := 1) u_o
  let y_ini : Fin 1 → Fin 1 → ℝ := prefixSeq (L₁ := 1) (L₂ := 1) y_o
  let z_ini := stackInitIO u_ini y_ini
  let u_tilde := stackSeq (suffixSeq (L₁ := 1) (L₂ := 1) u_o)
  have hCtrl : Matrix.IsControllable A B := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank, Matrix.rank_eq_card_iff_vecMul_injective]
    intro v₁ v₂ hv; have hv0 := congrFun hv (0, 0)
    ext i; obtain rfl : i = 0 := Subsingleton.elim _ _
    simpa [A, B, Matrix.vecMul, dotProduct] using hv0
  have hObs : Matrix.IsObservable A C := by
    rw [← Matrix.observabilityRank_eq_card_iff_isObservable,
      Matrix.observabilityRank_eq_rank, Matrix.rank_eq_card_iff_mulVec_injective]
    intro v₁ v₂ hv; have hv0 := congrFun hv (0, 0)
    ext i; obtain rfl : i = 0 := Subsingleton.elim _ _
    simpa [A, C, Matrix.mulVec, dotProduct] using hv0
  have hLag : systemLag A C = 1 :=
    le_antisymm (systemLag_le_dim hObs (by omega)) (one_le_systemLag hObs)
  have hTraj : IsLTITrajectory A B C D 5 u_d y_d := ⟨0, fun _ ↦ rfl⟩
  have hPE3 : IsPersistentlyExciting 3 5 (by omega) (by omega) u_d := by
    rw [isPersistentlyExciting_iff_vecMul_injective]
    intro v₁ v₂ hv
    have hc0 := congrFun hv 0; have hc1 := congrFun hv 1; have hc2 := congrFun hv 2
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_one, inputHankel_apply, u_d] at hc0 hc1 hc2
    ext ⟨t, i⟩; obtain rfl : i = 0 := Subsingleton.elim _ _; fin_cases t
    · simpa using hc2
    · simpa using hc1
    · simpa using hc0
  have hRank_off : (offlineDataMatrix 1 1 5 (by omega) u_d y_d).rank = 1 * (1 + 1) + 1 := by
    rw [rank_offlineDataMatrix]
    exact (generalized_fundamental_lemma hObs hTraj (by omega) (by omega)).mp
      (willems_fundamental_lemma hCtrl hTraj (L := 2) (by omega) (by omega) hPE3)
  have hQ_pd : Q_true.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 9)
  have hR_pd : R_true.PosDef := Matrix.PosDef.one
  have hFwdOpt : IsForwardLQOptimal A B C D Q_true R_true x_bar u_o y_o := by
    rw [isForwardLQOptimal_def]; refine ⟨fun _ ↦ rfl, fun u ↦ ?_⟩
    have hy0_o : y_o 0 0 = -19 / 90 := by
      dsimp [y_o, A, B, C, D]; rw [(ltiOutput_zero_one_one_one x_bar _).1]
      simp [x_bar, extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 2), u_o]; norm_num
    have hy1_o : y_o 1 0 = 1 / 10 := by
      dsimp [y_o, A, B, C, D]; rw [(ltiOutput_zero_one_one_one x_bar _).2 0]
      simp [extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 2),
        extendFinSeq_of_lt _ (by omega : (1 : ℕ) < 2), u_o]; norm_num
    have hy0_u : ltiOutput A B C D x_bar (extendFinSeq u) 0 0 = -109 / 90 + u 0 0 := by
      dsimp [A, B, C, D]; rw [(ltiOutput_zero_one_one_one x_bar _).1]
      simp [x_bar, extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 2)]
    have hy1_u : ltiOutput A B C D x_bar (extendFinSeq u) 1 0 = u 0 0 + u 1 0 := by
      dsimp [A, B, C, D]; rw [(ltiOutput_zero_one_one_one x_bar _).2 0]
      simp [extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 2),
        extendFinSeq_of_lt _ (by omega : (1 : ℕ) < 2)]
    simp only [forwardLQCost_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, dotProduct,
      Matrix.mulVec, Fin.sum_univ_one, Q_true, R_true, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, hy0_o, hy1_o, hy0_u, hy1_u]
    rw [show u_o 0 0 = 1 from rfl, show u_o 1 0 = -9 / 10 from rfl]
    nlinarith [sq_nonneg (u 0 0 - 1), sq_nonneg (u 0 0 - 1 + (u 1 0 + 9 / 10)),
      sq_nonneg (u 1 0 + 9 / 10)]
  have hIni : IsLTITrajectory A B C D 1 u_ini y_ini := by
    refine ⟨x_bar, fun k ↦ ?_⟩; obtain rfl : k = 0 := Subsingleton.elim _ _
    dsimp [u_ini, y_ini, y_o, A, B, C, D]
    rw [prefixSeq_def, prefixSeq_def]; dsimp only
    simp only [Fin.val_castAdd, Fin.val_zero]
    rw [(ltiOutput_zero_one_one_one x_bar _).1, (ltiOutput_zero_one_one_one x_bar _).1]
    simp [extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 1),
      extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 2)]
  obtain ⟨g_star, hDEOpt⟩ :=
    dataEnabledLQOptimal_of_forwardLQOptimal hObs hTraj (by omega) (by omega) hRank_off hFwdOpt
  have hSimpOpt : IsSimplifiedLQOptimal Q_true R_true K_p K_f z_ini u_tilde :=
    (isSimplifiedLQOptimal_iff_dataEnabledLQOptimal hObs hTraj (by omega) (by omega)
      hRank_off hIni Q_true R_true u_tilde).mpr ⟨g_star, _, hDEOpt⟩
  have hKf_eq : K_f = 1 := by
    have hIni0 : IsLTITrajectory A B C D 1 (0 : Fin 1 → Fin 1 → ℝ) (0 : Fin 1 → Fin 1 → ℝ) := by
      refine ⟨0, fun k ↦ ?_⟩; obtain rfl : k = 0 := Subsingleton.elim _ _
      dsimp [A, B, C, D]; rw [(ltiOutput_zero_one_one_one 0 _).1]
      ext j; obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [extendFinSeq_zero]
    obtain ⟨x_init, hx_init⟩ := (predictedOutput_eq_ltiOutput_and_minNorm hObs hTraj (by omega)
      (by omega) hRank_off hIni0 (fun _ ↦ (1 : ℝ))).2.1
    have hx1 := congrFun (hx_init (Fin.natAdd 1 (0 : Fin 1))) 0; rw [concatSeq_natAdd] at hx1
    have hval1 : unstackSeq (predictedOutput K_p K_f (stackInitIO 0 0) (fun _ ↦ (1 : ℝ))) 0 0 =
        1 := by
      rw [hx1]
      change ltiOutput (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 x_init
        (extendFinSeq (concatSeq 0 (unstackSeq (fun _ ↦ (1 : ℝ))))) (0 + 1) 0 = 1
      rw [(ltiOutput_zero_one_one_one x_init _).2 0, Pi.add_apply,
        extendFinSeq_concatSeq_of_lt _ _ (by omega : 0 < 1),
        show (0 + 1 : ℕ) = 1 + 0 by rfl, extendFinSeq_concatSeq_add]
      simp [extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 1), unstackSeq_apply]
    have hst0 : stackInitIO (0 : Fin 1 → Fin 1 → ℝ) (0 : Fin 1 → Fin 1 → ℝ) = 0 := by
      rw [stackInitIO_def]; ext x; rcases x with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [stackSeq_apply]
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    obtain rfl : r1 = 0 := Subsingleton.elim _ _; obtain rfl : r2 = 0 := Subsingleton.elim _ _
    obtain rfl : c1 = 0 := Subsingleton.elim _ _; obtain rfl : c2 = 0 := Subsingleton.elim _ _
    have hmv : K_f (0, 0) (0, 0) =
        unstackSeq (predictedOutput K_p K_f (stackInitIO 0 0) (fun _ ↦ (1 : ℝ))) 0 0 := by
      simp [unstackSeq_apply, hst0, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hmv, hval1]; rfl
  have hKpz_eq : K_p *ᵥ z_ini = fun _ ↦ 1 := by
    obtain ⟨x_init, hx_init⟩ := (predictedOutput_eq_ltiOutput_and_minNorm hObs hTraj (by omega)
      (by omega) hRank_off hIni (0 : Fin 1 × Fin 1 → ℝ)).2.1
    have hx1 := congrFun (hx_init (Fin.natAdd 1 (0 : Fin 1))) 0; rw [concatSeq_natAdd] at hx1
    ext ⟨r1, r2⟩
    obtain rfl : r1 = 0 := Subsingleton.elim _ _; obtain rfl : r2 = 0 := Subsingleton.elim _ _
    have h2 : (K_p *ᵥ z_ini) (0, 0) =
        unstackSeq (predictedOutput K_p K_f z_ini (0 : Fin 1 × Fin 1 → ℝ)) 0 0 := by
      simp [unstackSeq_apply]
    rw [h2, hx1]
    change ltiOutput (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 x_init
      (extendFinSeq (concatSeq u_ini (unstackSeq (0 : Fin 1 × Fin 1 → ℝ)))) (0 + 1) 0 = 1
    rw [(ltiOutput_zero_one_one_one x_init _).2 0, Pi.add_apply,
      extendFinSeq_concatSeq_of_lt _ _ (by omega : 0 < 1),
      show (0 + 1 : ℕ) = 1 + 0 by rfl, extendFinSeq_concatSeq_add]
    simp [extendFinSeq_of_lt _ (by omega : (0 : ℕ) < 1), u_ini, prefixSeq_def, u_o,
      unstackSeq_apply]
  have hmem_iff : ∀ η : EuclideanSpace ℝ (TauCeti.upperTriangle 1 ⊕ TauCeti.upperTriangle 1),
      η ∈ bilevelParamSet 1 1 1 2 ↔
        (1 ≤ η.ofLp (Sum.inl ⟨(0, 0), le_rfl⟩) ∧ η.ofLp (Sum.inl ⟨(0, 0), le_rfl⟩) ≤ 2) ∧
        (1 ≤ η.ofLp (Sum.inr ⟨(0, 0), le_rfl⟩) ∧ η.ofLp (Sum.inr ⟨(0, 0), le_rfl⟩) ≤ 2) := by
    intro η; rw [bilevelParamSet_def]; simp only [Set.mem_ofPred_eq]
    rw [(loewner_iff_dotProduct (isSymm_symmQOfParam η.ofLp) 1 2).1,
      (loewner_iff_dotProduct (isSymm_symmQOfParam η.ofLp) 1 2).2,
      (loewner_iff_dotProduct (isSymm_symmROfParam η.ofLp) 1 2).1,
      (loewner_iff_dotProduct (isSymm_symmROfParam η.ofLp) 1 2).2]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨by simpa [dotProduct, Matrix.mulVec, symmQ_one_apply] using h1 (fun _ ↦ 1),
        by simpa [dotProduct, Matrix.mulVec, symmQ_one_apply] using h2 (fun _ ↦ 1)⟩,
        ⟨by simpa [dotProduct, Matrix.mulVec, symmR_one_apply] using h3 (fun _ ↦ 1),
        by simpa [dotProduct, Matrix.mulVec, symmR_one_apply] using h4 (fun _ ↦ 1)⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
      · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, symmQ_one_apply, symmR_one_apply]
        nlinarith [sq_nonneg (x 0)]
  have hθ₀_mem : θ₀ ∈ bilevelParamSet 1 1 1 2 := by rw [hmem_iff]; simp [θ₀]
  have hinnerOpt_formula : ∀ η ∈ bilevelParamSet 1 1 1 2,
      (innerOptInput K_p K_f z_ini η).ofLp (0, 0) =
        -(η.ofLp (Sum.inl ⟨(0, 0), le_rfl⟩) /
          (η.ofLp (Sum.inl ⟨(0, 0), le_rfl⟩) + η.ofLp (Sum.inr ⟨(0, 0), le_rfl⟩))) := by
    intro η hη
    have hcone := bilevelParamSet_subset_posDefParamCone (by norm_num : (0 : ℝ) < 1) hη
    have hres := congrFun (simplifiedResidual_innerOptInput_eq_zero K_p K_f z_ini hcone) (0, 0)
    rw [simplifiedResidual_def, hKf_eq, Matrix.transpose_one, Matrix.one_mul,
      ← Matrix.mulVec_mulVec, hKpz_eq] at hres
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_one, simplifiedHessian_def, Matrix.add_apply, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.transpose_apply, blockDiagWeight_apply,
      symmQ_one_apply, symmR_one_apply, ↓reduceIte] at hres
    have hbd := (hmem_iff η).mp hη
    have hden : η.ofLp (Sum.inl ⟨(0, 0), le_rfl⟩) + η.ofLp (Sum.inr ⟨(0, 0), le_rfl⟩) ≠ 0 := by
      linarith
    rw [hKf_eq]; field_simp [hden]; linarith
  have hu₀_eq : innerOptInput K_p K_f z_ini θ₀ = u₀ := by
    ext ⟨r1, r2⟩
    obtain rfl : r1 = 0 := Subsingleton.elim _ _; obtain rfl : r2 = 0 := Subsingleton.elim _ _
    rw [hinnerOpt_formula θ₀ hθ₀_mem]; simp [θ₀, u₀]; norm_num
  have hu_tilde_val : u_tilde (0, 0) = -9 / 10 := by
    simp [u_tilde, stackSeq_apply, suffixSeq_def, u_o]
  have hglobalMin : ∀ η ∈ bilevelParamSet 1 1 1 2,
      bilevelObjective K_p K_f z_ini u_tilde θ₀ ≤
        bilevelObjective K_p K_f z_ini u_tilde η := by
    intro η hη
    have hobj : ∀ x ∈ bilevelParamSet 1 1 1 2, bilevelObjective K_p K_f z_ini u_tilde x =
        (-9 / 10 + x.ofLp (Sum.inl ⟨(0, 0), le_rfl⟩) /
          (x.ofLp (Sum.inl ⟨(0, 0), le_rfl⟩) + x.ofLp (Sum.inr ⟨(0, 0), le_rfl⟩))) ^ 2 := by
      intro x hx
      rw [bilevelObjective_def]; dsimp only; rw [EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs, hu_tilde_val, hinnerOpt_formula x hx, sub_neg_eq_add]
    rw [hobj θ₀ hθ₀_mem, hobj η hη]
    have hbd := (hmem_iff η).mp hη
    set q := η.ofLp (Sum.inl ⟨(0, 0), le_rfl⟩); set r := η.ofLp (Sum.inr ⟨(0, 0), le_rfl⟩)
    have hfrac : q / (q + r) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]; linarith
    have hθ₀_val : (-9 / 10 + θ₀.ofLp (Sum.inl ⟨(0, 0), le_rfl⟩) /
        (θ₀.ofLp (Sum.inl ⟨(0, 0), le_rfl⟩) + θ₀.ofLp (Sum.inr ⟨(0, 0), le_rfl⟩))) = -7 / 30 := by
      simp [θ₀]; norm_num
    rw [hθ₀_val]; nlinarith
  have hgrad_vals :
      (bilevelGrad K_p K_f z_ini u_tilde θ₀).ofLp (Sum.inl ⟨(0, 0), le_rfl⟩) = -7 / 135 ∧
      (bilevelGrad K_p K_f z_ini u_tilde θ₀).ofLp (Sum.inr ⟨(0, 0), le_rfl⟩) = 14 / 135 := by
    have hH_val : bilevelHessianMat K_f θ₀ = Matrix.of fun _ _ ↦ (3 : ℝ) := by
      ext ⟨r1, r2⟩ ⟨c1, c2⟩
      obtain rfl : r1 = 0 := Subsingleton.elim _ _; obtain rfl : r2 = 0 := Subsingleton.elim _ _
      obtain rfl : c1 = 0 := Subsingleton.elim _ _; obtain rfl : c2 = 0 := Subsingleton.elim _ _
      rw [bilevelHessianMat_eq, hKf_eq]; simp [blockDiagWeight_apply, θ₀]; norm_num
    have hHinv_val : (bilevelHessianMat K_f θ₀)⁻¹ = Matrix.of fun _ _ ↦ (1 / 3 : ℝ) := by
      have hmul := mul_inv_bilevelHessianMat K_f
        (bilevelParamSet_subset_posDefParamCone (by norm_num : (0 : ℝ) < 1) hθ₀_mem)
      have hent := congrFun (congrFun hmul (0, 0)) (0, 0); rw [Matrix.mul_apply] at hent
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, hH_val, Matrix.of_apply,
        Matrix.one_apply_eq] at hent
      ext ⟨r1, r2⟩ ⟨c1, c2⟩
      obtain rfl : r1 = 0 := Subsingleton.elim _ _; obtain rfl : r2 = 0 := Subsingleton.elim _ _
      obtain rfl : c1 = 0 := Subsingleton.elim _ _; obtain rfl : c2 = 0 := Subsingleton.elim _ _
      rw [hH_val]; simp only [Matrix.of_apply]; linarith
    have hPhi_eval : ∀ (a b : ℝ),
        a * simplifiedPhiMatrix K_p K_f z_ini u₀.ofLp (0, 0) (Sum.inl ⟨(0, 0), le_rfl⟩) +
          b * simplifiedPhiMatrix K_p K_f z_ini u₀.ofLp (0, 0) (Sum.inr ⟨(0, 0), le_rfl⟩) =
          a * (1 / 3) + b * (-2 / 3) := fun a b ↦ by
      have hm := congrFun (simplifiedPhiMatrix_mulVec K_p K_f z_ini u₀.ofLp
        (Sum.elim (fun _ ↦ a) (fun _ ↦ b))) (0, 0)
      rw [simplifiedResidual_def, hKf_eq, Matrix.transpose_one, Matrix.one_mul,
        ← Matrix.mulVec_mulVec, hKpz_eq] at hm
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sum_upperTriangle_one,
        Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
        simplifiedHessian_def, Matrix.add_apply, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_one, Matrix.transpose_apply, blockDiagWeight_apply,
        symmQ_one_apply, symmR_one_apply, ↓reduceIte, u₀] at hm
      rw [hKf_eq]; dsimp only [u₀]; linarith
    have hPhi_inl : simplifiedPhiMatrix K_p K_f z_ini u₀.ofLp (0, 0)
        (Sum.inl ⟨(0, 0), le_rfl⟩) = 1 / 3 := by simpa using hPhi_eval 1 0
    have hPhi_inr : simplifiedPhiMatrix K_p K_f z_ini u₀.ofLp (0, 0)
        (Sum.inr ⟨(0, 0), le_rfl⟩) = -2 / 3 := by simpa using hPhi_eval 0 1
    constructor <;>
    · rw [bilevelGrad_apply, hu₀_eq, hHinv_val]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
        Matrix.transpose_apply, Matrix.of_apply, Pi.sub_apply, hu_tilde_val, hPhi_inl, hPhi_inr,
        u₀]
      norm_num
  have hnc_θ₀ : -bilevelGrad K_p K_f z_ini u_tilde θ₀ ∈
      Optimization.normalCone (bilevelParamSet 1 1 1 2) θ₀ := by
    rw [Optimization.mem_normalCone_iff]; refine ⟨hθ₀_mem, fun η hη ↦ ?_⟩
    have hbd := (hmem_iff η).mp hη
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, Fintype.sum_sum_type, sum_upperTriangle_one, PiLp.sub_apply,
      PiLp.neg_apply, hgrad_vals.1, hgrad_vals.2, θ₀, Sum.elim_inl, Sum.elim_inr]
    nlinarith
  have hgrad_pos : 0 < ‖bilevelGrad K_p K_f z_ini u_tilde θ₀‖ := by
    rw [norm_pos_iff]; intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ _ ↦ v.ofLp (Sum.inl ⟨(0, 0), le_rfl⟩)) h0
    rw [hgrad_vals.1] at h1; norm_num at h1
  refine ⟨A, B, C, D, u_d, y_d, Q_true, R_true, x_bar, u_o, y_o, θ₀, u₀,
    ⟨hCtrl, hObs⟩, hLag, hTraj, hPE3, hRank_off, hQ_pd, hR_pd, hFwdOpt, hSimpOpt,
    hθ₀_mem, hglobalMin, fun α β ε hα _ hε_pos _ ↦ ?_⟩
  have hinner0 : innerGrad K_p K_f z_ini θ₀ u₀ = 0 := by
    rw [← hu₀_eq]
    exact innerGrad_innerOptInput_eq_zero K_p K_f z_ini
      (bilevelParamSet_subset_posDefParamCone (by norm_num : (0 : ℝ) < 1) hθ₀_mem)
  have hpg0 : projGradMapping 1 2 K_p K_f z_ini u_tilde α θ₀ = 0 :=
    (projGradMapping_eq_zero_iff_mem_normalCone (by norm_num) hα K_p K_f z_ini u_tilde
      hθ₀_mem).mpr hnc_θ₀
  have hproj_fix : Optimization.metricProj (bilevelParamSet 1 1 1 2)
      (θ₀ - α • approxBilevelGrad K_p K_f z_ini u_tilde θ₀ u₀) = θ₀ := by
    rw [← hu₀_eq, approxBilevelGrad_innerOptInput]
    have h1 := hpg0; rw [projGradMapping_def] at h1; dsimp only at h1
    rw [smul_eq_zero, inv_eq_zero, or_iff_right hα.ne', sub_eq_zero] at h1; exact h1.symm
  refine ⟨fun _ ↦ ⟨rfl, by rw [hinner0, norm_zero]⟩,
    ⟨hθ₀_mem, fun k ↦ by rw [hinner0, norm_zero]; exact (hε_pos k).le, fun _ ↦ hproj_fix.symm⟩,
    hpg0, hnc_θ₀, fun _ ↦ hgrad_pos, fun htend ↦ ?_⟩
  linarith [tendsto_nhds_unique tendsto_const_nhds htend]

end Papers.arxiv_2409_10884
