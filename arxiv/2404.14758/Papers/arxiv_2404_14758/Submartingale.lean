module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14758.Expectation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Submartingale Building Blocks (`arxiv-2404.14758`)

Formalizes Lemmas 5–8 (`\ref{submartingale_prop}`, `\ref{BV}`, `\ref{Quadratic_bound}`,
`\ref{high_prob}`):

1. `mem_localNeighborhood_exp_two_of_sq_le`: neighborhood propagation from
   $\|\Delta_t\|_H^2 \le e^2 \|\tilde{\Delta}\|_H^2$.
2. `lemma5_submartingale_prop` (`Lemma 5`, `\ref{submartingale_prop}`): one-step supermartingale
   drift $\mathbb{E}_t[\|\Delta_{t+1}\|_H] \le (1 - \frac{\eta}{32\sqrt{\alpha}}) \|\Delta_t\|_H$.
3. `lemma6_bounded_variation` (`Lemma 6`, `\ref{BV}`): lower bound
   $\|\tilde{\Delta}\|_H \le 2 \omega \mathbb{E}_t[\|\Delta_{t+1}\|_H]$ via Jensen's inequality and
   Lemma 4 (`\ref{MVT}`).
4. `lemma7_quadratic_bound` and `lemma7_quadratic_bound_strict` (`Lemma 7`,
   `\ref{Quadratic_bound}`): conditional variance bounds
   $\mathbb{E}_t[(\|\Delta_{t+1}\|_H - \mathbb{E}_t\|\Delta_{t+1}\|_H)^2] \le
   80 \eta \frac{\beta}{\gamma \sqrt{\alpha}} (\mathbb{E}_t\|\Delta_{t+1}\|_H)^2$ (and strict `<`
   when $\tilde{x} \ne x^*$ and $\beta > 0$).
5. `lemma8_high_prob_pointwise` and `lemma8_high_prob` (`Lemma 8`, `\ref{high_prob}`): one-step
   two-sided ratio concentration
   $(1 + s)^{-1} \mathbb{E}_t\|\Delta_{t+1}\|_H \le \|\Delta_{t+1}\|_H \le
   (1 + s) \mathbb{E}_t\|\Delta_{t+1}\|_H$ with $s \le 1$.
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_14758

section SubmartingaleLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

/-- Gradient-noise scale parameter `M`: `κ / b` when `b < (8 / 9) κ`, and `√(κ / b)` otherwise. -/
noncomputable def noiseParamM (P : FiniteSumProblem ι n) (b : ℕ) : ℝ :=
  if (b : ℝ) < (8 / 9 : ℝ) * P.kappa then P.kappa / (b : ℝ)
  else Real.sqrt (P.kappa / (b : ℝ))

/-- Definitional unfolding of `noiseParamM`. -/
theorem noiseParamM_def (P : FiniteSumProblem ι n) (b : ℕ) :
    noiseParamM P b =
      if (b : ℝ) < (8 / 9 : ℝ) * P.kappa then P.kappa / (b : ℝ)
      else Real.sqrt (P.kappa / (b : ℝ)) := rfl

/-- High-probability Euclidean gradient-noise bound used in the vector Bernstein tail estimate. -/
noncomputable def lma3Bound (P : FiniteSumProblem ι n) (b : ℕ) (delta : ℝ)
    (xStar xtilde xt : EuclideanSpace ℝ ι) : ℝ :=
  if (b : ℝ) < (8 / 9 : ℝ) * P.kappa then
    (16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))) *
      Real.log ((n : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde)
  else
    4 * Real.sqrt (P.lam / (b : ℝ)) *
      Real.log ((n : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde)

/-- Definitional unfolding of `lma3Bound`. -/
theorem lma3Bound_def (P : FiniteSumProblem ι n) (b : ℕ) (delta : ℝ)
    (xStar xtilde xt : EuclideanSpace ℝ ι) :
    lma3Bound P b delta xStar xtilde xt =
      if (b : ℝ) < (8 / 9 : ℝ) * P.kappa then
        (16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))) *
          Real.log ((n : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde)
      else
        4 * Real.sqrt (P.lam / (b : ℝ)) *
          Real.log ((n : ℝ) / ((b : ℝ) * delta)) * P.localNorm xStar (xt - xtilde) := rfl

private noncomputable def sqrtHessCLM (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  let S : Matrix ι ι ℝ := CFC.sqrt (P.hess xStar)
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (S *ᵥ v.ofLp)
      map_add' := fun u v ↦ by
        ext i
        simp [WithLp.ofLp_add, Matrix.mulVec_add]
      map_smul' := fun r v ↦ by
        ext i
        simp [WithLp.ofLp_smul, Matrix.mulVec_smul] }

private lemma localNorm_eq_norm_sqrtHessCLM (P : FiniteSumProblem ι n)
    (xStar v : EuclideanSpace ℝ ι) :
    P.localNorm xStar v = ‖sqrtHessCLM P xStar v‖ := by
  let H := P.hess xStar
  let S : Matrix ι ι ℝ := CFC.sqrt H
  have hH_pos : H.PosDef := P.posDef_hess xStar
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian
  have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH_pos.posSemidef.nonneg
  rw [FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_def]
  change Real.sqrt (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) = ‖WithLp.toLp 2 (S *ᵥ v.ofLp)‖
  have h1 : v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ v.ofLp)) := by
    rw [hS_symm.eq, Matrix.mulVec_mulVec, hSS]
  have hquad : v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = ‖WithLp.toLp 2 (S *ᵥ v.ofLp)‖ ^ 2 := by
    rw [h1, Matrix.dotProduct_transpose_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
  rw [hquad, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality for the local Mahalanobis norm `P.localNorm xStar`. -/
lemma localNorm_triangle (P : FiniteSumProblem ι n) (xStar u v : EuclideanSpace ℝ ι) :
    P.localNorm xStar (u + v) ≤ P.localNorm xStar u + P.localNorm xStar v := by
  rw [localNorm_eq_norm_sqrtHessCLM, localNorm_eq_norm_sqrtHessCLM,
    localNorm_eq_norm_sqrtHessCLM, map_add]
  exact norm_add_le _ _

/-- Reverse triangle inequality `‖u‖_H - ‖v‖_H ≤ ‖u - v‖_H` for `P.localNorm xStar`. -/
lemma localNorm_sub_ge_sub (P : FiniteSumProblem ι n) (xStar u v : EuclideanSpace ℝ ι) :
    P.localNorm xStar u - P.localNorm xStar v ≤ P.localNorm xStar (u - v) := by
  rw [localNorm_eq_norm_sqrtHessCLM, localNorm_eq_norm_sqrtHessCLM,
    localNorm_eq_norm_sqrtHessCLM, map_sub]
  exact norm_sub_norm_le _ _

/-- Jensen's inequality for Bochner integrals under the local Mahalanobis norm. -/
lemma localNorm_integral_le (P : FiniteSumProblem ι n) (xStar : EuclideanSpace ℝ ι)
    {b : ℕ} (Z : Batch n b → EuclideanSpace ℝ ι) :
    P.localNorm xStar (∫ β0 : Batch n b, Z β0 ∂(uniformBatch n b)) ≤
      ∫ β0 : Batch n b, P.localNorm xStar (Z β0) ∂(uniformBatch n b) := by
  simp_rw [localNorm_eq_norm_sqrtHessCLM]
  rw [← (sqrtHessCLM P xStar).integral_comp_comm Integrable.of_finite]
  exact norm_integral_le_integral_norm _

private noncomputable def etaInvHhatCLM (Hhat : Matrix ι ι ℝ) (eta : ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  eta • LinearMap.toContinuousLinearMap
    { toFun := fun v : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (Hhat⁻¹ *ᵥ v.ofLp)
      map_add' := fun u v ↦ by ext i; simp [WithLp.ofLp_add, Matrix.mulVec_add]
      map_smul' := fun r v ↦ by ext i; simp [WithLp.ofLp_smul, Matrix.mulVec_smul] }

private lemma integral_svrnStep_sub (P : FiniteSumProblem ι n) {b : ℕ} (hb : 0 < b)
    (Hhat : Matrix ι ι ℝ) (eta : ℝ) (xtilde xt xStar : EuclideanSpace ℝ ι) :
    ∫ β0 : Batch n b, (svrnStep P Hhat eta xtilde β0 xt - xStar) ∂(uniformBatch n b) =
      approxNewtonStep P Hhat eta xt - xStar := by
  have hrew : (fun β0 : Batch n b ↦ svrnStep P Hhat eta xtilde β0 xt - xStar) =
      fun β0 ↦ (xt - xStar) - etaInvHhatCLM Hhat eta (svrgGrad P β0 xtilde xt) := by
    ext β0 i
    simp only [svrnStep_def, PiLp.sub_apply, etaInvHhatCLM, smul_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rw [hrew, integral_sub (integrable_const _) Integrable.of_finite, integral_const,
    probReal_univ, one_smul, (etaInvHhatCLM Hhat eta).integral_comp_comm Integrable.of_finite,
    integral_svrgGrad P hb xtilde xt]
  ext i
  simp only [approxNewtonStep_def, PiLp.sub_apply, etaInvHhatCLM, smul_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply,
    smul_eq_mul]
  ring

private lemma localNorm_sub_xtilde_le_of_sq_le (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι}
    (hxt_hi : P.localNorm xStar (xt - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2) :
    P.localNorm xStar (xt - xtilde) ≤
      (Real.exp 1 + 1) * P.localNorm xStar (xtilde - xStar) := by
  have htri : P.localNorm xStar (xt - xtilde) ≤
      P.localNorm xStar (xt - xStar) + P.localNorm xStar (xtilde - xStar) := by
    have hrew : xt - xtilde = (xt - xStar) + (-(xtilde - xStar)) := by abel
    rw [hrew]
    have h := localNorm_triangle P xStar (xt - xStar) (-(xtilde - xStar))
    simp_rw [FiniteSumProblem.localNorm_def] at h ⊢
    rwa [Optimization.hessianLocalNorm_neg] at h
  have hlin : P.localNorm xStar (xt - xStar) ≤
      Real.exp 1 * P.localNorm xStar (xtilde - xStar) := by
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [sq, ← Real.exp_add]; norm_num, ← mul_pow]
      at hxt_hi
    exact (sq_le_sq₀ (Optimization.hessianLocalNorm_nonneg _ _ _)
      (mul_nonneg (Real.exp_pos 1).le (Optimization.hessianLocalNorm_nonneg _ _ _))).mp hxt_hi
  linarith

private lemma localNorm_xtilde_sub_sq_le_of_sq_le (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι}
    (hxt_hi : P.localNorm xStar (xt - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2) :
    P.localNorm xStar (xtilde - xt) ^ 2 ≤
      (Real.exp 1 + 1) ^ 2 * P.localNorm xStar (xtilde - xStar) ^ 2 := by
  have hlin := localNorm_sub_xtilde_le_of_sq_le P hxt_hi
  simp_rw [FiniteSumProblem.localNorm_def] at hlin ⊢
  rw [Optimization.hessianLocalNorm_sub_comm P.obj xStar xtilde xt]
  simpa only [mul_pow] using
    pow_le_pow_left₀ (Optimization.hessianLocalNorm_nonneg _ _ _) hlin 2

/-- Neighborhood propagation: if $\tilde{x} \in \mathcal{U}_f'(\varepsilon_0 \eta)$ and
$\|x_t - x^*\|_H^2 \le e^2 \|\tilde{x} - x^*\|_H^2$, then
$x_t \in \mathcal{U}_f'(e^2 \varepsilon_0 \eta)$. -/
theorem mem_localNeighborhood_exp_two_of_sq_le (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι} {eps0 eta : ℝ}
    (heps0 : 0 ≤ eps0) (heta0 : 0 ≤ eta)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hsq : P.localNorm xStar (xt - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2) :
    xt ∈ localNeighborhood P xStar (Real.exp 2 * eps0 * eta) := by
  rw [mem_localNeighborhood_iff] at hxtilde ⊢
  have hexp2_eq : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
  have hlin : P.localNorm xStar (xt - xStar) ≤
      Real.exp 1 * P.localNorm xStar (xtilde - xStar) := by
    have hnn1 : 0 ≤ P.localNorm xStar (xt - xStar) :=
      Optimization.hessianLocalNorm_nonneg P.obj xStar _
    have hnn2 : 0 ≤ Real.exp 1 * P.localNorm xStar (xtilde - xStar) :=
      mul_nonneg (Real.exp_pos 1).le (Optimization.hessianLocalNorm_nonneg P.obj xStar _)
    rw [hexp2_eq, ← mul_pow] at hsq
    exact (sq_le_sq₀ hnn1 hnn2).mp hsq
  have he1_le_e2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have hmul_lt : Real.exp 1 * P.localNorm xStar (xtilde - xStar) <
      Real.exp 1 * ((P.mu ^ ((3 : ℝ) / 2) / P.L) * (eps0 * eta)) :=
    mul_lt_mul_of_pos_left hxtilde (Real.exp_pos 1)
  have hcoeff_nn : 0 ≤ (P.mu ^ ((3 : ℝ) / 2) / P.L) * (eps0 * eta) :=
    mul_nonneg (div_nonneg (Real.rpow_pos_of_pos P.hmu_pos _).le P.hL_pos.le)
      (mul_nonneg heps0 heta0)
  have hmul_le : Real.exp 1 * ((P.mu ^ ((3 : ℝ) / 2) / P.L) * (eps0 * eta)) ≤
      Real.exp 2 * ((P.mu ^ ((3 : ℝ) / 2) / P.L) * (eps0 * eta)) :=
    mul_le_mul_of_nonneg_right he1_le_e2 hcoeff_nn
  exact (hlin.trans_lt hmul_lt).trans_le (by rw [← mul_assoc]; nlinarith)

private lemma sq_integral_le_integral_sq_uniformBatch {b : ℕ} (g : Batch n b → ℝ) :
    (∫ β0 : Batch n b, g β0 ∂(uniformBatch n b)) ^ 2 ≤
      ∫ β0 : Batch n b, g β0 ^ 2 ∂(uniformBatch n b) := by
  set m : ℝ := ∫ β0 : Batch n b, g β0 ∂(uniformBatch n b)
  have hvar : 0 ≤ ∫ β0 : Batch n b, (g β0 - m) ^ 2 ∂(uniformBatch n b) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∀ β0 : Batch n b, (g β0 - m) ^ 2 = g β0 ^ 2 - 2 * m * g β0 + m ^ 2 := fun β0 ↦ by
    ring
  simp_rw [hexp] at hvar
  rw [integral_add
      (f := fun β0 : Batch n b ↦ g β0 ^ 2 - 2 * m * g β0)
      (g := fun _ : Batch n b ↦ m ^ 2)
      (Integrable.of_finite (μ := uniformBatch n b)) (integrable_const _),
    integral_sub
      (f := fun β0 : Batch n b ↦ g β0 ^ 2)
      (g := fun β0 : Batch n b ↦ 2 * m * g β0)
      (Integrable.of_finite (μ := uniformBatch n b)) (Integrable.of_finite (μ := uniformBatch n b)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
  change 0 ≤ ∫ β0, g β0 ^ 2 ∂(uniformBatch n b) - 2 * m * m + m ^ 2 at hvar
  linarith

/-- One-step supermartingale contraction in $\|\cdot\|_H$ outside the convergence target region.
-/
theorem lemma5_submartingale_prop (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b : ℕ} (hb : 0 < b) {alpha beta gamma eps0 eta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hγ : 0 < gamma) (hbg_ratio : 3 * beta / gamma < 1 / 16)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt : xt ∈ localNeighborhood P xStar (Real.exp 2 * eps0 * eta))
    (hlower : P.localNorm xStar (xtilde - xStar) ^ 2 ≤
      ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) * P.localNorm xStar (xt - xStar) ^ 2) :
    ∫ β0 : Batch n b, P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar)
        ∂(uniformBatch n b) ≤
      (1 - eta / (32 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hα : 1 ≤ alpha := hH.1
  have hsα : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr (by linarith)
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hexp1 := theorem2_exp_step P hxStar hb hH he2 heps0 heps heta0 heta1 heta2 hxtilde hxt
  have hnoise_term :
      3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
        (eta / (16 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) ^ 2 := by
    have hc_nn : 0 ≤ 3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg eta))
        (div_nonneg (mul_nonneg (by linarith) P.kappa_pos.le) hb_pos.le)
    have h1 := mul_le_mul_of_nonneg_left hlower hc_nn
    have hcoeff : 3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) *
          ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) =
        (eta / Real.sqrt alpha) * (3 * beta / gamma) := by
      rw [hη_eq]
      have hb0 : (b : ℝ) ≠ 0 := hb_pos.ne'
      have hn0 : (n : ℝ) ≠ 0 := P.n_pos.ne'
      have hκ0 : P.kappa ≠ 0 := P.kappa_pos.ne'
      have hα0 : alpha ≠ 0 := by linarith
      have hs0 : Real.sqrt alpha ≠ 0 := hsα.ne'
      have hγ0 : gamma ≠ 0 := hγ.ne'
      have hsq : Real.sqrt alpha ^ 2 = alpha := Real.sq_sqrt (by linarith)
      rw [div_pow, mul_pow, mul_pow, hsq]
      field_simp
    have hcoeff_eq :
        (3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ))) * ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) =
          (eta / Real.sqrt alpha) * (3 * beta / gamma) := hcoeff
    rw [← mul_assoc (3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ))), hcoeff_eq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hratio_le : 3 * beta / gamma ≤ 1 / 16 := hbg_ratio.le
    calc
      (eta / Real.sqrt alpha) * (3 * beta / gamma)
          ≤ (eta / Real.sqrt alpha) * (1 / 16) :=
            mul_le_mul_of_nonneg_left hratio_le (div_nonneg heta0 hsα.le)
      _ = eta / (16 * Real.sqrt alpha) := by ring
  have hsq_bound :
      ∫ β0 : Batch n b, P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) ^ 2
          ∂(uniformBatch n b) ≤
        (1 - eta / (32 * Real.sqrt alpha)) ^ 2 * P.localNorm xStar (xt - xStar) ^ 2 := by
    have h1 : (1 - eta / (8 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) ^ 2 +
          3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
        (1 - eta / (16 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) ^ 2 := by
      calc
        (1 - eta / (8 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) ^ 2 +
            3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2
            ≤ (1 - eta / (8 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) ^ 2 +
                (eta / (16 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) ^ 2 :=
              add_le_add le_rfl hnoise_term
        _ = (1 - eta / (16 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) ^ 2 := by ring
    have h2 : 1 - eta / (16 * Real.sqrt alpha) ≤ (1 - eta / (32 * Real.sqrt alpha)) ^ 2 := by
      have hs0 : Real.sqrt alpha ≠ 0 := hsα.ne'
      have halg : (1 - eta / (32 * Real.sqrt alpha)) ^ 2 - (1 - eta / (16 * Real.sqrt alpha)) =
          (eta / (32 * Real.sqrt alpha)) ^ 2 := by
        field_simp; ring
      linarith [sq_nonneg (eta / (32 * Real.sqrt alpha))]
    exact hexp1.trans (h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)))
  have hjensen := sq_integral_le_integral_sq_uniformBatch
    (fun β0 : Batch n b ↦ P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar))
  have hrate_nn : 0 ≤ 1 - eta / (32 * Real.sqrt alpha) := by
    have h1 : eta / (32 * Real.sqrt alpha) ≤
        (1 / (4 * Real.sqrt alpha)) / (32 * Real.sqrt alpha) :=
      div_le_div_of_nonneg_right heta1.le (mul_nonneg (by norm_num) hsα.le)
    have h2 : (1 / (4 * Real.sqrt alpha)) / (32 * Real.sqrt alpha) ≤ 1 / 128 := by
      have hsq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt (by linarith)
      rw [div_div,
        show 4 * Real.sqrt alpha * (32 * Real.sqrt alpha) =
          128 * (Real.sqrt alpha * Real.sqrt alpha) by ring, hsq]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hnorm_nn : 0 ≤ P.localNorm xStar (xt - xStar) :=
    Optimization.hessianLocalNorm_nonneg P.obj xStar _
  have hint_nn : 0 ≤ ∫ β0 : Batch n b,
      P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) ∂(uniformBatch n b) :=
    integral_nonneg fun _ ↦ Optimization.hessianLocalNorm_nonneg P.obj xStar _
  rw [← mul_pow] at hsq_bound
  exact (sq_le_sq₀ hint_nn (mul_nonneg hrate_nn hnorm_nn)).mp (hjensen.trans hsq_bound)

/-- Bounded-variation lower bound
$\|\tilde{\Delta}\|_H \le 2 \omega \mathbb{E}_t[\|\Delta_{t+1}\|_H]$ inside the active region
where $\frac{\kappa \alpha^2 \gamma}{n} \|\tilde{\Delta}\|_H^2 \le \|\Delta_t\|_H^2 \le e^2
\|\tilde{\Delta}\|_H^2$ and $\omega = \sqrt{n / (\kappa \alpha^2 \gamma)}$. -/
theorem lemma6_bounded_variation (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b : ℕ} (hb : 0 < b) {alpha gamma eps0 eta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hγ : 0 < gamma)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt_hi : P.localNorm xStar (xt - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2)
    (hxt_lo : (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
      P.localNorm xStar (xt - xStar) ^ 2) :
    (1 / 2 : ℝ) * P.localNorm xStar (xt - xStar) ≤
        ∫ β0 : Batch n b, P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar)
          ∂(uniformBatch n b) ∧
      P.localNorm xStar (xtilde - xStar) ≤
        2 * Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) *
          ∫ β0 : Batch n b, P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar)
            ∂(uniformBatch n b) := by
  have hxt_mem : xt ∈ localNeighborhood P xStar (Real.exp 2 * eps0 * eta) :=
    mem_localNeighborhood_exp_two_of_sq_le P heps0 heta0 hxtilde hxt_hi
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  let Z : Batch n b → EuclideanSpace ℝ ι :=
    fun β0 ↦ svrnStep P Hhat eta xtilde β0 xt - xStar
  have hint_Z : ∫ β0 : Batch n b, Z β0 ∂(uniformBatch n b) =
      (xt - xStar) - eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp) := by
    rw [show ∫ β0 : Batch n b, Z β0 ∂(uniformBatch n b) =
        approxNewtonStep P Hhat eta xt - xStar from
      integral_svrnStep_sub P hb Hhat eta xtilde xt xStar]
    ext i
    simp only [approxNewtonStep_def, PiLp.sub_apply]
    ring
  have hmvt := lemma4_mvt P hxStar hH he2 heps0 heps heta0 heta hxtilde hxt_mem
  have hjensen := localNorm_integral_le P xStar Z
  rw [hint_Z] at hjensen
  have hrev := (localNorm_sub_ge_sub P xStar (xt - xStar)
    (eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp))).trans hjensen
  have hsmul : P.localNorm xStar (eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) =
      eta * P.localNorm xStar (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) := by
    rw [FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_smul,
      abs_of_nonneg heta0]
    rfl
  rw [hsmul] at hrev
  have h2η : 2 * eta * Real.sqrt alpha ≤ 1 / 2 := by
    have hα : 1 ≤ alpha := hH.1
    have hsα : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr (by linarith)
    calc
      2 * eta * Real.sqrt alpha = eta * (2 * Real.sqrt alpha) := by ring
      _ ≤ (1 / (4 * Real.sqrt alpha)) * (2 * Real.sqrt alpha) :=
          mul_le_mul_of_nonneg_right heta (mul_nonneg zero_le_two hsα.le)
      _ = 1 / 2 := by
          have hs0 : Real.sqrt alpha ≠ 0 := hsα.ne'
          field_simp
          norm_num
  have hhalf : (1 / 2 : ℝ) * P.localNorm xStar (xt - xStar) ≤
      ∫ β0 : Batch n b, P.localNorm xStar (Z β0) ∂(uniformBatch n b) := by
    have hnn := Optimization.hessianLocalNorm_nonneg P.obj xStar (xt - xStar)
    have hstep1 : (1 - 2 * eta * Real.sqrt alpha) * P.localNorm xStar (xt - xStar) ≤
        P.localNorm xStar (xt - xStar) -
          eta * P.localNorm xStar (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) := by
      have hmul := mul_le_mul_of_nonneg_left hmvt heta0
      linarith
    have hstep2 : (1 / 2 : ℝ) * P.localNorm xStar (xt - xStar) ≤
        (1 - 2 * eta * Real.sqrt alpha) * P.localNorm xStar (xt - xStar) :=
      mul_le_mul_of_nonneg_right (by linarith [h2η]) hnn
    exact hstep2.trans (hstep1.trans hrev)
  refine ⟨hhalf, ?_⟩
  set ω_bv : ℝ := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
  have hα : 1 ≤ alpha := hH.1
  have hκ_pos : 0 < P.kappa := P.kappa_pos
  have hcoeff_pos : 0 < P.kappa * alpha ^ 2 * gamma := by positivity
  have hΔ_lo : P.localNorm xStar (xtilde - xStar) ≤ ω_bv * P.localNorm xStar (xt - xStar) := by
    have hmul : P.localNorm xStar (xtilde - xStar) ^ 2 ≤
        ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) * P.localNorm xStar (xt - xStar) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hxt_lo (div_nonneg P.n_pos.le hcoeff_pos.le)
      refine le_trans ?_ h1
      have : (n : ℝ) / (P.kappa * alpha ^ 2 * gamma) *
          (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) = 1 := by
        field_simp [P.n_pos.ne', hcoeff_pos.ne']
      rw [← mul_assoc, this, one_mul]
    have hsq_eq : ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) * P.localNorm xStar (xt - xStar) ^ 2 =
        (ω_bv * P.localNorm xStar (xt - xStar)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg P.n_pos.le hcoeff_pos.le)]
    rw [hsq_eq] at hmul
    exact (sq_le_sq₀ (Optimization.hessianLocalNorm_nonneg P.obj xStar _)
      (mul_nonneg (Real.sqrt_nonneg _)
        (Optimization.hessianLocalNorm_nonneg P.obj xStar _))).mp hmul
  exact hΔ_lo.trans (by
    have h1 := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * ω_bv)
    linarith)

private lemma lemma7_quadratic_bound_sixty (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b : ℕ} (hb : 0 < b) {alpha beta gamma eps0 eta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hγ : 0 < gamma)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt_hi : P.localNorm xStar (xt - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2)
    (hxt_lo : (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
      P.localNorm xStar (xt - xStar) ^ 2) :
    let E_step := ∫ β0 : Batch n b,
      P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) ∂(uniformBatch n b)
    ∫ β0 : Batch n b,
        (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) - E_step) ^ 2
          ∂(uniformBatch n b) ≤
      60 * eta * (beta / (gamma * Real.sqrt alpha)) * E_step ^ 2 := by
  intro E_step
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hα : 1 ≤ alpha := hH.1
  have hsα : 1 ≤ Real.sqrt alpha := by simpa using Real.sqrt_le_sqrt hα
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hxt_mem : xt ∈ localNeighborhood P xStar (Real.exp 2 * eps0 * eta) :=
    mem_localNeighborhood_exp_two_of_sq_le P heps0 heta0 hxtilde hxt_hi
  have hH_pos : (P.hess xStar).PosDef := P.posDef_hess xStar
  have hH_symm : (P.hess xStar).IsSymm := P.isSymm_hess xStar
  set H := P.hess xStar
  set a : EuclideanSpace ℝ ι := approxNewtonStep P Hhat eta xt - xStar
  let noise : Batch n b → EuclideanSpace ℝ ι :=
    fun β0 ↦ eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp)
  let Z : Batch n b → EuclideanSpace ℝ ι :=
    fun β0 ↦ svrnStep P Hhat eta xtilde β0 xt - xStar
  have hvar_eq :
      ∫ β0 : Batch n b, (P.localNorm xStar (Z β0) - E_step) ^ 2 ∂(uniformBatch n b) =
        ∫ β0 : Batch n b, P.localNorm xStar (Z β0) ^ 2 ∂(uniformBatch n b) - E_step ^ 2 := by
    have hexp : ∀ β0 : Batch n b, (P.localNorm xStar (Z β0) - E_step) ^ 2 =
        P.localNorm xStar (Z β0) ^ 2 - 2 * E_step * P.localNorm xStar (Z β0) + E_step ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp]
    rw [integral_add
        (f := fun β0 : Batch n b ↦ P.localNorm xStar (Z β0) ^ 2 -
          2 * E_step * P.localNorm xStar (Z β0))
        (g := fun _ : Batch n b ↦ E_step ^ 2)
        (Integrable.of_finite (μ := uniformBatch n b)) (integrable_const _),
      integral_sub
        (f := fun β0 : Batch n b ↦ P.localNorm xStar (Z β0) ^ 2)
        (g := fun β0 : Batch n b ↦ 2 * E_step * P.localNorm xStar (Z β0))
        (Integrable.of_finite (μ := uniformBatch n b))
        (Integrable.of_finite (μ := uniformBatch n b)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ β0, P.localNorm xStar (Z β0) ^ 2 ∂(uniformBatch n b)) - 2 * E_step * E_step +
      E_step ^ 2 = _
    ring
  have hsq_eq :
      ∫ β0 : Batch n b, P.localNorm xStar (Z β0) ^ 2 ∂(uniformBatch n b) =
        P.localNorm xStar a ^ 2 +
          ∫ β0 : Batch n b, P.localNorm xStar (noise β0) ^ 2 ∂(uniformBatch n b) := by
    have hdecomp : ∀ β0 : Batch n b, Z β0 = a + noise β0 := fun β0 ↦ by
      ext i
      simp only [Z, a, noise, svrnStep_def, approxNewtonStep_def, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      have hvec : (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp) i =
          (Hhat⁻¹ *ᵥ (P.grad xt).ofLp) i - (Hhat⁻¹ *ᵥ (svrgGrad P β0 xtilde xt).ofLp) i := by
        rw [WithLp.ofLp_sub, Matrix.mulVec_sub]
        rfl
      rw [hvec]
      ring
    have hexpand : ∀ β0 : Batch n b,
        P.localNorm xStar (Z β0) ^ 2 =
          P.localNorm xStar a ^ 2 + 2 * ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β0⟫_ℝ +
            P.localNorm xStar (noise β0) ^ 2 := fun β0 ↦ by
      rw [hdecomp β0]
      simp_rw [FiniteSumProblem.localNorm_def]
      rw [Optimization.sq_hessianLocalNorm_of_posSemidef hH_pos.posSemidef (a + noise β0),
        Optimization.sq_hessianLocalNorm_of_posSemidef hH_pos.posSemidef a,
        Optimization.sq_hessianLocalNorm_of_posSemidef hH_pos.posSemidef (noise β0)]
      have hinner_cross :
          a.ofLp ⬝ᵥ (H *ᵥ (noise β0).ofLp) = ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β0⟫_ℝ := by
        have h1 : a.ofLp ⬝ᵥ (H *ᵥ (noise β0).ofLp) = a.ofLp ⬝ᵥ (Hᵀ *ᵥ (noise β0).ofLp) := by
          rw [hH_symm.eq]
        rw [h1, Matrix.dotProduct_transpose_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, WithLp.ofLp_toLp]
      have hsym_cross : (noise β0).ofLp ⬝ᵥ (H *ᵥ a.ofLp) = a.ofLp ⬝ᵥ (H *ᵥ (noise β0).ofLp) := by
        simpa only [hH_symm.eq] using Matrix.dotProduct_transpose_mulVec H (noise β0).ofLp a.ofLp
      change (a + noise β0).ofLp ⬝ᵥ (H *ᵥ (a + noise β0).ofLp) =
        a.ofLp ⬝ᵥ (H *ᵥ a.ofLp) + 2 * ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β0⟫_ℝ +
          (noise β0).ofLp ⬝ᵥ (H *ᵥ (noise β0).ofLp)
      rw [WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hsym_cross, hinner_cross]
      ring
    have hnoise_mean : ∫ β0 : Batch n b, noise β0 ∂(uniformBatch n b) = 0 := by
      have hrew : (fun β0 : Batch n b ↦ noise β0) =
          fun β0 ↦ etaInvHhatCLM Hhat eta (P.grad xt - svrgGrad P β0 xtilde xt) := by
        ext β0 i
        rfl
      rw [hrew, (etaInvHhatCLM Hhat eta).integral_comp_comm Integrable.of_finite,
        integral_sub (integrable_const _) Integrable.of_finite, integral_const,
        probReal_univ, one_smul, integral_svrgGrad P hb xtilde xt, sub_self, map_zero]
    have hcross_int :
        ∫ β0 : Batch n b, (2 * ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β0⟫_ℝ)
          ∂(uniformBatch n b) = 0 := by
      have hrew : (fun β0 : Batch n b ↦ ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β0⟫_ℝ) =
          fun β0 ↦ (innerSL ℝ (WithLp.toLp 2 (H *ᵥ a.ofLp))) (noise β0) := funext fun _ ↦ rfl
      rw [integral_const_mul, hrew,
        (innerSL ℝ (WithLp.toLp 2 (H *ᵥ a.ofLp))).integral_comp_comm Integrable.of_finite,
        hnoise_mean, map_zero, mul_zero]
    simp_rw [hexpand]
    rw [integral_add
        (f := fun β0 : Batch n b ↦ P.localNorm xStar a ^ 2 +
          2 * ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β0⟫_ℝ)
        (g := fun β0 : Batch n b ↦ P.localNorm xStar (noise β0) ^ 2)
        (Integrable.of_finite (μ := uniformBatch n b))
        (Integrable.of_finite (μ := uniformBatch n b)),
      integral_add
        (f := fun _ : Batch n b ↦ P.localNorm xStar a ^ 2)
        (g := fun β0 : Batch n b ↦ 2 * ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β0⟫_ℝ)
        (integrable_const _) (Integrable.of_finite (μ := uniformBatch n b)),
      integral_const, probReal_univ, one_smul, hcross_int, add_zero]
  have ha_le_E : P.localNorm xStar a ^ 2 ≤ E_step ^ 2 := by
    have hint_Z : ∫ β0 : Batch n b, Z β0 ∂(uniformBatch n b) = a :=
      integral_svrnStep_sub P hb Hhat eta xtilde xt xStar
    have hjen := localNorm_integral_le P xStar Z
    rw [hint_Z] at hjen
    exact pow_le_pow_left₀ (Optimization.hessianLocalNorm_nonneg P.obj xStar a) hjen 2
  have hnoise_pt : ∀ β0 : Batch n b,
      P.localNorm xStar (noise β0) ^ 2 ≤
        eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) *
          ‖svrgGrad P β0 xtilde xt - P.grad xt‖ ^ 2 := fun β0 ↦ by
    have hsm : P.localNorm xStar (noise β0) ^ 2 =
        eta ^ 2 * P.localNorm xStar
          (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp)) ^ 2 := by
      dsimp [noise]
      rw [FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_smul, mul_pow, sq_abs]
      rfl
    rw [hsm, norm_sub_rev (svrgGrad P β0 xtilde xt) (P.grad xt)]
    have hinv := localNorm_invHhat_sq_le P hH (mul_nonneg heps0 heta0) hxtilde
      (P.grad xt - svrgGrad P β0 xtilde xt)
    nlinarith [sq_nonneg eta]
  have hnoise_int :
      ∫ β0 : Batch n b, P.localNorm xStar (noise β0) ^ 2 ∂(uniformBatch n b) ≤
        eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) *
          ((1 + Real.exp 2 * eps0 * eta) * (P.lam / (b : ℝ)) *
            P.localNorm xStar (xtilde - xt) ^ 2) := by
    have h1 := integral_mono (Integrable.of_finite (μ := uniformBatch n b))
      (Integrable.of_finite (μ := uniformBatch n b)) hnoise_pt
    rw [integral_const_mul] at h1
    have hcoeff_nn : 0 ≤ eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) :=
      mul_nonneg (sq_nonneg _)
        (div_nonneg (mul_nonneg (by linarith) (by linarith [mul_nonneg heps0 heta0])) P.hmu_pos.le)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (lemma1_variance_bound P hb he2 heps0 heta0 hxtilde hxt_mem) hcoeff_nn)
  have hdiff_sq : P.localNorm xStar (xtilde - xt) ^ 2 ≤
      (Real.exp 1 + 1) ^ 2 * P.localNorm xStar (xtilde - xStar) ^ 2 :=
    localNorm_xtilde_sub_sq_le_of_sq_le P hxt_hi
  have heps_eta_lt : eps0 * eta < 1 / (32 * Real.exp 2) := by
    have h1 : Real.exp 2 * eps0 < 1 / (8 * Real.sqrt alpha) := by
      have hlt := mul_lt_mul_of_pos_left heps (Real.exp_pos 2)
      refine hlt.trans_eq ?_
      have hs0 : Real.sqrt alpha ≠ 0 := (by positivity : 0 < Real.sqrt alpha).ne'
      field_simp
    have hlt_strict : Real.exp 2 * eps0 * eta < 1 / 32 ∨ eta = 0 := by
      rcases eq_or_lt_of_le heta0 with rfl | hη
      · exact Or.inr rfl
      · left
        have hmul := mul_lt_mul h1 heta1 hη (by positivity)
        have hs0 : Real.sqrt alpha ≠ 0 := (by positivity : 0 < Real.sqrt alpha).ne'
        have hs_sq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt (by linarith)
        have hdiv : (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha)) =
            1 / (32 * alpha) := by
          calc
            (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha))
                = 1 / (32 * (Real.sqrt alpha * Real.sqrt alpha)) := by field_simp; norm_num
            _ = 1 / (32 * alpha) := by rw [hs_sq]
        exact hmul.trans_le (hdiv ▸ one_div_le_one_div_of_le (by norm_num) (by linarith))
    rcases hlt_strict with hlt | rfl
    · exact (lt_div_iff₀ (mul_pos (by norm_num) (Real.exp_pos 2))).mpr (by linarith [hlt])
    · rw [mul_zero]; positivity
  have hce2_lt : (1 + eps0 * eta) * (1 + Real.exp 2 * eps0 * eta) * (Real.exp 1 + 1) ^ 2 ≤ 15 := by
    have he1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he1_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have he2_gt : 7.389 < Real.exp 2 := by
      have : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
      nlinarith
    have heps_eta1 : eps0 * eta < 1 / (32 * 7.389) :=
      heps_eta_lt.trans (div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith))
    have heps_eta2 : Real.exp 2 * eps0 * eta < 1 / 32 := by
      linarith [(lt_div_iff₀ (mul_pos (by norm_num) (Real.exp_pos 2))).mp heps_eta_lt]
    have h1 : 1 + eps0 * eta < 237 / 236 := by linarith
    have h2 : 1 + Real.exp 2 * eps0 * eta < 33 / 32 := by linarith
    have h3 : (Real.exp 1 + 1) ^ 2 < 3.7182818286 ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith [Real.exp_pos 1]) (by norm_num)
    have heps_eta_nn : 0 ≤ eps0 * eta := mul_nonneg heps0 heta0
    have hnn1 : 0 ≤ 1 + eps0 * eta := by positivity
    have hnn2 : 0 ≤ 1 + Real.exp 2 * eps0 * eta := by positivity
    have hp := mul_le_mul (mul_le_mul h1.le h2.le hnn2 (by norm_num)) h3.le (sq_nonneg _)
      (by norm_num)
    exact hp.trans (by norm_num)
  have h15 : ∫ β0 : Batch n b, P.localNorm xStar (noise β0) ^ 2 ∂(uniformBatch n b) ≤
      15 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 := by
    have hcoeff_eq :
        eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) *
            ((1 + Real.exp 2 * eps0 * eta) * (P.lam / (b : ℝ))) * (Real.exp 1 + 1) ^ 2 =
          ((1 + eps0 * eta) * (1 + Real.exp 2 * eps0 * eta) * (Real.exp 1 + 1) ^ 2) *
            (eta ^ 2 * (alpha * P.kappa / (b : ℝ))) := by
      rw [FiniteSumProblem.kappa_def]
      ring
    have heps_eta_nn : 0 ≤ eps0 * eta := mul_nonneg heps0 heta0
    calc
      ∫ β0 : Batch n b, P.localNorm xStar (noise β0) ^ 2 ∂(uniformBatch n b)
          ≤ eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) *
              ((1 + Real.exp 2 * eps0 * eta) * (P.lam / (b : ℝ)) *
                P.localNorm xStar (xtilde - xt) ^ 2) := hnoise_int
      _ ≤ eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) *
            ((1 + Real.exp 2 * eps0 * eta) * (P.lam / (b : ℝ)) *
              ((Real.exp 1 + 1) ^ 2 * P.localNorm xStar (xtilde - xStar) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdiff_sq
                (mul_nonneg (by positivity) (div_nonneg P.lam_pos.le hb_pos.le)))
              (mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) P.hmu_pos.le))
      _ = ((1 + eps0 * eta) * (1 + Real.exp 2 * eps0 * eta) * (Real.exp 1 + 1) ^ 2) *
            (eta ^ 2 * (alpha * P.kappa / (b : ℝ))) *
            P.localNorm xStar (xtilde - xStar) ^ 2 := by
            rw [← hcoeff_eq]; ring
      _ ≤ 15 * (eta ^ 2 * (alpha * P.kappa / (b : ℝ))) *
            P.localNorm xStar (xtilde - xStar) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hce2_lt
                (mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (by linarith) P.kappa_pos.le)
                  hb_pos.le)))
              (sq_nonneg _)
      _ = 15 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 := by
            ring
  have hbv := (lemma6_bounded_variation P hxStar hb hH heps0 heps heta0 heta1 hγ hxtilde
    hxt_hi hxt_lo).2
  have hbv_sq : P.localNorm xStar (xtilde - xStar) ^ 2 ≤
      4 * ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) * E_step ^ 2 := by
    have h1 := pow_le_pow_left₀ (Optimization.hessianLocalNorm_nonneg _ _ _) hbv 2
    have hden : 0 ≤ P.kappa * alpha ^ 2 * gamma :=
      mul_nonneg (mul_nonneg P.kappa_pos.le (sq_nonneg alpha)) hγ.le
    refine h1.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg P.n_pos.le hden)]
    ring
  have h60_eq : 15 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) *
        (4 * ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))) =
      60 * eta * (beta / (gamma * Real.sqrt alpha)) := by
    rw [hη_eq]
    have hb0 : (b : ℝ) ≠ 0 := hb_pos.ne'
    have hn0 : (n : ℝ) ≠ 0 := P.n_pos.ne'
    have hκ0 : P.kappa ≠ 0 := P.kappa_pos.ne'
    have hα0 : alpha ≠ 0 := by linarith
    have hs0 : Real.sqrt alpha ≠ 0 := (by positivity : 0 < Real.sqrt alpha).ne'
    have hγ0 : gamma ≠ 0 := hγ.ne'
    have hsq : Real.sqrt alpha ^ 2 = alpha := Real.sq_sqrt (by linarith)
    rw [div_pow, mul_pow, mul_pow, hsq]
    field_simp
    ring
  calc
    ∫ β0 : Batch n b,
        (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) - E_step) ^ 2
          ∂(uniformBatch n b)
        = P.localNorm xStar a ^ 2 +
            ∫ β0 : Batch n b, P.localNorm xStar (noise β0) ^ 2 ∂(uniformBatch n b) -
            E_step ^ 2 := by
          rw [hvar_eq, hsq_eq]
    _ ≤ ∫ β0 : Batch n b, P.localNorm xStar (noise β0) ^ 2 ∂(uniformBatch n b) := by
          linarith [ha_le_E]
    _ ≤ 15 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 := h15
    _ ≤ 15 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) *
          (4 * ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) * E_step ^ 2) := by
          gcongr
          exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (div_nonneg (mul_nonneg (by linarith) P.kappa_pos.le) hb_pos.le)
    _ = 60 * eta * (beta / (gamma * Real.sqrt alpha)) * E_step ^ 2 := by
          calc
            15 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) *
                  (4 * ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) * E_step ^ 2)
                = (15 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) *
                    (4 * ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)))) * E_step ^ 2 := by ring
            _ = 60 * eta * (beta / (gamma * Real.sqrt alpha)) * E_step ^ 2 := by rw [h60_eq]

/-- Conditional variance bound
$\mathbb{E}_t[(\|\Delta_{t+1}\|_H - \mathbb{E}_t\|\Delta_{t+1}\|_H)^2] \le
80 \eta \frac{\beta}{\gamma \sqrt{\alpha}} (\mathbb{E}_t\|\Delta_{t+1}\|_H)^2$
inside the active region (including the degenerate case $\tilde{x} = x^*$ or $\beta = 0$). -/
theorem lemma7_quadratic_bound (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b : ℕ} (hb : 0 < b) {alpha beta gamma eps0 eta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hγ : 0 < gamma)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt_hi : P.localNorm xStar (xt - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2)
    (hxt_lo : (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
      P.localNorm xStar (xt - xStar) ^ 2) :
    let E_step := ∫ β0 : Batch n b,
      P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) ∂(uniformBatch n b)
    ∫ β0 : Batch n b,
        (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) - E_step) ^ 2
          ∂(uniformBatch n b) ≤
      80 * eta * (beta / (gamma * Real.sqrt alpha)) * E_step ^ 2 := by
  intro E_step
  have h60 := lemma7_quadratic_bound_sixty P hxStar hb hH heps0 heps heta0 heta1 hη_eq hγ
    hxtilde hxt_hi hxt_lo
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsα_pos : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr (by linarith [hH.1])
  have hbeta_nn : 0 ≤ beta := by
    have hnum_nn : 0 ≤ (b : ℝ) * Real.sqrt alpha * beta := by
      have hmul := mul_nonneg heta0 P.n_pos.le
      rwa [hη_eq, div_mul_cancel₀ _ P.n_pos.ne'] at hmul
    exact nonneg_of_mul_nonneg_right hnum_nn (mul_pos hb_pos hsα_pos)
  have hterm_nn : 0 ≤ eta * (beta / (gamma * Real.sqrt alpha)) * E_step ^ 2 := by positivity
  linarith [h60, hterm_nn]

/-- Strict conditional variance bound
$\mathbb{E}_t[(\|\Delta_{t+1}\|_H - \mathbb{E}_t\|\Delta_{t+1}\|_H)^2] <
80 \eta \frac{\beta}{\gamma \sqrt{\alpha}} (\mathbb{E}_t\|\Delta_{t+1}\|_H)^2$
inside the active region whenever $\tilde{x} \ne x^*$ and $\beta > 0$. -/
theorem lemma7_quadratic_bound_strict (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    (hx_ne : xtilde ≠ xStar)
    {b : ℕ} (hb : 0 < b) {alpha beta gamma eps0 eta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma)
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt_hi : P.localNorm xStar (xt - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2)
    (hxt_lo : (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
      P.localNorm xStar (xt - xStar) ^ 2) :
    let E_step := ∫ β0 : Batch n b,
      P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) ∂(uniformBatch n b)
    ∫ β0 : Batch n b,
        (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) - E_step) ^ 2
          ∂(uniformBatch n b) <
      80 * eta * (beta / (gamma * Real.sqrt alpha)) * E_step ^ 2 := by
  intro E_step
  have h60 := lemma7_quadratic_bound_sixty P hxStar hb hH heps0 heps heta0 heta1 hη_eq hγ
    hxtilde hxt_hi hxt_lo
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hsα_pos : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr (by linarith [hH.1])
  have hn_pos : (0 : ℝ) < (n : ℝ) := P.n_pos
  have heta_pos : 0 < eta := by rw [hη_eq]; positivity
  have hΔtilde_pos : 0 < P.localNorm xStar (xtilde - xStar) := by
    by_contra h
    have h0 : P.localNorm xStar (xtilde - xStar) = 0 :=
      le_antisymm (not_lt.mp h) (Optimization.hessianLocalNorm_nonneg _ _ _)
    exact hx_ne (sub_eq_zero.mp ((Optimization.hessianLocalNorm_eq_zero_iff
      (P.posDef_hess xStar) _).mp h0))
  have hbv := (lemma6_bounded_variation P hxStar hb hH heps0 heps heta0 heta1 hγ hxtilde
    hxt_hi hxt_lo).2
  have hω_pos : 0 < 2 * Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma)) := by
    have hκ_pos : 0 < P.kappa := P.kappa_pos
    have hα_pos : 0 < alpha := by linarith [hH.1]
    positivity
  have hE_pos : 0 < E_step := by
    by_contra h
    have hE_le : E_step ≤ 0 := not_lt.mp h
    linarith [mul_nonpos_of_nonneg_of_nonpos hω_pos.le hE_le, hΔtilde_pos, hbv]
  have hterm_pos : 0 < eta * (beta / (gamma * Real.sqrt alpha)) * E_step ^ 2 := by positivity
  linarith [h60, hterm_pos]

private lemma lemma9_var_step_le {A Δtilde eta alpha kappa b ω_bv M L E_step : ℝ}
    (hA : A ≤ 4 * eta * Real.sqrt (alpha * kappa / b) * Δtilde)
    (hbv : Δtilde ≤ 2 * ω_bv * E_step)
    (hM : Real.sqrt (kappa / b) ≤ M)
    (hα : 0 ≤ alpha) (heta : 0 ≤ eta) (hω : 0 ≤ ω_bv) (hE : 0 ≤ E_step)
    (hL : 1 ≤ L) (hM_nn : 0 ≤ M) :
    A ≤ 8 * eta * ω_bv * Real.sqrt alpha * M * L * E_step := by
  have hsq_split : Real.sqrt (alpha * kappa / b) = Real.sqrt alpha * Real.sqrt (kappa / b) := by
    rw [mul_div_assoc, Real.sqrt_mul hα]
  have h4eta_nn : 0 ≤ 4 * eta * Real.sqrt (alpha * kappa / b) :=
    mul_nonneg (mul_nonneg (by norm_num) heta) (Real.sqrt_nonneg _)
  have h1 := hA.trans (mul_le_mul_of_nonneg_left hbv h4eta_nn)
  rw [hsq_split] at h1
  have hleft : 4 * eta * (Real.sqrt alpha * Real.sqrt (kappa / b)) ≤
      4 * eta * (Real.sqrt alpha * M) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg alpha))
      (mul_nonneg (by norm_num) heta)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hleft
    (mul_nonneg (mul_nonneg (by norm_num) hω) hE))
  have h3 : 8 * eta * ω_bv * Real.sqrt alpha * M * E_step ≤
      8 * eta * ω_bv * Real.sqrt alpha * M * L * E_step := by
    have hnn : 0 ≤ 8 * eta * ω_bv * Real.sqrt alpha * M * E_step :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) heta) hω)
        (Real.sqrt_nonneg alpha)) hM_nn) hE
    have hmul := mul_le_mul_of_nonneg_left hL hnn
    calc
      8 * eta * ω_bv * Real.sqrt alpha * M * E_step
          = (8 * eta * ω_bv * Real.sqrt alpha * M * E_step) * 1 := by ring
      _ ≤ (8 * eta * ω_bv * Real.sqrt alpha * M * E_step) * L := hmul
      _ = 8 * eta * ω_bv * Real.sqrt alpha * M * L * E_step := by ring
  calc
    A ≤ 4 * eta * (Real.sqrt alpha * M) * (2 * ω_bv * E_step) := h2
    _ = 8 * eta * ω_bv * Real.sqrt alpha * M * E_step := by ring
    _ ≤ 8 * eta * ω_bv * Real.sqrt alpha * M * L * E_step := h3

private lemma lemma9_s_le_one (P : FiniteSumProblem ι n) {b : ℕ} (hb : 0 < b)
    {alpha beta gamma eta delta : ℝ} (hα : 1 ≤ alpha) (heta0 : 0 ≤ eta)
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hn_cond : (96 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 2 *
      P.kappa / gamma < (n : ℝ))
    (hb_cond : (b : ℝ) < gamma * (n : ℝ) /
      ((96 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 2)) :
    let ω_bv := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
    let L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
    let s := 96 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L
    0 ≤ s ∧ s ≤ 1 := by
  intro ω_bv L s
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hL_pos : 0 < L := by linarith
  have hM_nn : 0 ≤ noiseParamM P b := by
    have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
    dsimp [noiseParamM]
    split_ifs <;> positivity
  have hs_nn : 0 ≤ s := by dsimp [s, ω_bv]; positivity
  have hM_sq_bound : s ^ 2 ≤ 1 := by
    have hκ_pos : 0 < P.kappa := P.kappa_pos
    have hcoeff_pos : 0 < P.kappa * alpha ^ 2 * gamma := by positivity
    have hsq : Real.sqrt alpha ^ 2 = alpha := Real.sq_sqrt (by linarith)
    have hsq_eq : s ^ 2 =
        (96 * beta * L) ^ 2 *
          (((b : ℝ) ^ 2 * noiseParamM P b ^ 2) / (P.kappa * (n : ℝ) * gamma)) := by
      dsimp [s, ω_bv]
      rw [hη_eq]
      simp only [mul_pow, div_pow, Real.sq_sqrt (div_nonneg P.n_pos.le hcoeff_pos.le), hsq]
      have hn0 : (n : ℝ) ≠ 0 := P.n_pos.ne'
      have hα0 : alpha ≠ 0 := by linarith
      have hκ0 : P.kappa ≠ 0 := hκ_pos.ne'
      have hγ0 : gamma ≠ 0 := hγ.ne'
      field_simp
    rw [hsq_eq]
    by_cases hcase : (b : ℝ) < (8 / 9 : ℝ) * P.kappa
    · have hM : noiseParamM P b = P.kappa / (b : ℝ) := by dsimp [noiseParamM]; simp [hcase]
      rw [hM, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hb_pos.ne')]
      have h1 : (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa < gamma * (n : ℝ) := by
        dsimp [L]; linarith [(div_lt_iff₀ hγ).mp hn_cond]
      rw [show (96 * beta * L) ^ 2 * (P.kappa ^ 2 / (P.kappa * (n : ℝ) * gamma)) =
          ((96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa) / (gamma * (n : ℝ)) by
            have hκ0 : P.kappa ≠ 0 := hκ_pos.ne'; field_simp]
      exact (div_le_one (mul_pos hγ P.n_pos)).mpr h1.le
    · have hM : noiseParamM P b = Real.sqrt (P.kappa / (b : ℝ)) := by
        dsimp [noiseParamM]; simp [hcase]
      rw [hM, Real.sq_sqrt (div_nonneg hκ_pos.le hb_pos.le)]
      have h1 : (b : ℝ) * ((96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2) < gamma * (n : ℝ) := by
        dsimp [L]
        have hpos : 0 < (96 : ℝ) ^ 2 * beta ^ 2 *
            (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 2 := by positivity
        linarith [(lt_div_iff₀ hpos).mp hb_cond]
      rw [show (96 * beta * L) ^ 2 *
            ((b : ℝ) ^ 2 * (P.kappa / (b : ℝ)) / (P.kappa * (n : ℝ) * gamma)) =
          ((b : ℝ) * ((96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2)) / (gamma * (n : ℝ)) by
            have hκ0 : P.kappa ≠ 0 := hκ_pos.ne'
            have hb0 : (b : ℝ) ≠ 0 := hb_pos.ne'
            field_simp]
      exact (div_le_one (mul_pos hγ P.n_pos)).mpr h1.le
  refine ⟨hs_nn, ?_⟩
  rw [← Real.sqrt_sq hs_nn]
  exact Real.sqrt_le_one.mpr hM_sq_bound

private lemma lemma9_eps_eta_bounds {alpha eps0 eta : ℝ} (hα : 1 ≤ alpha)
    (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha)) :
    Real.exp 2 * eps0 * eta < 1 / 32 ∧ 1 + eps0 * eta < 237 / 236 := by
  have h1 : Real.exp 2 * eps0 < 1 / (8 * Real.sqrt alpha) := by
    have hlt := mul_lt_mul_of_pos_left heps (Real.exp_pos 2)
    refine hlt.trans_eq ?_
    have hs0 : Real.sqrt alpha ≠ 0 := (by positivity : 0 < Real.sqrt alpha).ne'
    field_simp
  have hlt32 : Real.exp 2 * eps0 * eta < 1 / 32 := by
    rcases eq_or_lt_of_le heta0 with rfl | hη
    · rw [mul_zero]; norm_num
    · have hmul := mul_lt_mul h1 heta1 hη (by positivity)
      have hs_sq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt (by linarith)
      have hdiv : (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha)) = 1 / (32 * alpha) := by
        have hs0 : Real.sqrt alpha ≠ 0 := (by positivity : 0 < Real.sqrt alpha).ne'
        calc
          (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha))
              = 1 / (32 * (Real.sqrt alpha * Real.sqrt alpha)) := by field_simp; norm_num
          _ = 1 / (32 * alpha) := by rw [hs_sq]
      exact hmul.trans_le (hdiv ▸ one_div_le_one_div_of_le (by norm_num) (by linarith))
  have heps_eta_lt : eps0 * eta < 1 / (32 * Real.exp 2) :=
    (lt_div_iff₀ (mul_pos (by norm_num) (Real.exp_pos 2))).mpr (by linarith [hlt32])
  have he1_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have he2_gt : 7.389 < Real.exp 2 := by
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    nlinarith
  have heps_eta1 : eps0 * eta < 1 / (32 * 7.389) :=
    heps_eta_lt.trans (div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith))
  exact ⟨hlt32, by linarith⟩

/-- Deterministic bound on the preconditioned SVRG gradient noise step
`η ‖Ĥ⁻¹ (g_t - \bar{g}_t)‖_H` when the gradient noise satisfies `lma3Bound`. -/
lemma lemma8_noise_step_20 (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι} {b : ℕ} (hb : 0 < b)
    {alpha eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ} (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt_hi : P.localNorm xStar (xt - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2)
    {β : Batch n b}
    (hnoise_β : ‖P.grad xt - svrgGrad P β xtilde xt‖ ≤ lma3Bound P b delta xStar xtilde xt) :
    eta * P.localNorm xStar
        (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp)) ≤
      20 * eta * Real.sqrt alpha * noiseParamM P b * Real.log ((n : ℝ) / ((b : ℝ) * delta)) *
        P.localNorm xStar (xtilde - xStar) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hα : 1 ≤ alpha := hH.1
  set L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
  have hL_pos : 0 < L := by linarith
  have he1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1eps_lt : 1 + eps0 * eta < 237 / 236 :=
    (lemma9_eps_eta_bounds hα heps heta0 heta1).2
  have hdiff_tri : P.localNorm xStar (xt - xtilde) ≤
      (Real.exp 1 + 1) * P.localNorm xStar (xtilde - xStar) :=
    localNorm_sub_xtilde_le_of_sq_le P hxt_hi
  have hnoise_norm_H :
      P.localNorm xStar (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp)) ≤
        Real.sqrt (alpha * (1 + eps0 * eta) / P.mu) * ‖P.grad xt - svrgGrad P β xtilde xt‖ := by
    have hsq := localNorm_invHhat_sq_le P hH (mul_nonneg heps0 heta0) hxtilde
      (P.grad xt - svrgGrad P β xtilde xt)
    have h1 : (alpha * (1 + eps0 * eta) / P.mu) * ‖P.grad xt - svrgGrad P β xtilde xt‖ ^ 2 =
        (Real.sqrt (alpha * (1 + eps0 * eta) / P.mu) *
          ‖P.grad xt - svrgGrad P β xtilde xt‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith)
        (by linarith [mul_nonneg heps0 heta0])) P.hmu_pos.le)]
    rw [h1] at hsq
    exact (sq_le_sq₀ (Optimization.hessianLocalNorm_nonneg _ _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  have hnoise_sqrt_le : Real.sqrt (alpha * (1 + eps0 * eta) / P.mu) ≤
      (1 + eps0 * eta) * Real.sqrt alpha / Real.sqrt P.mu := by
    have heps_eta_nn : 0 ≤ eps0 * eta := mul_nonneg heps0 heta0
    rw [mul_comm alpha, Real.sqrt_div (by positivity), Real.sqrt_mul (by linarith)]
    have hsq_le : Real.sqrt (1 + eps0 * eta) ≤ 1 + eps0 * eta := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    gcongr
  have h0 := mul_le_mul_of_nonneg_left
    (hnoise_norm_H.trans (mul_le_mul_of_nonneg_right hnoise_sqrt_le (norm_nonneg _))) heta0
  have h1 := h0.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hnoise_β (by positivity)) heta0)
  by_cases hcase : (b : ℝ) < (8 / 9 : ℝ) * P.kappa
  · have hM : noiseParamM P b = P.kappa / (b : ℝ) := by dsimp [noiseParamM]; simp [hcase]
    have hbnd : lma3Bound P b delta xStar xtilde xt =
        (16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))) * L *
          P.localNorm xStar (xt - xtilde) := by dsimp [lma3Bound, L]; simp [hcase]
    rw [hbnd] at h1
    have hκ_eq : Real.sqrt (P.kappa * P.lam) / Real.sqrt P.mu = P.kappa := by
      rw [FiniteSumProblem.kappa_def]
      have : P.lam / P.mu * P.lam = (P.lam / Real.sqrt P.mu) ^ 2 * 1 := by
        rw [div_pow, Real.sq_sqrt P.hmu_pos.le]; ring
      rw [this, mul_one, Real.sqrt_sq (div_nonneg P.lam_pos.le (Real.sqrt_nonneg _)),
        div_div, Real.mul_self_sqrt P.hmu_pos.le]
    have hnum : (16 / 3 : ℝ) * (1 + eps0 * eta) * (Real.exp 1 + 1) ≤ 20 := by
      have hp : (16 / 3 : ℝ) * (1 + eps0 * eta) * (Real.exp 1 + 1) ≤
          (16 / 3 : ℝ) * (237 / 236) * 3.7182818286 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1eps_lt.le (by norm_num))
          (by linarith) (by positivity) (by positivity)
      exact hp.trans (by norm_num)
    refine h1.trans ?_
    rw [hM]
    have heps_eta_nn : 0 ≤ eps0 * eta := mul_nonneg heps0 heta0
    have htail_nn : 0 ≤ eta * Real.sqrt alpha * (P.kappa / (b : ℝ)) * L *
        P.localNorm xStar (xtilde - xStar) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg heta0 (Real.sqrt_nonneg alpha))
        (div_nonneg P.kappa_pos.le hb_pos.le)) hL_pos.le)
        (Optimization.hessianLocalNorm_nonneg _ _ _)
    calc
      eta * ((1 + eps0 * eta) * Real.sqrt alpha / Real.sqrt P.mu *
          ((16 * Real.sqrt (P.kappa * P.lam) / (3 * (b : ℝ))) * L *
            P.localNorm xStar (xt - xtilde)))
          = ((16 / 3 : ℝ) * (1 + eps0 * eta)) * eta * Real.sqrt alpha *
              (Real.sqrt (P.kappa * P.lam) / Real.sqrt P.mu / (b : ℝ)) * L *
              P.localNorm xStar (xt - xtilde) := by ring
      _ = ((16 / 3 : ℝ) * (1 + eps0 * eta)) * eta * Real.sqrt alpha * (P.kappa / (b : ℝ)) *
            L * P.localNorm xStar (xt - xtilde) := by rw [hκ_eq]
      _ ≤ ((16 / 3 : ℝ) * (1 + eps0 * eta)) * eta * Real.sqrt alpha * (P.kappa / (b : ℝ)) *
            L * ((Real.exp 1 + 1) * P.localNorm xStar (xtilde - xStar)) :=
          mul_le_mul_of_nonneg_left hdiff_tri
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (mul_nonneg (by norm_num) (by linarith)) heta0) (Real.sqrt_nonneg alpha))
              (div_nonneg P.kappa_pos.le hb_pos.le)) hL_pos.le)
      _ = ((16 / 3 : ℝ) * (1 + eps0 * eta) * (Real.exp 1 + 1)) *
            (eta * Real.sqrt alpha * (P.kappa / (b : ℝ)) * L *
              P.localNorm xStar (xtilde - xStar)) := by ring
      _ ≤ 20 * (eta * Real.sqrt alpha * (P.kappa / (b : ℝ)) * L *
            P.localNorm xStar (xtilde - xStar)) := mul_le_mul_of_nonneg_right hnum htail_nn
      _ = 20 * eta * Real.sqrt alpha * (P.kappa / (b : ℝ)) * L *
            P.localNorm xStar (xtilde - xStar) := by ring
  · have hM : noiseParamM P b = Real.sqrt (P.kappa / (b : ℝ)) := by
      dsimp [noiseParamM]; simp [hcase]
    have hbnd : lma3Bound P b delta xStar xtilde xt =
        4 * Real.sqrt (P.lam / (b : ℝ)) * L * P.localNorm xStar (xt - xtilde) := by
      dsimp [lma3Bound, L]; simp [hcase]
    rw [hbnd] at h1
    have hκ_eq :
        Real.sqrt (P.lam / (b : ℝ)) / Real.sqrt P.mu = Real.sqrt (P.kappa / (b : ℝ)) := by
      rw [FiniteSumProblem.kappa_def,
        ← Real.sqrt_div (div_nonneg P.lam_pos.le hb_pos.le) P.mu,
        div_div, mul_comm (b : ℝ), ← div_div]
    have hnum : 4 * (1 + eps0 * eta) * (Real.exp 1 + 1) ≤ 20 := by
      have hp : 4 * (1 + eps0 * eta) * (Real.exp 1 + 1) ≤ 4 * (237 / 236) * 3.7182818286 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1eps_lt.le (by norm_num))
          (by linarith) (by positivity) (by positivity)
      exact hp.trans (by norm_num)
    refine h1.trans ?_
    rw [hM]
    have heps_eta_nn : 0 ≤ eps0 * eta := mul_nonneg heps0 heta0
    have htail_nn : 0 ≤ eta * Real.sqrt alpha * Real.sqrt (P.kappa / (b : ℝ)) * L *
        P.localNorm xStar (xtilde - xStar) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg heta0 (Real.sqrt_nonneg alpha))
        (Real.sqrt_nonneg _)) hL_pos.le) (Optimization.hessianLocalNorm_nonneg _ _ _)
    calc
      eta * ((1 + eps0 * eta) * Real.sqrt alpha / Real.sqrt P.mu *
          (4 * Real.sqrt (P.lam / (b : ℝ)) * L * P.localNorm xStar (xt - xtilde)))
          = (4 * (1 + eps0 * eta)) * eta * Real.sqrt alpha *
              (Real.sqrt (P.lam / (b : ℝ)) / Real.sqrt P.mu) * L *
              P.localNorm xStar (xt - xtilde) := by ring
      _ = (4 * (1 + eps0 * eta)) * eta * Real.sqrt alpha * Real.sqrt (P.kappa / (b : ℝ)) *
            L * P.localNorm xStar (xt - xtilde) := by rw [hκ_eq]
      _ ≤ (4 * (1 + eps0 * eta)) * eta * Real.sqrt alpha * Real.sqrt (P.kappa / (b : ℝ)) *
            L * ((Real.exp 1 + 1) * P.localNorm xStar (xtilde - xStar)) :=
          mul_le_mul_of_nonneg_left hdiff_tri
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
              (mul_nonneg (by norm_num) (by linarith)) heta0) (Real.sqrt_nonneg alpha))
              (Real.sqrt_nonneg _)) hL_pos.le)
      _ = (4 * (1 + eps0 * eta) * (Real.exp 1 + 1)) *
            (eta * Real.sqrt alpha * Real.sqrt (P.kappa / (b : ℝ)) * L *
              P.localNorm xStar (xtilde - xStar)) := by ring
      _ ≤ 20 * (eta * Real.sqrt alpha * Real.sqrt (P.kappa / (b : ℝ)) * L *
            P.localNorm xStar (xtilde - xStar)) := mul_le_mul_of_nonneg_right hnum htail_nn
      _ = 20 * eta * Real.sqrt alpha * Real.sqrt (P.kappa / (b : ℝ)) * L *
            P.localNorm xStar (xtilde - xStar) := by ring

private lemma lemma9_var_part_le (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι} {b : ℕ} (hb : 0 < b)
    {alpha eps0 eta : ℝ} {Hhat : Matrix ι ι ℝ} (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt_hi : P.localNorm xStar (xt - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2) :
    eta * ∫ β0 : Batch n b, P.localNorm xStar
        (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp))
        ∂(uniformBatch n b) ≤
      4 * eta * Real.sqrt (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hα : 1 ≤ alpha := hH.1
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hxt_mem : xt ∈ localNeighborhood P xStar (Real.exp 2 * eps0 * eta) :=
    mem_localNeighborhood_exp_two_of_sq_le P heps0 heta0 hxtilde hxt_hi
  have hj := sq_integral_le_integral_sq_uniformBatch (fun β0 : Batch n b ↦
    P.localNorm xStar (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp)))
  have hpt : ∀ β0 : Batch n b, P.localNorm xStar
        (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp)) ^ 2 ≤
      (alpha * (1 + eps0 * eta) / P.mu) * ‖svrgGrad P β0 xtilde xt - P.grad xt‖ ^ 2 := fun β0 ↦ by
    rw [norm_sub_rev (svrgGrad P β0 xtilde xt) (P.grad xt)]
    exact localNorm_invHhat_sq_le P hH (mul_nonneg heps0 heta0) hxtilde _
  have hint_sq : ∫ β0 : Batch n b, P.localNorm xStar
        (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp)) ^ 2
        ∂(uniformBatch n b) ≤
      (alpha * (1 + eps0 * eta) / P.mu) *
        ((1 + Real.exp 2 * eps0 * eta) * (P.lam / (b : ℝ)) *
          P.localNorm xStar (xtilde - xt) ^ 2) := by
    have h1 := integral_mono (Integrable.of_finite (μ := uniformBatch n b))
      (Integrable.of_finite (μ := uniformBatch n b)) hpt
    rw [integral_const_mul] at h1
    have hcoeff_nn : 0 ≤ alpha * (1 + eps0 * eta) / P.mu :=
      div_nonneg (mul_nonneg (by linarith) (by linarith [mul_nonneg heps0 heta0])) P.hmu_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_left
      (lemma1_variance_bound P hb he2 heps0 heta0 hxtilde hxt_mem) hcoeff_nn)
  have hdiff_tri2 : P.localNorm xStar (xtilde - xt) ^ 2 ≤
      (Real.exp 1 + 1) ^ 2 * P.localNorm xStar (xtilde - xStar) ^ 2 :=
    localNorm_xtilde_sub_sq_le_of_sq_le P hxt_hi
  obtain ⟨hlt32, h1eps_lt⟩ := lemma9_eps_eta_bounds hα heps heta0 heta1
  have heps_eta_nn : 0 ≤ eps0 * eta := mul_nonneg heps0 heta0
  have hnn1 : 0 ≤ 1 + eps0 * eta := add_nonneg zero_le_one heps_eta_nn
  have hnn2 : 0 ≤ 1 + Real.exp 2 * eps0 * eta :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (Real.exp_pos 2).le heps0) heta0)
  have he1_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hnum4 : (1 + eps0 * eta) * (1 + Real.exp 2 * eps0 * eta) * (Real.exp 1 + 1) ^ 2 ≤ 16 := by
    have h2 : 1 + Real.exp 2 * eps0 * eta < 33 / 32 := by linarith
    have h3 : (Real.exp 1 + 1) ^ 2 < 3.7182818286 ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith [Real.exp_pos 1]) (by norm_num)
    have hp := mul_le_mul (mul_le_mul h1eps_lt.le h2.le hnn2 (by norm_num)) h3.le (sq_nonneg _)
      (by norm_num)
    exact hp.trans (by norm_num)
  have hcoeff_eq :
      (alpha * (1 + eps0 * eta) / P.mu) *
          ((1 + Real.exp 2 * eps0 * eta) * (P.lam / (b : ℝ))) * (Real.exp 1 + 1) ^ 2 =
        ((1 + eps0 * eta) * (1 + Real.exp 2 * eps0 * eta) * (Real.exp 1 + 1) ^ 2) *
          (alpha * P.kappa / (b : ℝ)) := by
    rw [FiniteSumProblem.kappa_def]; ring
  have hsq_bound :
      (∫ β0 : Batch n b, P.localNorm xStar
          (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp))
          ∂(uniformBatch n b)) ^ 2 ≤
        (4 * Real.sqrt (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar)) ^ 2 := by
    calc
      (∫ β0 : Batch n b, P.localNorm xStar
            (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp))
            ∂(uniformBatch n b)) ^ 2
          ≤ (alpha * (1 + eps0 * eta) / P.mu) *
              ((1 + Real.exp 2 * eps0 * eta) * (P.lam / (b : ℝ)) *
                P.localNorm xStar (xtilde - xt) ^ 2) := hj.trans hint_sq
      _ ≤ (alpha * (1 + eps0 * eta) / P.mu) *
            ((1 + Real.exp 2 * eps0 * eta) * (P.lam / (b : ℝ)) *
              ((Real.exp 1 + 1) ^ 2 * P.localNorm xStar (xtilde - xStar) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdiff_tri2
                (mul_nonneg hnn2 (div_nonneg P.lam_pos.le hb_pos.le)))
              (div_nonneg (mul_nonneg (by linarith) hnn1) P.hmu_pos.le)
      _ = ((1 + eps0 * eta) * (1 + Real.exp 2 * eps0 * eta) * (Real.exp 1 + 1) ^ 2) *
            (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 := by
            rw [← hcoeff_eq]; ring
      _ ≤ 16 * (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnum4
                (div_nonneg (mul_nonneg (by linarith) P.kappa_pos.le) hb_pos.le)) (sq_nonneg _)
      _ = (4 * Real.sqrt (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith)
              P.kappa_pos.le) hb_pos.le)]; ring
  have hint_nn : 0 ≤ ∫ β0 : Batch n b, P.localNorm xStar
      (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp))
      ∂(uniformBatch n b) := integral_nonneg fun _ ↦ Optimization.hessianLocalNorm_nonneg _ _ _
  have h4sq_nn : 0 ≤ 4 * Real.sqrt (alpha * P.kappa / (b : ℝ)) *
      P.localNorm xStar (xtilde - xStar) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (Optimization.hessianLocalNorm_nonneg _ _ _)
  exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hint_nn h4sq_nn).mp hsq_bound) heta0).trans_eq
    (by ring)

/-- Deterministic two-sided one-step ratio bound
`(1 + s)⁻¹ E_t‖Δ_{t+1}‖_H ≤ ‖Δ_{t+1}‖_H ≤ (1 + s) E_t‖Δ_{t+1}‖_H` with `0 ≤ s ≤ 1` whenever the
batch gradient error satisfies `‖g_t - \bar{g}_t‖ ≤ lma3Bound`. -/
theorem lemma8_high_prob_pointwise (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b : ℕ} (hb : 0 < b) {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hn_cond : (96 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 2 *
      P.kappa / gamma < (n : ℝ))
    (hb_cond : (b : ℝ) < gamma * (n : ℝ) /
      ((96 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 2))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt_hi : P.localNorm xStar (xt - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2)
    (hxt_lo : (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
      P.localNorm xStar (xt - xStar) ^ 2) :
    let ω_bv := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
    let L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
    let s := 96 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L
    let E_step := ∫ β0 : Batch n b,
      P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) ∂(uniformBatch n b)
    (0 ≤ s ∧ s ≤ 1) ∧
      ∀ β : Batch n b, ‖P.grad xt - svrgGrad P β xtilde xt‖ ≤ lma3Bound P b delta xStar xtilde xt →
        (1 + s)⁻¹ * E_step ≤ P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) ∧
          P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) ≤ (1 + s) * E_step := by
  intro ω_bv L s E_step
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hα : 1 ≤ alpha := hH.1
  have hL_pos : 0 < L := by linarith
  have hM_nn : 0 ≤ noiseParamM P b := by
    have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
    dsimp [noiseParamM]; split_ifs <;> positivity
  obtain ⟨hs_nn, hs_le1⟩ := lemma9_s_le_one P hb hα heta0 hη_eq hbeta hγ hlog hn_cond hb_cond
  refine ⟨⟨hs_nn, hs_le1⟩, ?_⟩
  intro β hnoise_β
  have hstep_noise_20 := lemma8_noise_step_20 P hb hH heps0 heps heta0 heta1 hlog hxtilde hxt_hi
    hnoise_β
  have hbv := (lemma6_bounded_variation P hxStar hb hH heps0 heps heta0 heta1 hγ hxtilde
    hxt_hi hxt_lo).2
  have hAN_le_E : P.localNorm xStar (approxNewtonStep P Hhat eta xt - xStar) ≤ E_step := by
    let Z : Batch n b → EuclideanSpace ℝ ι := fun β0 ↦ svrnStep P Hhat eta xtilde β0 xt - xStar
    have h := localNorm_integral_le P xStar Z
    rwa [integral_svrnStep_sub P hb Hhat eta xtilde xt xStar] at h
  have hsplit_β :
      svrnStep P Hhat eta xtilde β xt - xStar =
        (approxNewtonStep P Hhat eta xt - xStar) +
          eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp) := by
    ext i
    simp only [svrnStep_def, approxNewtonStep_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hvec : (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp) i =
        (Hhat⁻¹ *ᵥ (P.grad xt).ofLp) i - (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp) i := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub]; rfl
    rw [hvec]; ring
  have hsmul_noise :
      P.localNorm xStar
          (eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp)) =
        eta * P.localNorm xStar
          (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp)) := by
    rw [FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_smul, abs_of_nonneg heta0]
    rfl
  have hnoise_upper :
      eta * P.localNorm xStar
          (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp)) ≤
        40 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L * E_step := by
    have h1 := hstep_noise_20.trans (mul_le_mul_of_nonneg_left hbv
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) heta0)
        (Real.sqrt_nonneg alpha)) hM_nn) hL_pos.le))
    exact h1.trans_eq (by ring)
  have hE_nn : 0 ≤ E_step :=
    integral_nonneg fun _ ↦ Optimization.hessianLocalNorm_nonneg P.obj xStar _
  have hupper : P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) ≤ (1 + s) * E_step := by
    rw [hsplit_β]
    have htri := localNorm_triangle P xStar (approxNewtonStep P Hhat eta xt - xStar)
      (eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp))
    rw [hsmul_noise] at htri
    have h40_le : 40 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L ≤ s := by
      dsimp [s]
      have hnn : 0 ≤ eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg heta0 (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg alpha)) hM_nn) hL_pos.le
      linarith
    calc
      P.localNorm xStar (approxNewtonStep P Hhat eta xt - xStar +
          eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp))
          ≤ E_step + 40 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L * E_step := by
            linarith [htri, hAN_le_E, hnoise_upper]
      _ ≤ (1 + s) * E_step := by
            have hmul := mul_le_mul_of_nonneg_right h40_le hE_nn
            linarith
  have hlower_E : E_step ≤ P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) +
      48 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L * E_step := by
    have hpt_diff : ∀ β0 : Batch n b,
        P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) ≤
          P.localNorm xStar (approxNewtonStep P Hhat eta xt - xStar) +
            eta * P.localNorm xStar
              (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp)) := fun β0 ↦ by
      have hsp : svrnStep P Hhat eta xtilde β0 xt - xStar =
          (approxNewtonStep P Hhat eta xt - xStar) +
            eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp) := by
        ext i
        simp only [svrnStep_def, approxNewtonStep_def, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]
        have hvec : (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp) i =
            (Hhat⁻¹ *ᵥ (P.grad xt).ofLp) i - (Hhat⁻¹ *ᵥ (svrgGrad P β0 xtilde xt).ofLp) i := by
          rw [WithLp.ofLp_sub, Matrix.mulVec_sub]; rfl
        rw [hvec]; ring
      rw [hsp]
      have htri := localNorm_triangle P xStar (approxNewtonStep P Hhat eta xt - xStar)
        (eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp))
      simp_rw [FiniteSumProblem.localNorm_def] at htri ⊢
      rwa [Optimization.hessianLocalNorm_smul, abs_of_nonneg heta0] at htri
    have hint_diff : E_step ≤ P.localNorm xStar (approxNewtonStep P Hhat eta xt - xStar) +
        eta * ∫ β0 : Batch n b, P.localNorm xStar
          (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp))
          ∂(uniformBatch n b) := by
      have hmono := integral_mono (Integrable.of_finite (μ := uniformBatch n b))
        (Integrable.of_finite (μ := uniformBatch n b)) hpt_diff
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
        one_smul, integral_const_mul] at hmono
      exact hmono
    have hAN_sub : P.localNorm xStar (approxNewtonStep P Hhat eta xt - xStar) ≤
        P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) +
          eta * P.localNorm xStar
            (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp)) := by
      have hsp : approxNewtonStep P Hhat eta xt - xStar =
          (svrnStep P Hhat eta xtilde β xt - xStar) -
            eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp) := by
        rw [hsplit_β, add_sub_cancel_right]
      rw [hsp, sub_eq_add_neg]
      have htri := localNorm_triangle P xStar (svrnStep P Hhat eta xtilde β xt - xStar)
        (-(eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp)))
      simp_rw [FiniteSumProblem.localNorm_def] at htri ⊢
      rw [Optimization.hessianLocalNorm_neg, Optimization.hessianLocalNorm_smul,
        abs_of_nonneg heta0] at htri
      exact htri
    have hvar_part := lemma9_var_part_le P hb hH heps0 heps heta0 heta1 hxtilde hxt_hi
    have hsqrt_le_M : Real.sqrt (P.kappa / (b : ℝ)) ≤ noiseParamM P b := by
      dsimp [noiseParamM]
      split_ifs with hcase
      · have hbk : (b : ℝ) ≤ P.kappa := by linarith [P.kappa_pos]
        have h1 : (1 : ℝ) ≤ P.kappa / (b : ℝ) := (one_le_div hb_pos).mpr hbk
        have hnn : 0 ≤ P.kappa / (b : ℝ) := div_nonneg P.kappa_pos.le hb_pos.le
        have hsq : Real.sqrt (P.kappa / (b : ℝ)) ^ 2 ≤ (P.kappa / (b : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt hnn, sq]; exact le_mul_of_one_le_left hnn h1
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) hnn).mp hsq
      · exact le_rfl
    have hvar_final :
        eta * ∫ β0 : Batch n b, P.localNorm xStar
            (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β0 xtilde xt).ofLp))
            ∂(uniformBatch n b) ≤
          8 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L * E_step :=
      lemma9_var_step_le hvar_part hbv hsqrt_le_M (zero_le_one.trans hα) heta0
        (Real.sqrt_nonneg _) hE_nn (by linarith) hM_nn
    linarith [hint_diff, hAN_sub, hnoise_upper, hvar_final]
  refine ⟨?_, hupper⟩
  set u : ℝ := 48 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L
  have hs_eq : s = 2 * u := by dsimp [s, u]; ring
  have hu_nn : 0 ≤ u := by dsimp [u]; linarith [hs_nn, hs_eq]
  have hu_le : u ≤ 1 / 2 := by dsimp [u] at *; linarith [hs_le1, hs_eq]
  have h1u_pos : 0 < 1 - u := by linarith
  have hinv_le : (1 - u)⁻¹ ≤ 1 + s := by
    rw [hs_eq, inv_le_iff_one_le_mul₀ h1u_pos]
    nlinarith [sq_nonneg u]
  have hE_mul : (1 - u) * E_step ≤ P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) := by
    dsimp [u]; linarith [hlower_E]
  have hnorm_ge :
      E_step ≤ (1 + s) * P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) := by
    have h1 : E_step ≤ (1 - u)⁻¹ * P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) := by
      have hmul := mul_le_mul_of_nonneg_left hE_mul (inv_pos.mpr h1u_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ h1u_pos.ne', one_mul] at hmul
    exact h1.trans (mul_le_mul_of_nonneg_right hinv_le
      (Optimization.hessianLocalNorm_nonneg _ _ _))
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hnorm_ge

/-- High-probability one-step two-sided ratio bound over `uniformBatch n b`:
`(1 + s)⁻¹ E_t‖Δ_{t+1}‖_H ≤ ‖Δ_{t+1}‖_H ≤ (1 + s) E_t‖Δ_{t+1}‖_H` holds with probability at least
`1 - δ (b / n)^2` under the active-region hypotheses. -/
theorem lemma8_high_prob (P : FiniteSumProblem ι n)
    {xStar xtilde xt : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b : ℕ} (hb : 0 < b)
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma)
    (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hn_cond : (96 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 2 *
      P.kappa / gamma < (n : ℝ))
    (hb_cond : (b : ℝ) < gamma * (n : ℝ) /
      ((96 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 2))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt_hi : P.localNorm xStar (xt - xStar) ^ 2 ≤
      Real.exp 2 * P.localNorm xStar (xtilde - xStar) ^ 2)
    (hxt_lo : (P.kappa * alpha ^ 2 * gamma / (n : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 ≤
      P.localNorm xStar (xt - xStar) ^ 2) :
    let ω_bv := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
    let s := 96 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b *
      Real.log ((n : ℝ) / ((b : ℝ) * delta))
    let E_step := ∫ β0 : Batch n b,
      P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xt - xStar) ∂(uniformBatch n b)
    1 - delta * ((b : ℝ) / (n : ℝ)) ^ 2 ≤
      (uniformBatch n b).real {β : Batch n b |
        (1 + s)⁻¹ * E_step ≤ P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) ∧
          P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) ≤ (1 + s) * E_step} := by
  intro ω_bv s E_step
  have hxt_mem : xt ∈ localNeighborhood P xStar (Real.exp 2 * eps0 * eta) :=
    mem_localNeighborhood_exp_two_of_sq_le P heps0 heta0 hxtilde hxt_hi
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hlma3 := lemma3_grad_noise P hb hH.1 he2 heps0 heps heta0 heta1 hxtilde hxt_mem
    hδ0 hδ1 hlog
  have hpt := (lemma8_high_prob_pointwise P hxStar hb hH heps0 heps heta0 heta1 hη_eq hbeta hγ
    hlog hn_cond hb_cond hxtilde hxt_hi hxt_lo).2
  have hsub : {β : Batch n b | ‖P.grad xt - svrgGrad P β xtilde xt‖ ≤
        lma3Bound P b delta xStar xtilde xt} ⊆
      {β : Batch n b |
        (1 + s)⁻¹ * E_step ≤ P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) ∧
          P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) ≤ (1 + s) * E_step} :=
    fun β hβ ↦ hpt β hβ
  exact hlma3.trans (measureReal_mono hsub)

end SubmartingaleLemmas

end Papers.arxiv_2404_14758
