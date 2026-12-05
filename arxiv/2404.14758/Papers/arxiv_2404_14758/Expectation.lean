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

public import Papers.arxiv_2404_14758.Auxiliary

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import PaperLib.Probability.Concentration.VectorBernstein
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.ConditionalExpectation

/-!
# Local One-Step Expectation and Global Convergence (`arxiv-2404.14758`)

Formalizes the expectation results of `arXiv:2404.14758`:

1. `integral_svrgGrad`, `localNorm_invHhat_sq_le`, `condExp_innerIterate_step`, `theorem2_exp_step`,
   and `theorem2_exp_condExp` (`Theorem 2`, `\ref{Exp1}`): unbiasedness of the mini-batch SVRG
   gradient and one-inner-step expected contraction in $\|\cdot\|_H^2$ inside the repaired linear
   neighborhood `localNeighborhood`.
2. `theorem6_global_step`, `theorem6_global_convergence`, and `theorem6_global_convergence_strict`
   (`Theorem 6`, `\ref{global_convergence}`, repaired step-size upper bound): global expected
   linear convergence over one outer epoch under
   $\eta = \min\{\frac{1}{2 \kappa \sqrt{\alpha}}, \frac{b}{8 \kappa^3 \alpha^{3/2}}\}$ for any
   mini-batch size $1 \le b \le n$ without local neighborhood assumptions.
-/

@[expose] public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_14758

section ExpectationHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

private noncomputable def invHhatCLM (Hhat : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (Hhat⁻¹ *ᵥ v.ofLp)
      map_add' := fun u v ↦ by
        ext i
        simp [WithLp.ofLp_add, Matrix.mulVec_add]
      map_smul' := fun r v ↦ by
        ext i
        simp [WithLp.ofLp_smul, Matrix.mulVec_smul] }

/-- Unbiasedness of the SVRG variance-reduced mini-batch gradient over `uniformBatch n b`:
$\mathbb{E}[\bar{g}(x)] = \nabla f(x)$. -/
theorem integral_svrgGrad (P : FiniteSumProblem ι n) {b : ℕ} (hb : 0 < b)
    (xtilde xt : EuclideanSpace ℝ ι) :
    ∫ β : Batch n b, svrgGrad P β xtilde xt ∂(uniformBatch n b) = P.grad xt := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hrew : ∀ β : Batch n b, svrgGrad P β xtilde xt =
      (b : ℝ)⁻¹ • ∑ j : Fin b,
        (gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde) + P.grad xtilde := fun β ↦ by
    rw [svrgGrad_def, batchGrad_def, batchGrad_def, Finset.sum_sub_distrib, smul_sub]
  have hsum_int :
      ∫ β : Batch n b, ∑ j : Fin b, (gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde)
          ∂(uniformBatch n b) =
        ∑ j : Fin b, ∫ β : Batch n b, (gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde)
          ∂(uniformBatch n b) := by
    simp only [MeasureTheory.integral_fintype Integrable.of_finite, Finset.smul_sum]
    exact Finset.sum_comm
  simp_rw [hrew]
  rw [integral_add Integrable.of_finite (integrable_const (P.grad xtilde)),
    integral_const, probReal_univ, one_smul, integral_smul, hsum_int]
  have hcoord : ∀ j : Fin b,
      ∫ β : Batch n b, (gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde) ∂(uniformBatch n b) =
        P.grad xt - P.grad xtilde := fun j ↦ by
    rw [integral_uniformBatch_coord j
      (fun i ↦ gradient (P.ψ i) xt - gradient (P.ψ i) xtilde),
      Finset.sum_sub_distrib, smul_sub, ← P.grad_eq_avg xt, ← P.grad_eq_avg xtilde]
  simp_rw [hcoord, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul, sub_add_cancel]

/-- Matrix quadratic bound for $\hat{H}^{-1}$ in $\|\cdot\|_H$:
for $\tilde{x} \in \mathcal{U}_f'(r)$ ($r \ge 0$),
$\|\hat{H}^{-1} w\|_H^2 \le \frac{\alpha (1 + r)}{\mu} \|w\|^2$. -/
theorem localNorm_invHhat_sq_le (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} {alpha r : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat) (hr : 0 ≤ r)
    (hxtilde : xtilde ∈ localNeighborhood P xStar r) (w : EuclideanSpace ℝ ι) :
    P.localNorm xStar (WithLp.toLp 2 (Hhat⁻¹ *ᵥ w.ofLp)) ^ 2 ≤
      (alpha * (1 + r) / P.mu) * ‖w‖ ^ 2 := by
  have hα : 1 ≤ alpha := hH.1
  have hsα : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr (by linarith)
  set K : ℝ := Real.sqrt alpha * (1 + r)
  have hK_pos : 0 < K := mul_pos hsα (by linarith)
  set H := P.hess xStar
  have hH_pos : H.PosDef := P.posDef_hess xStar
  have hHhat_pos : Hhat.PosDef := isHessianApprox_posDef hH
  have hHhat_inv_symm : Hhat⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hHhat_pos.inv.isHermitian
  obtain ⟨hHhat_lo, _⟩ := isHessianApprox_sandwich_xStar hH hxtilde
  have hKH : H ≤ K • Hhat := by
    have h1 := smul_le_smul_of_nonneg_left hHhat_lo hK_pos.le
    rwa [smul_smul, mul_one_div_cancel hK_pos.ne', one_smul] at h1
  have hcong := Matrix.transpose_mul_mul_le_of_le hKH Hhat⁻¹
  have hunit : IsUnit Hhat.det := (Matrix.isUnit_iff_isUnit_det Hhat).mp hHhat_pos.isUnit
  have hmul_inv : Hhat⁻¹ * Hhat * Hhat⁻¹ = Hhat⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Hhat hunit, Matrix.mul_one]
  rw [hHhat_inv_symm.eq, Matrix.mul_smul, Matrix.smul_mul, hmul_inv] at hcong
  have hinv_hi := isHessianApprox_inv_le_sqrt_div_mu hH
  have hscale := smul_le_smul_of_nonneg_left hinv_hi hK_pos.le
  rw [smul_smul] at hscale
  have hKcoeff : K * (Real.sqrt alpha / P.mu) = alpha * (1 + r) / P.mu := by
    dsimp [K]
    have hsq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt (by linarith)
    calc
      Real.sqrt alpha * (1 + r) * (Real.sqrt alpha / P.mu)
          = (Real.sqrt alpha * Real.sqrt alpha) * (1 + r) / P.mu := by ring
      _ = alpha * (1 + r) / P.mu := by rw [hsq]
  rw [hKcoeff] at hscale
  have hloew : Hhat⁻¹ * H * Hhat⁻¹ ≤ (alpha * (1 + r) / P.mu) • (1 : Matrix ι ι ℝ) :=
    hcong.trans hscale
  have hquad := Matrix.dotProduct_mulVec_le_of_loewner hloew w.ofLp
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hquad
  have hw_sq : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hlhs_eq : P.localNorm xStar (WithLp.toLp 2 (Hhat⁻¹ *ᵥ w.ofLp)) ^ 2 =
      w.ofLp ⬝ᵥ ((Hhat⁻¹ * H * Hhat⁻¹) *ᵥ w.ofLp) := by
    rw [FiniteSumProblem.localNorm_def,
      Optimization.sq_hessianLocalNorm_of_posSemidef hH_pos.posSemidef, WithLp.ofLp_toLp,
      ← FiniteSumProblem.hess_def]
    have h1 : w.ofLp ⬝ᵥ ((Hhat⁻¹ * H * Hhat⁻¹) *ᵥ w.ofLp) =
        w.ofLp ⬝ᵥ ((Hhat⁻¹)ᵀ *ᵥ (H *ᵥ (Hhat⁻¹ *ᵥ w.ofLp))) := by
      rw [hHhat_inv_symm.eq, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec w.ofLp Hhat⁻¹ (H * Hhat⁻¹),
        ← Matrix.mulVec_mulVec w.ofLp H Hhat⁻¹]
    rw [h1, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  rw [← hlhs_eq, hw_sq] at hquad
  exact hquad

end ExpectationHelpers

section LocalExpectation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

private lemma local_contract_coeff_le {alpha eta b kappa : ℝ}
    (hα : 1 ≤ alpha) (hb_pos : 0 < b) (hκ_pos : 0 < kappa)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < b / (48 * alpha ^ ((3 : ℝ) / 2) * kappa)) :
    (1 - eta / (8 * Real.sqrt alpha)) ^ 2 + 3 * eta ^ 2 * (alpha * kappa / b) ≤
      1 - eta / (8 * Real.sqrt alpha) := by
  have hsα_pos : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr (by linarith)
  have hη2_1 : eta ^ 2 / (64 * alpha) ≤ eta / (16 * Real.sqrt alpha) := by
    have h1 : eta ≤ 1 / (4 * Real.sqrt alpha) := heta1.le
    have h2 : eta ^ 2 ≤ eta * (1 / (4 * Real.sqrt alpha)) := by nlinarith [heta0]
    have hsq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt (by linarith)
    have hdiv : eta ^ 2 / (64 * alpha) ≤ eta / (256 * alpha * Real.sqrt alpha) := by
      have hpos : (0 : ℝ) < 64 * alpha := by positivity
      refine (div_le_div_of_nonneg_right h2 hpos.le).trans_eq ?_
      have hα0 : alpha ≠ 0 := by linarith
      have hs0 : Real.sqrt alpha ≠ 0 := hsα_pos.ne'
      field_simp
      ring
    have hge : 16 * Real.sqrt alpha ≤ 256 * alpha * Real.sqrt alpha := by nlinarith
    exact hdiv.trans (div_le_div_of_nonneg_left heta0 (by positivity) hge)
  have hη2_2 : 3 * eta ^ 2 * (alpha * kappa / b) ≤ eta / (16 * Real.sqrt alpha) := by
    have hrpow : alpha ^ ((3 : ℝ) / 2) = alpha * Real.sqrt alpha := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hpos_den : 0 < 48 * (alpha * Real.sqrt alpha) * kappa :=
      mul_pos (mul_pos (by norm_num) (mul_pos (by linarith) hsα_pos)) hκ_pos
    have h2' : eta ≤ b / (48 * (alpha * Real.sqrt alpha) * kappa) := by
      simpa only [hrpow] using heta2.le
    have hb_le : eta * (48 * (alpha * Real.sqrt alpha) * kappa) ≤ b :=
      (le_div_iff₀ hpos_den).mp h2'
    have hmul_num : 3 * eta * (alpha * kappa) * (16 * Real.sqrt alpha) ≤ b := by linarith
    have hmul : 3 * eta * (alpha * kappa / b) ≤ 1 / (16 * Real.sqrt alpha) := by
      rw [mul_div_assoc', div_le_div_iff₀ hb_pos (mul_pos (by norm_num) hsα_pos)]
      simpa only [one_mul] using hmul_num
    have hmul2 := mul_le_mul_of_nonneg_left hmul heta0
    refine (le_of_eq (by ring)).trans (hmul2.trans_eq (by ring))
  have hexp_sq : (1 - eta / (8 * Real.sqrt alpha)) ^ 2 =
      1 - eta / (4 * Real.sqrt alpha) + eta ^ 2 / (64 * alpha) := by
    have hs0 : Real.sqrt alpha ≠ 0 := hsα_pos.ne'
    have hsq : Real.sqrt alpha ^ 2 = alpha := Real.sq_sqrt (by linarith)
    have h1 : (1 - eta / (8 * Real.sqrt alpha)) ^ 2 =
        1 - eta / (4 * Real.sqrt alpha) + eta ^ 2 / (64 * Real.sqrt alpha ^ 2) := by
      field_simp; ring
    rw [h1, hsq]
  have h16 : eta / (16 * Real.sqrt alpha) + eta / (16 * Real.sqrt alpha) =
      eta / (8 * Real.sqrt alpha) := by
    have hs0 : Real.sqrt alpha ≠ 0 := hsα_pos.ne'
    field_simp; ring
  have h48 : eta / (4 * Real.sqrt alpha) = 2 * (eta / (8 * Real.sqrt alpha)) := by
    have hs0 : Real.sqrt alpha ≠ 0 := hsα_pos.ne'
    field_simp; ring
  linarith [hexp_sq, hη2_1, hη2_2, h16, h48]

/-- One-step local expectation bound: for $\tilde{x} \in \mathcal{U}_f'(\varepsilon_0 \eta)$
and $x_t \in \mathcal{U}_f'(c \varepsilon_0 \eta)$ with $c \ge 1$,
$\varepsilon_0 < \frac{1}{8 c \sqrt{\alpha}}$, and
$0 \le \eta < \min\{\frac{1}{4 \sqrt{\alpha}}, \frac{b}{48 \alpha^{3/2} \kappa}\}$,
one mini-batch SVRN step contracts expected squared local error up to $O(\eta^2)$ variance. -/
theorem theorem2_exp_step (P : FiniteSumProblem ι n) {xStar xtilde xt : EuclideanSpace ℝ ι}
    (hxStar : IsMinOn P.obj Set.univ xStar) {b : ℕ} (hb : 0 < b)
    {alpha c eps0 eta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat) (hc : 1 ≤ c)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * c * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (hxt : xt ∈ localNeighborhood P xStar (c * eps0 * eta)) :
    ∫ β : Batch n b, P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) ^ 2
        ∂(uniformBatch n b) ≤
      (1 - eta / (8 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) ^ 2 +
        3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hα : 1 ≤ alpha := hH.1
  have hsα : 1 ≤ Real.sqrt alpha := by simpa using Real.sqrt_le_sqrt hα
  have hsα_pos : 0 < Real.sqrt alpha := by linarith
  have hκ_pos : 0 < P.kappa := P.kappa_pos
  have hH_pos : (P.hess xStar).PosDef := P.posDef_hess xStar
  have hH_symm : (P.hess xStar).IsSymm := P.isSymm_hess xStar
  set H := P.hess xStar
  set a : EuclideanSpace ℝ ι := approxNewtonStep P Hhat eta xt - xStar
  let noise : Batch n b → EuclideanSpace ℝ ι :=
    fun β ↦ eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp)
  have hdecomp : ∀ β : Batch n b, svrnStep P Hhat eta xtilde β xt - xStar = a + noise β := by
    intro β
    ext i
    simp only [a, noise, svrnStep_def, approxNewtonStep_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hvec : (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp) i =
        (Hhat⁻¹ *ᵥ (P.grad xt).ofLp) i - (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp) i := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub]
      rfl
    rw [hvec]
    ring
  have hexpand : ∀ β : Batch n b,
      P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) ^ 2 =
        P.localNorm xStar a ^ 2 + 2 * ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β⟫_ℝ +
          P.localNorm xStar (noise β) ^ 2 := by
    intro β
    rw [hdecomp β]
    simp_rw [FiniteSumProblem.localNorm_def]
    rw [Optimization.sq_hessianLocalNorm_of_posSemidef hH_pos.posSemidef (a + noise β),
      Optimization.sq_hessianLocalNorm_of_posSemidef hH_pos.posSemidef a,
      Optimization.sq_hessianLocalNorm_of_posSemidef hH_pos.posSemidef (noise β)]
    change (a + noise β).ofLp ⬝ᵥ (H *ᵥ (a + noise β).ofLp) =
      a.ofLp ⬝ᵥ (H *ᵥ a.ofLp) + 2 * ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β⟫_ℝ +
        (noise β).ofLp ⬝ᵥ (H *ᵥ (noise β).ofLp)
    have hinner_cross :
        a.ofLp ⬝ᵥ (H *ᵥ (noise β).ofLp) = ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β⟫_ℝ := by
      have h1 : a.ofLp ⬝ᵥ (H *ᵥ (noise β).ofLp) = a.ofLp ⬝ᵥ (Hᵀ *ᵥ (noise β).ofLp) := by
        rw [hH_symm.eq]
      rw [h1, Matrix.dotProduct_transpose_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, WithLp.ofLp_toLp]
    have hsym_cross : (noise β).ofLp ⬝ᵥ (H *ᵥ a.ofLp) = a.ofLp ⬝ᵥ (H *ᵥ (noise β).ofLp) := by
      simpa only [hH_symm.eq] using Matrix.dotProduct_transpose_mulVec H (noise β).ofLp a.ofLp
    rw [WithLp.ofLp_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hsym_cross, hinner_cross]
    ring
  have hnoise_mean : ∫ β : Batch n b, noise β ∂(uniformBatch n b) = 0 := by
    have hrew : (fun β : Batch n b ↦ noise β) =
        fun β ↦ (eta • invHhatCLM Hhat) (P.grad xt - svrgGrad P β xtilde xt) := by
      ext β i
      simp [noise, invHhatCLM]
    rw [hrew, (eta • invHhatCLM Hhat).integral_comp_comm Integrable.of_finite,
      integral_sub (integrable_const (P.grad xt)) Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_svrgGrad P hb xtilde xt, sub_self, map_zero]
  have hcross_int :
      ∫ β : Batch n b, (2 * ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β⟫_ℝ) ∂(uniformBatch n b) = 0 := by
    have hrew : (fun β : Batch n b ↦ ⟪WithLp.toLp 2 (H *ᵥ a.ofLp), noise β⟫_ℝ) =
        fun β ↦ (innerSL ℝ (WithLp.toLp 2 (H *ᵥ a.ofLp))) (noise β) := by
      ext β; simp
    rw [integral_const_mul, hrew,
      (innerSL ℝ (WithLp.toLp 2 (H *ᵥ a.ofLp))).integral_comp_comm Integrable.of_finite,
      hnoise_mean, map_zero, mul_zero]
  have hint_total :
      ∫ β : Batch n b, P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) ^ 2
          ∂(uniformBatch n b) =
        P.localNorm xStar a ^ 2 +
          ∫ β : Batch n b, P.localNorm xStar (noise β) ^ 2 ∂(uniformBatch n b) := by
    simp_rw [hexpand]
    rw [integral_add (Integrable.of_finite) (Integrable.of_finite),
      integral_add (integrable_const _) (Integrable.of_finite),
      integral_const, probReal_univ, one_smul, hcross_int, add_zero]
  have ha_bound : P.localNorm xStar a ^ 2 ≤
      (1 - eta / (8 * Real.sqrt alpha)) ^ 2 * P.localNorm xStar (xt - xStar) ^ 2 := by
    have h1 := lemma2_approxNewton P hxStar hH hc heps0 heps heta0 heta1 hxtilde hxt
    have hnn_a : 0 ≤ P.localNorm xStar a := Optimization.hessianLocalNorm_nonneg P.obj xStar a
    have hrate_nn : 0 ≤ 1 - eta / (8 * Real.sqrt alpha) := by
      have hdiv :
          eta / (8 * Real.sqrt alpha) ≤ (1 / (4 * Real.sqrt alpha)) / (8 * Real.sqrt alpha) :=
        div_le_div_of_nonneg_right heta1.le (by positivity)
      have hnum : (1 / (4 * Real.sqrt alpha)) / (8 * Real.sqrt alpha) ≤ 1 / 32 := by
        have hsq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt (by linarith)
        rw [div_div, show 4 * Real.sqrt alpha * (8 * Real.sqrt alpha) =
            32 * (Real.sqrt alpha * Real.sqrt alpha) by ring, hsq]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hnn_rhs : 0 ≤ (1 - eta / (8 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) :=
      mul_nonneg hrate_nn (Optimization.hessianLocalNorm_nonneg P.obj xStar (xt - xStar))
    simpa only [mul_pow] using (sq_le_sq₀ hnn_a hnn_rhs).mpr h1
  have hnoise_pt : ∀ β : Batch n b,
      P.localNorm xStar (noise β) ^ 2 ≤
        eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) *
          ‖svrgGrad P β xtilde xt - P.grad xt‖ ^ 2 := fun β ↦ by
    have hsm : P.localNorm xStar (noise β) ^ 2 =
        eta ^ 2 * P.localNorm xStar
          (WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt - svrgGrad P β xtilde xt).ofLp)) ^ 2 := by
      dsimp [noise]
      rw [FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_smul, mul_pow,
        sq_abs]
      rfl
    rw [hsm, norm_sub_rev (svrgGrad P β xtilde xt) (P.grad xt)]
    have hinv := localNorm_invHhat_sq_le P hH (mul_nonneg heps0 heta0) hxtilde
      (P.grad xt - svrgGrad P β xtilde xt)
    nlinarith [sq_nonneg eta]
  have hnoise_int :
      ∫ β : Batch n b, P.localNorm xStar (noise β) ^ 2 ∂(uniformBatch n b) ≤
        eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) *
          ((1 + c * eps0 * eta) * (P.lam / (b : ℝ)) *
            P.localNorm xStar (xtilde - xt) ^ 2) := by
    have h1 := integral_mono (Integrable.of_finite (μ := uniformBatch n b))
      (Integrable.of_finite (μ := uniformBatch n b)) hnoise_pt
    rw [integral_const_mul] at h1
    have hcoeff_nn : 0 ≤ eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) :=
      mul_nonneg (sq_nonneg _)
        (div_nonneg (mul_nonneg (by linarith) (by linarith [mul_nonneg heps0 heta0])) P.hmu_pos.le)
    refine h1.trans (mul_le_mul_of_nonneg_left
      (lemma1_variance_bound P hb hc heps0 heta0 hxtilde hxt) hcoeff_nn)
  have hdiff_tri : P.localNorm xStar (xtilde - xt) ^ 2 ≤
      2 * (P.localNorm xStar (xt - xStar) ^ 2 + P.localNorm xStar (xtilde - xStar) ^ 2) := by
    let S : Matrix ι ι ℝ := CFC.sqrt H
    have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
    have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian
    have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH_pos.posSemidef.nonneg
    have hnorm_S : ∀ v : EuclideanSpace ℝ ι,
        P.localNorm xStar v = ‖WithLp.toLp 2 (S *ᵥ v.ofLp)‖ := fun v ↦ by
      rw [FiniteSumProblem.localNorm_def, Optimization.hessianLocalNorm_def]
      change Real.sqrt (v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) = ‖WithLp.toLp 2 (S *ᵥ v.ofLp)‖
      have hquad : v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = ‖WithLp.toLp 2 (S *ᵥ v.ofLp)‖ ^ 2 := by
        have h1 : v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ v.ofLp)) := by
          rw [hS_symm.eq, Matrix.mulVec_mulVec, hSS]
        rw [h1, Matrix.dotProduct_transpose_mulVec, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
      rw [hquad, Real.sqrt_sq (norm_nonneg _)]
    have htri : P.localNorm xStar (xtilde - xt) ≤
        P.localNorm xStar (xt - xStar) + P.localNorm xStar (xtilde - xStar) := by
      rw [hnorm_S, hnorm_S, hnorm_S]
      have heq : WithLp.toLp 2 (S *ᵥ (xtilde - xt).ofLp) =
          WithLp.toLp 2 (S *ᵥ (xtilde - xStar).ofLp) - WithLp.toLp 2 (S *ᵥ (xt - xStar).ofLp) := by
        ext i
        have : (xtilde - xt).ofLp = (xtilde - xStar).ofLp - (xt - xStar).ofLp := by
          simp [WithLp.ofLp_sub]
        rw [this, Matrix.mulVec_sub]
        rfl
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith)
    have hsq : P.localNorm xStar (xtilde - xt) ^ 2 ≤
        (P.localNorm xStar (xt - xStar) + P.localNorm xStar (xtilde - xStar)) ^ 2 :=
      sq_le_sq.mpr (by
        simp_rw [FiniteSumProblem.localNorm_def]
        rw [abs_of_nonneg (Optimization.hessianLocalNorm_nonneg _ _ _),
          abs_of_nonneg (add_nonneg (Optimization.hessianLocalNorm_nonneg _ _ _)
            (Optimization.hessianLocalNorm_nonneg _ _ _))]
        exact htri)
    nlinarith [sq_nonneg (P.localNorm xStar (xt - xStar) - P.localNorm xStar (xtilde - xStar))]
  have hceps_eta : c * eps0 * eta < 1 / 32 := by
    have h1 : c * eps0 < 1 / (8 * Real.sqrt alpha) := by
      have hc0 : 0 < c := by linarith
      have hlt := mul_lt_mul_of_pos_left heps hc0
      refine hlt.trans_eq ?_
      have : c ≠ 0 := hc0.ne'
      have hs0 : Real.sqrt alpha ≠ 0 := hsα_pos.ne'
      field_simp
    have h2 : c * eps0 * eta < (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha)) := by
      rcases eq_or_lt_of_le heta0 with rfl | hη
      · rw [mul_zero]; positivity
      · exact mul_lt_mul h1 heta1.le hη (by positivity)
    have hs_sq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt (by linarith)
    have h3 : (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha)) ≤ 1 / 32 := by
      have : (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha)) = 1 / (32 * alpha) := by
        calc
          (1 / (8 * Real.sqrt alpha)) * (1 / (4 * Real.sqrt alpha))
              = 1 / (32 * (Real.sqrt alpha * Real.sqrt alpha)) := by ring
          _ = 1 / (32 * alpha) := by rw [hs_sq]
      rw [this]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact h2.trans_le h3
  have heps_eta : eps0 * eta < 1 / 32 := by
    have : eps0 * eta ≤ c * eps0 * eta := by nlinarith [mul_nonneg heps0 heta0]
    linarith
  have hfactor : 2 * (1 + eps0 * eta) * (1 + c * eps0 * eta) ≤ 3 := by
    have h1 : 0 ≤ eps0 * eta := mul_nonneg heps0 heta0
    have h2 : 0 ≤ c * eps0 * eta := mul_nonneg (mul_nonneg (by linarith) heps0) heta0
    nlinarith
  have hnoise_coeff :
      eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) *
          ((1 + c * eps0 * eta) * (P.lam / (b : ℝ)) *
            P.localNorm xStar (xtilde - xt) ^ 2) ≤
        3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) *
          (P.localNorm xStar (xt - xStar) ^ 2 + P.localNorm xStar (xtilde - xStar) ^ 2) := by
    have hcoeff_eq :
        eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) *
            ((1 + c * eps0 * eta) * (P.lam / (b : ℝ))) * 2 =
          (2 * (1 + eps0 * eta) * (1 + c * eps0 * eta)) *
            (eta ^ 2 * (alpha * P.kappa / (b : ℝ))) := by
      rw [FiniteSumProblem.kappa_def]
      ring
    have heta_eps_nn : 0 ≤ 1 + eps0 * eta := by linarith [mul_nonneg heps0 heta0]
    have hc_nn : 0 ≤ c := by linarith
    have heta_ceps_nn : 0 ≤ 1 + c * eps0 * eta := by
      linarith [mul_nonneg (mul_nonneg hc_nn heps0) heta0]
    calc
      eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) *
          ((1 + c * eps0 * eta) * (P.lam / (b : ℝ)) * P.localNorm xStar (xtilde - xt) ^ 2)
          ≤ eta ^ 2 * (alpha * (1 + eps0 * eta) / P.mu) *
              ((1 + c * eps0 * eta) * (P.lam / (b : ℝ)) *
                (2 * (P.localNorm xStar (xt - xStar) ^ 2 +
                  P.localNorm xStar (xtilde - xStar) ^ 2))) := by
              gcongr
              · exact mul_nonneg (sq_nonneg _)
                  (div_nonneg (mul_nonneg (by linarith) heta_eps_nn) P.hmu_pos.le)
              · exact mul_nonneg heta_ceps_nn (div_nonneg P.lam_pos.le hb_pos.le)
      _ = (2 * (1 + eps0 * eta) * (1 + c * eps0 * eta)) *
            (eta ^ 2 * (alpha * P.kappa / (b : ℝ))) *
            (P.localNorm xStar (xt - xStar) ^ 2 + P.localNorm xStar (xtilde - xStar) ^ 2) := by
            rw [← hcoeff_eq]; ring
      _ ≤ 3 * (eta ^ 2 * (alpha * P.kappa / (b : ℝ))) *
            (P.localNorm xStar (xt - xStar) ^ 2 + P.localNorm xStar (xtilde - xStar) ^ 2) := by
            gcongr
      _ = 3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) *
            (P.localNorm xStar (xt - xStar) ^ 2 + P.localNorm xStar (xtilde - xStar) ^ 2) := by
            ring
  have hcontract_coeff :
      (1 - eta / (8 * Real.sqrt alpha)) ^ 2 + 3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) ≤
        1 - eta / (8 * Real.sqrt alpha) :=
    local_contract_coeff_le hα hb_pos hκ_pos heta0 heta1 heta2
  calc
    ∫ β : Batch n b, P.localNorm xStar (svrnStep P Hhat eta xtilde β xt - xStar) ^ 2
        ∂(uniformBatch n b)
        = P.localNorm xStar a ^ 2 +
            ∫ β : Batch n b, P.localNorm xStar (noise β) ^ 2 ∂(uniformBatch n b) := hint_total
    _ ≤ (1 - eta / (8 * Real.sqrt alpha)) ^ 2 * P.localNorm xStar (xt - xStar) ^ 2 +
          3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) *
            (P.localNorm xStar (xt - xStar) ^ 2 + P.localNorm xStar (xtilde - xStar) ^ 2) := by
          exact add_le_add ha_bound (hnoise_int.trans hnoise_coeff)
    _ = ((1 - eta / (8 * Real.sqrt alpha)) ^ 2 + 3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ))) *
          P.localNorm xStar (xt - xStar) ^ 2 +
          3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) *
            P.localNorm xStar (xtilde - xStar) ^ 2 := by ring
    _ ≤ (1 - eta / (8 * Real.sqrt alpha)) * P.localNorm xStar (xt - xStar) ^ 2 +
          3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) *
            P.localNorm xStar (xtilde - xStar) ^ 2 := by
          gcongr

/-- Exact `epochFiltration` conditional expectation formula for any continuous step-indexed
observable of `innerIterate P Hhat eta xtilde`. -/
theorem condExp_innerIterate_step (P : FiniteSumProblem ι n) (Hhat : Matrix ι ι ℝ) (eta : ℝ)
    (xtilde : EuclideanSpace ℝ ι) {b tMax k : ℕ} (hk : k < tMax)
    (g : EuclideanSpace ℝ ι → ℝ) (hg : Continuous g) :
    (epochMeasure n b tMax)[
        fun ω ↦ g (innerIterate P Hhat eta xtilde ω (k + 1)) | epochFiltration n b tMax k] =ᵐ[
        epochMeasure n b tMax]
      fun ω ↦ ∫ β : Batch n b,
        g (svrnStep P Hhat eta xtilde β (innerIterate P Hhat eta xtilde ω k))
          ∂(uniformBatch n b) := by
  let Φ : EpochSample n b tMax → Batch n b → ℝ :=
    fun ω β ↦ g (svrnStep P Hhat eta xtilde β (innerIterate P Hhat eta xtilde ω k))
  have hΦ : ∀ β : Batch n b, StronglyMeasurable[epochFiltration n b tMax k] (fun ω ↦ Φ ω β) := by
    intro β
    have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ g (svrnStep P Hhat eta xtilde β x)) :=
      hg.comp (continuous_svrnStep P Hhat eta xtilde β)
    exact hcont.comp_stronglyMeasurable (stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax k)
  have hstep := condExp_epochFiltration_step hk Φ hΦ
  have hrew : (fun ω : EpochSample n b tMax ↦ Φ ω (ω ⟨k, hk⟩)) =
      fun ω ↦ g (innerIterate P Hhat eta xtilde ω (k + 1)) := by
    ext ω
    dsimp [Φ]
    rw [innerIterate_succ_of_lt _ _ _ _ _ hk]
  rwa [hrew] at hstep

/-- Conditional-expectation form of the one-step local contraction bound on `epochFiltration`:
at any inner step `k < tMax`, on samples where `x_k ∈ localNeighborhood P xStar (c ε₀ η)`, the
`epochFiltration` conditional expectation of $\|\Delta_{k+1}\|_H^2$ contracts up to $O(\eta^2)$
variance. -/
theorem theorem2_exp_condExp (P : FiniteSumProblem ι n) {xStar xtilde : EuclideanSpace ℝ ι}
    (hxStar : IsMinOn P.obj Set.univ xStar) {b tMax k : ℕ} (hb : 0 < b) (hk : k < tMax)
    {alpha c eps0 eta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat) (hc : 1 ≤ c)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * c * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta < 1 / (4 * Real.sqrt alpha))
    (heta2 : eta < (b : ℝ) / (48 * alpha ^ ((3 : ℝ) / 2) * P.kappa))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta)) :
    ∀ᵐ ω ∂(epochMeasure n b tMax),
      innerIterate P Hhat eta xtilde ω k ∈ localNeighborhood P xStar (c * eps0 * eta) →
      (epochMeasure n b tMax)[
          fun ω' ↦ P.localNorm xStar (innerIterate P Hhat eta xtilde ω' (k + 1) - xStar) ^ 2 |
            epochFiltration n b tMax k] ω ≤
        (1 - eta / (8 * Real.sqrt alpha)) *
            P.localNorm xStar (innerIterate P Hhat eta xtilde ω k - xStar) ^ 2 +
          3 * eta ^ 2 * (alpha * P.kappa / (b : ℝ)) * P.localNorm xStar (xtilde - xStar) ^ 2 := by
  filter_upwards [condExp_innerIterate_step P Hhat eta xtilde hk _
    (continuous_localNorm_sub_sq P xStar)] with ω hce hmem
  rw [hce]
  exact theorem2_exp_step P hxStar hb hH hc heps0 heps heta0 heta1 heta2 hxtilde hmem

end LocalExpectation

section GlobalConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

private lemma strongConvex_pl (P : FiniteSumProblem ι n) (xStar x : EuclideanSpace ℝ ι) :
    2 * P.mu * (P.obj x - P.obj xStar) ≤ ‖P.grad x‖ ^ 2 := by
  have h1 := P.obj_strongConvex.add_inner_add_half_le_of_hasFDerivAt
    (P.obj_hasLipschitzGrad.hasFDerivAt x) xStar
  have hinner : -⟪P.grad x, xStar - x⟫_ℝ ≤ ‖P.grad x‖ * ‖xStar - x‖ := by
    rw [← inner_neg_right, ← norm_neg (xStar - x)]
    exact real_inner_le_norm (P.grad x) (-(xStar - x))
  have hquad : P.mu * ‖P.grad x‖ * ‖xStar - x‖ - (P.mu ^ 2 / 2) * ‖xStar - x‖ ^ 2 ≤
      ‖P.grad x‖ ^ 2 / 2 := by
    nlinarith [sq_nonneg (‖P.grad x‖ - P.mu * ‖xStar - x‖)]
  have hdiff : P.obj x - P.obj xStar ≤ ‖P.grad x‖ * ‖xStar - x‖ - (P.mu / 2) * ‖xStar - x‖ ^ 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff P.hmu_pos.le
  nlinarith

private lemma global_bregman_variance_bound (P : FiniteSumProblem ι n) {b : ℕ} (hb : 0 < b)
    {xStar : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    (xtilde xt : EuclideanSpace ℝ ι) :
    ∫ β : Batch n b, ‖svrgGrad P β xtilde xt - P.grad xt‖ ^ 2 ∂(uniformBatch n b) ≤
      (4 * P.lam / (b : ℝ)) * ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hgrad_xStar : P.grad xStar = 0 := P.obj_hasLipschitzGrad.grad_eq_zero_of_isMin hxStar
  have hcomp : ∀ z : EuclideanSpace ℝ ι,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (P.ψ i) z - gradient (P.ψ i) xStar‖ ^ 2 ≤
        2 * P.lam * (P.obj z - P.obj xStar) := fun z ↦ by
    have hi : ∀ i : Fin n, ‖gradient (P.ψ i) z - gradient (P.ψ i) xStar‖ ^ 2 ≤
        2 * P.lam * (P.ψ i z - P.ψ i xStar - ⟪gradient (P.ψ i) xStar, z - xStar⟫_ℝ) := fun i ↦ by
      have h := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman P.lam_pos (P.ψ_convex i)
        (P.ψ_smooth i).hasFDerivAt (P.ψ_smooth i).apply_le_add_inner_add_div_norm_sq xStar z
      have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two P.lam_pos.le)
      rwa [show 2 * P.lam *
          (1 / (2 * P.lam) * ‖gradient (P.ψ i) z - gradient (P.ψ i) xStar‖ ^ 2) =
          ‖gradient (P.ψ i) z - gradient (P.ψ i) xStar‖ ^ 2 by
        field_simp [P.lam_pos.ne']] at hmul
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (P.ψ i) z - gradient (P.ψ i) xStar‖ ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              (2 * P.lam * (P.ψ i z - P.ψ i xStar - ⟪gradient (P.ψ i) xStar, z - xStar⟫_ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi i) (inv_nonneg.mpr P.n_pos.le)
      _ = 2 * P.lam * ((n : ℝ)⁻¹ * ∑ i : Fin n, P.ψ i z -
            (n : ℝ)⁻¹ * ∑ i : Fin n, P.ψ i xStar -
            ⟪(n : ℝ)⁻¹ • ∑ i : Fin n, gradient (P.ψ i) xStar, z - xStar⟫_ℝ) := by
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm (n : ℝ)⁻¹, mul_assoc]
            congr 1
            simp only [Finset.sum_sub_distrib, sum_inner, real_inner_smul_left]
            ring
      _ = 2 * P.lam * (P.obj z - P.obj xStar) := by
            rw [FiniteSumProblem.obj_def, FiniteSumProblem.obj_def, ← P.grad_eq_avg, hgrad_xStar,
              inner_zero_left, sub_zero]
  let Z : Fin b → Batch n b → EuclideanSpace ℝ ι :=
    fun j β ↦ (gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde) - (P.grad xt - P.grad xtilde)
  have hZ_indep : iIndepFun Z (uniformBatch n b) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin b ↦ uniformFin n)
      (X := fun _ i ↦ (gradient (P.ψ i) xt - gradient (P.ψ i) xtilde) - (P.grad xt - P.grad xtilde))
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
  have hZ_meas : ∀ j, AEMeasurable (Z j) (uniformBatch n b) := fun j ↦
    (measurable_of_finite (Z j)).aemeasurable
  have hZ_mean : ∀ j, ∫ β : Batch n b, Z j β ∂(uniformBatch n b) = 0 := fun j ↦ by
    have h1 := integral_uniformBatch_coord j
      (fun i ↦ gradient (P.ψ i) xt - gradient (P.ψ i) xtilde - (P.grad xt - P.grad xtilde))
    change ∫ β : Batch n b, Z j β ∂(uniformBatch n b) = _
    rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      smul_sub, smul_sub, ← P.grad_eq_avg xt, ← P.grad_eq_avg xtilde, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ P.n_pos.ne', one_smul, sub_self]
  have hZ_bound : ∀ j ∈ (Finset.univ : Finset (Fin b)),
      ∀ᵐ β ∂(uniformBatch n b), ‖Z j β‖ ≤ 2 * P.lam * ‖xt - xtilde‖ := fun j _ ↦ by
    refine ae_of_all _ fun β ↦ ?_
    calc
      ‖Z j β‖ ≤ ‖gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde‖ +
          ‖P.grad xt - P.grad xtilde‖ := norm_sub_le _ _
      _ ≤ P.lam * ‖xt - xtilde‖ + P.lam * ‖xt - xtilde‖ :=
          add_le_add ((P.ψ_smooth (β j)).lipschitz xt xtilde)
            (P.obj_hasLipschitzGrad.lipschitz xt xtilde)
      _ = 2 * P.lam * ‖xt - xtilde‖ := by ring
  have hZ_sq : ∀ j : Fin b,
      ∫ β : Batch n b, ‖Z j β‖ ^ 2 ∂(uniformBatch n b) ≤
        4 * P.lam * ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar)) := fun j ↦ by
    set μg := P.grad xt - P.grad xtilde
    let D : Batch n b → EuclideanSpace ℝ ι :=
      fun β ↦ gradient (P.ψ (β j)) xt - gradient (P.ψ (β j)) xtilde
    have hD_mean : ∫ β, D β ∂(uniformBatch n b) = μg := by
      have h1 := integral_uniformBatch_coord j
        (fun i ↦ gradient (P.ψ i) xt - gradient (P.ψ i) xtilde)
      change ∫ β, D β ∂(uniformBatch n b) = _
      rw [h1, Finset.sum_sub_distrib, smul_sub, ← P.grad_eq_avg xt, ← P.grad_eq_avg xtilde]
    have hD_sub : ∫ β, ‖Z j β‖ ^ 2 ∂(uniformBatch n b) =
        ∫ β, ‖D β‖ ^ 2 ∂(uniformBatch n b) - ‖μg‖ ^ 2 := by
      have h_exp (β : Batch n b) : ‖Z j β‖ ^ 2 = ‖D β‖ ^ 2 - 2 * ⟪μg, D β⟫_ℝ + ‖μg‖ ^ 2 := by
        have h := norm_sub_sq_real (D β) μg
        rw [real_inner_comm] at h
        simpa [Z, D, μg] using h
      have hint_ip : ∫ β, ⟪μg, D β⟫_ℝ ∂(uniformBatch n b) = ‖μg‖ ^ 2 := by
        calc
          ∫ β, ⟪μg, D β⟫_ℝ ∂(uniformBatch n b)
              = ∫ β, (innerSL ℝ μg) (D β) ∂(uniformBatch n b) := by simp
          _ = (innerSL ℝ μg) (∫ β, D β ∂(uniformBatch n b)) :=
                (innerSL ℝ μg).integral_comp_comm Integrable.of_finite
          _ = ‖μg‖ ^ 2 := by simp [hD_mean]
      simp_rw [h_exp]
      rw [integral_add (f := fun β ↦ ‖D β‖ ^ 2 - 2 * ⟪μg, D β⟫_ℝ) (g := fun _ ↦ ‖μg‖ ^ 2)
          Integrable.of_finite Integrable.of_finite,
        integral_sub (f := fun β ↦ ‖D β‖ ^ 2) (g := fun β ↦ 2 * ⟪μg, D β⟫_ℝ)
          Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hint_ip]
      ring
    have hD_pt : ∀ i : Fin n, ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2 ≤
        2 * ‖gradient (P.ψ i) xt - gradient (P.ψ i) xStar‖ ^ 2 +
          2 * ‖gradient (P.ψ i) xtilde - gradient (P.ψ i) xStar‖ ^ 2 := fun i ↦ by
      have htri : ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ≤
          ‖gradient (P.ψ i) xt - gradient (P.ψ i) xStar‖ +
            ‖gradient (P.ψ i) xtilde - gradient (P.ψ i) xStar‖ := by
        calc
          ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖
              = ‖(gradient (P.ψ i) xt - gradient (P.ψ i) xStar) -
                  (gradient (P.ψ i) xtilde - gradient (P.ψ i) xStar)‖ := by
                congr 1; abel
          _ ≤ ‖gradient (P.ψ i) xt - gradient (P.ψ i) xStar‖ +
                ‖gradient (P.ψ i) xtilde - gradient (P.ψ i) xStar‖ := norm_sub_le _ _
      have hsq : ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2 ≤
          (‖gradient (P.ψ i) xt - gradient (P.ψ i) xStar‖ +
            ‖gradient (P.ψ i) xtilde - gradient (P.ψ i) xStar‖) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact htri)
      nlinarith [sq_nonneg (‖gradient (P.ψ i) xt - gradient (P.ψ i) xStar‖ -
        ‖gradient (P.ψ i) xtilde - gradient (P.ψ i) xStar‖)]
    have hD_int : ∫ β, ‖D β‖ ^ 2 ∂(uniformBatch n b) ≤
        4 * P.lam * ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar)) := by
      rw [integral_uniformBatch_coord j
        (fun i ↦ ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2), smul_eq_mul]
      calc
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (P.ψ i) xt - gradient (P.ψ i) xtilde‖ ^ 2
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
                (2 * ‖gradient (P.ψ i) xt - gradient (P.ψ i) xStar‖ ^ 2 +
                  2 * ‖gradient (P.ψ i) xtilde - gradient (P.ψ i) xStar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hD_pt i)
                (inv_nonneg.mpr P.n_pos.le)
        _ = 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (P.ψ i) xt - gradient (P.ψ i) xStar‖ ^ 2) +
              2 * ((n : ℝ)⁻¹ *
                ∑ i : Fin n, ‖gradient (P.ψ i) xtilde - gradient (P.ψ i) xStar‖ ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ 2 * (2 * P.lam * (P.obj xt - P.obj xStar)) +
              2 * (2 * P.lam * (P.obj xtilde - P.obj xStar)) :=
              add_le_add (mul_le_mul_of_nonneg_left (hcomp xt) zero_le_two)
                (mul_le_mul_of_nonneg_left (hcomp xtilde) zero_le_two)
        _ = 4 * P.lam * ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar)) := by ring
    linarith [sq_nonneg ‖μg‖]
  have hsum_eq : ∀ β : Batch n b,
      svrgGrad P β xtilde xt - P.grad xt = (b : ℝ)⁻¹ • ∑ j : Fin b, Z j β := fun β ↦ by
    rw [svrgGrad_def, batchGrad_def, batchGrad_def]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hb_pos.ne',
      one_smul]
    abel
  simp_rw [hsum_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), mul_pow]
  rw [integral_const_mul,
    PaperLib.ProbabilityTheory.iIndepFun.integral_norm_sum_sq_eq hZ_indep hZ_meas
      (fun j _ ↦ hZ_mean j) hZ_bound]
  have hsum_sq : ∑ j : Fin b, ∫ β : Batch n b, ‖Z j β‖ ^ 2 ∂(uniformBatch n b) ≤
      (b : ℝ) * (4 * P.lam * ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar))) := by
    calc
      ∑ j : Fin b, ∫ β : Batch n b, ‖Z j β‖ ^ 2 ∂(uniformBatch n b)
          ≤ ∑ _j : Fin b,
              (4 * P.lam * ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar))) :=
            Finset.sum_le_sum fun j _ ↦ hZ_sq j
      _ = (b : ℝ) *
            (4 * P.lam * ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar))) := by simp
  calc
    ((b : ℝ)⁻¹) ^ 2 * ∑ j : Fin b, ∫ β : Batch n b, ‖Z j β‖ ^ 2 ∂(uniformBatch n b)
        ≤ ((b : ℝ)⁻¹) ^ 2 * ((b : ℝ) *
            (4 * P.lam * ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar)))) :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
    _ = (4 * P.lam / (b : ℝ)) * ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar)) := by
          field_simp [hb_pos.ne']

/-- Global one-step suboptimality expectation inequality for `Mb-SVRN` without neighborhood
restrictions, under the repaired step-size upper bound
$0 \le \eta \le \min\{\frac{1}{2 \kappa \sqrt{\alpha}}, \frac{b}{8 \kappa^3 \alpha^{3/2}}\}$. -/
theorem theorem6_global_step (P : FiniteSumProblem ι n) {xStar xtilde xt : EuclideanSpace ℝ ι}
    (hxStar : IsMinOn P.obj Set.univ xStar) {b : ℕ} (hb : 0 < b)
    {alpha eta : ℝ} {Hhat : Matrix ι ι ℝ} (hH : IsHessianApprox P alpha xtilde Hhat)
    (heta0 : 0 ≤ eta)
    (heta1 : eta ≤ 1 / (2 * P.kappa * Real.sqrt alpha))
    (heta2 : eta ≤ (b : ℝ) / (8 * P.kappa ^ 3 * alpha ^ ((3 : ℝ) / 2))) :
    ∫ β : Batch n b, (P.obj (svrnStep P Hhat eta xtilde β xt) - P.obj xStar) ∂(uniformBatch n b) ≤
      (1 - eta / (P.kappa * Real.sqrt alpha)) * (P.obj xt - P.obj xStar) +
        eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) * (P.obj xtilde - P.obj xStar) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hα : 1 ≤ alpha := hH.1
  have hsα : 1 ≤ Real.sqrt alpha := by simpa using Real.sqrt_le_sqrt hα
  have hκ_pos : 0 < P.kappa := P.kappa_pos
  have hHhat_pos : Hhat.PosDef := isHessianApprox_posDef hH
  have hHhat_symm : Hhat.IsSymm := hH.2.1
  have hHhat_inv_symm : Hhat⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hHhat_pos.inv.isHermitian
  have hinv_lo : (1 / (Real.sqrt alpha * P.lam)) • (1 : Matrix ι ι ℝ) ≤ Hhat⁻¹ := by
    have hhi : Hhat ≤ (Real.sqrt alpha * P.lam) • (1 : Matrix ι ι ℝ) := by
      have h1 := smul_le_smul_of_nonneg_left (P.hess_le_lam_smul_one xtilde)
        (Real.sqrt_nonneg alpha)
      rw [smul_smul] at h1
      exact hH.2.2.2.trans h1
    have hinv := Matrix.PosDef.inv_le_inv hHhat_pos hhi
    have heq : ((Real.sqrt alpha * P.lam) • (1 : Matrix ι ι ℝ))⁻¹ =
        (1 / (Real.sqrt alpha * P.lam)) • (1 : Matrix ι ι ℝ) := by
      have hpos : 0 < Real.sqrt alpha * P.lam := mul_pos (by positivity) P.lam_pos
      let _ : Invertible (Real.sqrt alpha * P.lam) := invertibleOfNonzero hpos.ne'
      rw [Matrix.inv_smul (1 : Matrix ι ι ℝ) _ (by simp), inv_one, invOf_eq_inv, one_div]
    rwa [heq] at hinv
  have hinv_hi : Hhat⁻¹ ≤ (Real.sqrt alpha / P.mu) • (1 : Matrix ι ι ℝ) :=
    isHessianApprox_inv_le_sqrt_div_mu hH
  let S : Matrix ι ι ℝ := CFC.sqrt Hhat⁻¹
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Hhat⁻¹)
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian
  have hSS : S * S = Hhat⁻¹ := CFC.sqrt_mul_sqrt_self Hhat⁻¹ hHhat_pos.inv.posSemidef.nonneg
  have hinv_sq_le_inv : Hhat⁻¹ * Hhat⁻¹ ≤ (Real.sqrt alpha / P.mu) • Hhat⁻¹ := by
    have hcong := Matrix.transpose_mul_mul_le_of_le hinv_hi S
    have hLHS : S * Hhat⁻¹ * S = Hhat⁻¹ * Hhat⁻¹ := by
      rw [← hSS]
      simp only [Matrix.mul_assoc]
    have hRHS : S * ((Real.sqrt alpha / P.mu) • (1 : Matrix ι ι ℝ)) * S =
        (Real.sqrt alpha / P.mu) • Hhat⁻¹ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS]
    rw [hS_symm.eq, hLHS, hRHS] at hcong
    exact hcong
  have hinv_sq_le_one : Hhat⁻¹ * Hhat⁻¹ ≤ (alpha / P.mu ^ 2) • (1 : Matrix ι ι ℝ) := by
    refine hinv_sq_le_inv.trans ?_
    have hscale := smul_le_smul_of_nonneg_left hinv_hi
      (div_nonneg (Real.sqrt_nonneg alpha) P.hmu_pos.le)
    rw [smul_smul] at hscale
    refine hscale.trans_eq ?_
    have hsq : Real.sqrt alpha * Real.sqrt alpha = alpha := Real.mul_self_sqrt (by linarith)
    congr 1
    calc
      (Real.sqrt alpha / P.mu) * (Real.sqrt alpha / P.mu)
          = (Real.sqrt alpha * Real.sqrt alpha) / P.mu ^ 2 := by ring
      _ = alpha / P.mu ^ 2 := by rw [hsq]
  have hsmooth_pt : ∀ β : Batch n b,
      P.obj (svrnStep P Hhat eta xtilde β xt) - P.obj xStar ≤
        (P.obj xt - P.obj xStar) -
          eta * ⟪P.grad xt, WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)⟫_ℝ +
          (eta ^ 2 * P.lam / 2) *
            ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)‖ ^ 2 := fun β ↦ by
    have h := P.obj_hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq xt
      (svrnStep P Hhat eta xtilde β xt)
    have hdiff : svrnStep P Hhat eta xtilde β xt - xt =
        -(eta • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)) := by
      rw [svrnStep_def]
      abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg heta0, mul_pow] at h
    linarith
  have hstep_norm : ∀ β : Batch n b,
      WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp) =
        WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp) +
          WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt - P.grad xt).ofLp) := fun β ↦ by
    ext i
    simp [WithLp.ofLp_sub, Matrix.mulVec_sub]
  have hcross_step :
      ∫ β : Batch n b,
          WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt - P.grad xt).ofLp) ∂(uniformBatch n b) =
        0 := by
    have hrew : (fun β : Batch n b ↦
          WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt - P.grad xt).ofLp)) =
        fun β ↦ (invHhatCLM Hhat) (svrgGrad P β xtilde xt - P.grad xt) := by
      ext β i
      simp [invHhatCLM]
    rw [hrew, (invHhatCLM Hhat).integral_comp_comm Integrable.of_finite,
      integral_sub Integrable.of_finite (integrable_const (P.grad xt)),
      integral_const, probReal_univ, one_smul, integral_svrgGrad P hb xtilde xt, sub_self,
      map_zero]
  have hint_smooth :
      ∫ β : Batch n b, (P.obj (svrnStep P Hhat eta xtilde β xt) - P.obj xStar)
          ∂(uniformBatch n b) ≤
        (P.obj xt - P.obj xStar) -
          eta * ⟪P.grad xt, WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)⟫_ℝ +
          (eta ^ 2 * P.lam / 2) *
            (‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)‖ ^ 2 +
              ∫ β : Batch n b,
                ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt - P.grad xt).ofLp)‖ ^ 2
                  ∂(uniformBatch n b)) := by
    have hmono := integral_mono (Integrable.of_finite (μ := uniformBatch n b))
      (Integrable.of_finite (μ := uniformBatch n b)) hsmooth_pt
    have hlin1 : ∫ β : Batch n b,
        ((P.obj xt - P.obj xStar) -
          eta * ⟪P.grad xt, WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)⟫_ℝ +
          (eta ^ 2 * P.lam / 2) *
            ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)‖ ^ 2) ∂(uniformBatch n b) =
        (P.obj xt - P.obj xStar) -
          eta * ⟪P.grad xt, WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)⟫_ℝ +
          (eta ^ 2 * P.lam / 2) *
            ∫ β : Batch n b, ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)‖ ^ 2
              ∂(uniformBatch n b) := by
      have hint_g : ∫ β : Batch n b,
          ⟪P.grad xt, WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)⟫_ℝ
            ∂(uniformBatch n b) =
          ⟪P.grad xt, WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)⟫_ℝ := by
        have hrew : (fun β : Batch n b ↦
              ⟪P.grad xt, WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)⟫_ℝ) =
            fun β ↦ ((innerSL ℝ (P.grad xt)).comp (invHhatCLM Hhat)) (svrgGrad P β xtilde xt) := by
          ext β; simp [invHhatCLM]
        rw [hrew, ((innerSL ℝ (P.grad xt)).comp (invHhatCLM Hhat)).integral_comp_comm
          Integrable.of_finite, integral_svrgGrad P hb xtilde xt]
        simp [invHhatCLM]
      have hsub :
          ∫ β : Batch n b,
            ((P.obj xt - P.obj xStar) -
              eta * ⟪P.grad xt, WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)⟫_ℝ)
            ∂(uniformBatch n b) =
          (P.obj xt - P.obj xStar) -
            eta * ⟪P.grad xt, WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)⟫_ℝ := by
        rw [integral_sub
            (f := fun _ : Batch n b ↦ P.obj xt - P.obj xStar)
            (g := fun β ↦ eta * ⟪P.grad xt,
              WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)⟫_ℝ)
            (integrable_const _) (Integrable.of_finite (μ := uniformBatch n b)),
          integral_const, probReal_univ, one_smul, integral_const_mul, hint_g]
      rw [integral_add
          (f := fun β : Batch n b ↦ (P.obj xt - P.obj xStar) -
            eta * ⟪P.grad xt, WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)⟫_ℝ)
          (g := fun β : Batch n b ↦ (eta ^ 2 * P.lam / 2) *
            ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)‖ ^ 2)
          (Integrable.of_finite (μ := uniformBatch n b))
          (Integrable.of_finite (μ := uniformBatch n b)),
        hsub, integral_const_mul]
    have hsq_split : ∫ β : Batch n b,
          ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)‖ ^ 2 ∂(uniformBatch n b) =
        ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)‖ ^ 2 +
          ∫ β : Batch n b,
            ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt - P.grad xt).ofLp)‖ ^ 2
              ∂(uniformBatch n b) := by
      set u0 := WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)
      let v0 : Batch n b → EuclideanSpace ℝ ι :=
        fun β ↦ WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt - P.grad xt).ofLp)
      have hexp : ∀ β : Batch n b,
          ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt).ofLp)‖ ^ 2 =
            ‖u0‖ ^ 2 + 2 * ⟪u0, v0 β⟫_ℝ + ‖v0 β‖ ^ 2 := fun β ↦ by
        rw [hstep_norm β, norm_add_sq_real]
      simp_rw [hexp]
      have hcr : ∫ β : Batch n b, (2 * ⟪u0, v0 β⟫_ℝ) ∂(uniformBatch n b) = 0 := by
        have hrew : (fun β : Batch n b ↦ ⟪u0, v0 β⟫_ℝ) = fun β ↦ (innerSL ℝ u0) (v0 β) :=
          funext fun _ ↦ rfl
        rw [integral_const_mul, hrew,
          (innerSL ℝ u0).integral_comp_comm Integrable.of_finite,
          hcross_step, map_zero, mul_zero]
      have hadd1 :
          ∫ β : Batch n b, (‖u0‖ ^ 2 + 2 * ⟪u0, v0 β⟫_ℝ) ∂(uniformBatch n b) = ‖u0‖ ^ 2 := by
        rw [integral_add (f := fun _ : Batch n b ↦ ‖u0‖ ^ 2)
            (g := fun β ↦ 2 * ⟪u0, v0 β⟫_ℝ)
            (integrable_const _) (Integrable.of_finite (μ := uniformBatch n b)),
          integral_const, probReal_univ, one_smul, hcr, add_zero]
      rw [integral_add
          (f := fun β : Batch n b ↦ ‖u0‖ ^ 2 + 2 * ⟪u0, v0 β⟫_ℝ)
          (g := fun β : Batch n b ↦ ‖v0 β‖ ^ 2)
          (Integrable.of_finite (μ := uniformBatch n b))
          (Integrable.of_finite (μ := uniformBatch n b)),
        hadd1]
    rw [hlin1, hsq_split] at hmono
    exact hmono
  have hnorm_Hhat_eq : ∀ w : EuclideanSpace ℝ ι,
      ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ w.ofLp)‖ ^ 2 = w.ofLp ⬝ᵥ ((Hhat⁻¹ * Hhat⁻¹) *ᵥ w.ofLp) := fun w ↦ by
    have h1 : w.ofLp ⬝ᵥ ((Hhat⁻¹ * Hhat⁻¹) *ᵥ w.ofLp) =
        w.ofLp ⬝ᵥ ((Hhat⁻¹)ᵀ *ᵥ (Hhat⁻¹ *ᵥ w.ofLp)) := by
      rw [hHhat_inv_symm.eq, ← Matrix.mulVec_mulVec]
    rw [h1, Matrix.dotProduct_transpose_mulVec, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
  have hg_inner : ⟪P.grad xt, WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)⟫_ℝ =
      (P.grad xt).ofLp ⬝ᵥ (Hhat⁻¹ *ᵥ (P.grad xt).ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, WithLp.ofLp_toLp]
  have hg_sq : ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)‖ ^ 2 ≤
      (Real.sqrt alpha / P.mu) * ((P.grad xt).ofLp ⬝ᵥ (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) := by
    rw [hnorm_Hhat_eq]
    have hq := Matrix.dotProduct_mulVec_le_of_loewner hinv_sq_le_inv (P.grad xt).ofLp
    simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hq
  have hg_lo : (1 / (Real.sqrt alpha * P.lam)) * ‖P.grad xt‖ ^ 2 ≤
      (P.grad xt).ofLp ⬝ᵥ (Hhat⁻¹ *ᵥ (P.grad xt).ofLp) := by
    have hq := Matrix.dotProduct_mulVec_le_of_loewner hinv_lo (P.grad xt).ofLp
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
    have hnn : (P.grad xt).ofLp ⬝ᵥ (P.grad xt).ofLp = ‖P.grad xt‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rwa [hnn] at hq
  have hg_pl : (2 / (P.kappa * Real.sqrt alpha)) * (P.obj xt - P.obj xStar) ≤
      (P.grad xt).ofLp ⬝ᵥ (Hhat⁻¹ *ᵥ (P.grad xt).ofLp) := by
    have hpl := strongConvex_pl P xStar xt
    have hmul : (1 / (Real.sqrt alpha * P.lam)) * (2 * P.mu * (P.obj xt - P.obj xStar)) ≤
        (1 / (Real.sqrt alpha * P.lam)) * ‖P.grad xt‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hpl
        (one_div_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg alpha) P.lam_pos.le))
    refine le_trans ?_ (hmul.trans hg_lo)
    rw [FiniteSumProblem.kappa_def]
    have hm0 : P.mu ≠ 0 := P.hmu_pos.ne'
    have hl0 : P.lam ≠ 0 := P.lam_pos.ne'
    have hs0 : Real.sqrt alpha ≠ 0 := (by positivity : 0 < Real.sqrt alpha).ne'
    have heq : (1 / (Real.sqrt alpha * P.lam)) * (2 * P.mu * (P.obj xt - P.obj xStar)) =
        (2 / (P.lam / P.mu * Real.sqrt alpha)) * (P.obj xt - P.obj xStar) := by
      field_simp
    linarith [heq]
  have hdesc_coeff : 0 ≤ 1 - eta * P.kappa * Real.sqrt alpha / 2 := by
    have h1 : eta * P.kappa * Real.sqrt alpha ≤ 1 / 2 := by
      have : eta * (2 * P.kappa * Real.sqrt alpha) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp heta1
      linarith
    linarith
  have hnoise_pt2 : ∀ β : Batch n b,
      ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt - P.grad xt).ofLp)‖ ^ 2 ≤
        (alpha / P.mu ^ 2) * ‖svrgGrad P β xtilde xt - P.grad xt‖ ^ 2 := fun β ↦ by
    rw [hnorm_Hhat_eq]
    have hq := Matrix.dotProduct_mulVec_le_of_loewner hinv_sq_le_one
      (svrgGrad P β xtilde xt - P.grad xt).ofLp
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
    have hnn : (svrgGrad P β xtilde xt - P.grad xt).ofLp ⬝ᵥ
        (svrgGrad P β xtilde xt - P.grad xt).ofLp =
        ‖svrgGrad P β xtilde xt - P.grad xt‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rwa [hnn] at hq
  have hnoise_int2 :
      (eta ^ 2 * P.lam / 2) * ∫ β : Batch n b,
          ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt - P.grad xt).ofLp)‖ ^ 2
            ∂(uniformBatch n b) ≤
        eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) *
          ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar)) := by
    have h1 := integral_mono (Integrable.of_finite (μ := uniformBatch n b))
      (Integrable.of_finite (μ := uniformBatch n b)) hnoise_pt2
    rw [integral_const_mul] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left
      (global_bregman_variance_bound P hb hxStar xtilde xt)
      (div_nonneg (by linarith) (sq_nonneg P.mu)))
    have h3 := mul_le_mul_of_nonneg_left h2
      (div_nonneg (mul_nonneg (sq_nonneg eta) P.lam_pos.le) zero_le_two)
    have hfx : 0 ≤ P.obj xt - P.obj xStar := sub_nonneg.mpr (hxStar (Set.mem_univ xt))
    have hfxtilde : 0 ≤ P.obj xtilde - P.obj xStar :=
      sub_nonneg.mpr (hxStar (Set.mem_univ xtilde))
    have h2le4 :
        eta ^ 2 * P.lam / 2 * (alpha / P.mu ^ 2 *
            (4 * P.lam / (b : ℝ) * ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar)))) =
          eta ^ 2 * (2 * P.kappa ^ 2 * alpha / (b : ℝ)) *
            ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar)) := by
      rw [FiniteSumProblem.kappa_def]
      ring
    refine h3.trans ?_
    rw [h2le4]
    have hpos_diff : 0 ≤ (P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar) :=
      add_nonneg hfx hfxtilde
    have hcoeff : 2 * P.kappa ^ 2 * alpha / (b : ℝ) ≤ 4 * P.kappa ^ 2 * alpha / (b : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (sq_nonneg P.kappa))
          (by linarith))
        hb_pos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (sq_nonneg eta)) hpos_diff
  have hdesc_combine :
      -eta * ((P.grad xt).ofLp ⬝ᵥ (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) +
          (eta ^ 2 * P.lam / 2) * ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)‖ ^ 2 ≤
        (-2 * eta / (P.kappa * Real.sqrt alpha) + eta ^ 2) * (P.obj xt - P.obj xStar) := by
    have hstep1 : (eta ^ 2 * P.lam / 2) * ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)‖ ^ 2 ≤
        (eta ^ 2 * P.kappa * Real.sqrt alpha / 2) *
          ((P.grad xt).ofLp ⬝ᵥ (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) := by
      have hm := mul_le_mul_of_nonneg_left hg_sq
        (div_nonneg (mul_nonneg (sq_nonneg eta) P.lam_pos.le) zero_le_two)
      refine hm.trans_eq ?_
      rw [FiniteSumProblem.kappa_def]
      ring
    have hstep2 : -eta * ((P.grad xt).ofLp ⬝ᵥ (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) +
          (eta ^ 2 * P.lam / 2) * ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)‖ ^ 2 ≤
        -(eta * (1 - eta * P.kappa * Real.sqrt alpha / 2)) *
          ((P.grad xt).ofLp ⬝ᵥ (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) := by
      linarith
    have hstep3 : -(eta * (1 - eta * P.kappa * Real.sqrt alpha / 2)) *
          ((P.grad xt).ofLp ⬝ᵥ (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) ≤
        -(eta * (1 - eta * P.kappa * Real.sqrt alpha / 2)) *
          ((2 / (P.kappa * Real.sqrt alpha)) * (P.obj xt - P.obj xStar)) := by
      have hneg : -(eta * (1 - eta * P.kappa * Real.sqrt alpha / 2)) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg heta0 hdesc_coeff)
      exact mul_le_mul_of_nonpos_left hg_pl hneg
    have halg : -(eta * (1 - eta * P.kappa * Real.sqrt alpha / 2)) *
          (2 / (P.kappa * Real.sqrt alpha)) =
        -2 * eta / (P.kappa * Real.sqrt alpha) + eta ^ 2 := by
      have hκ0 : P.kappa ≠ 0 := hκ_pos.ne'
      have hs0 : Real.sqrt alpha ≠ 0 := (by positivity : 0 < Real.sqrt alpha).ne'
      field_simp
      ring
    refine hstep2.trans (hstep3.trans_eq ?_)
    rw [← mul_assoc, halg]
  have hη_sq1' : eta ^ 2 ≤ eta / (2 * P.kappa * Real.sqrt alpha) := by
    have h1 : eta * (2 * P.kappa * Real.sqrt alpha) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp heta1
    have h2 := mul_le_mul_of_nonneg_left h1 heta0
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hξ_final : 1 - 2 * eta / (P.kappa * Real.sqrt alpha) +
      eta ^ 2 * (1 + 4 * P.kappa ^ 2 * alpha / (b : ℝ)) ≤
      1 - eta / (P.kappa * Real.sqrt alpha) := by
    have hrpow : alpha ^ ((3 : ℝ) / 2) = alpha * Real.sqrt alpha := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one, Real.sqrt_eq_rpow]
    have h2' : eta ≤ (b : ℝ) / (8 * P.kappa ^ 3 * (alpha * Real.sqrt alpha)) := by
      simpa only [hrpow] using heta2
    have hb_le : eta * (8 * P.kappa ^ 3 * (alpha * Real.sqrt alpha)) ≤ (b : ℝ) :=
      (le_div_iff₀ (by positivity)).mp h2'
    have hsα_pos : 0 < Real.sqrt alpha := by linarith
    have hmul : eta * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) ≤
        1 / (2 * P.kappa * Real.sqrt alpha) := by
      rw [mul_div_assoc', div_le_div_iff₀ hb_pos (by positivity)]
      nlinarith [show (0 : ℝ) < P.kappa * Real.sqrt alpha by positivity]
    have hη_sq2 : eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) ≤
        eta / (2 * P.kappa * Real.sqrt alpha) := by
      calc
        eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ))
            = eta * (eta * (4 * P.kappa ^ 2 * alpha / (b : ℝ))) := by ring
        _ ≤ eta * (1 / (2 * P.kappa * Real.sqrt alpha)) := mul_le_mul_of_nonneg_left hmul heta0
        _ = eta / (2 * P.kappa * Real.sqrt alpha) := by ring
    have hsum : eta ^ 2 * (1 + 4 * P.kappa ^ 2 * alpha / (b : ℝ)) ≤
        eta / (P.kappa * Real.sqrt alpha) := by
      rw [mul_add, mul_one]
      have hhalf : eta / (2 * P.kappa * Real.sqrt alpha) + eta / (2 * P.kappa * Real.sqrt alpha) =
          eta / (P.kappa * Real.sqrt alpha) := by ring
      linarith [hη_sq1', hη_sq2, hhalf]
    have htwo : 2 * eta / (P.kappa * Real.sqrt alpha) = 2 * (eta / (P.kappa * Real.sqrt alpha)) :=
      by ring
    linarith [hsum, htwo]
  have hfx : 0 ≤ P.obj xt - P.obj xStar := sub_nonneg.mpr (hxStar (Set.mem_univ xt))
  calc
    ∫ β : Batch n b, (P.obj (svrnStep P Hhat eta xtilde β xt) - P.obj xStar) ∂(uniformBatch n b)
        ≤ (P.obj xt - P.obj xStar) -
            eta * ((P.grad xt).ofLp ⬝ᵥ (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)) +
            (eta ^ 2 * P.lam / 2) * ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (P.grad xt).ofLp)‖ ^ 2 +
            (eta ^ 2 * P.lam / 2) * ∫ β : Batch n b,
              ‖WithLp.toLp 2 (Hhat⁻¹ *ᵥ (svrgGrad P β xtilde xt - P.grad xt).ofLp)‖ ^ 2
                ∂(uniformBatch n b) := by
          rw [← hg_inner]
          linarith [hint_smooth]
    _ ≤ (P.obj xt - P.obj xStar) +
          (-2 * eta / (P.kappa * Real.sqrt alpha) + eta ^ 2) * (P.obj xt - P.obj xStar) +
          eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) *
            ((P.obj xt - P.obj xStar) + (P.obj xtilde - P.obj xStar)) := by
          linarith [hdesc_combine, hnoise_int2]
    _ = (1 - 2 * eta / (P.kappa * Real.sqrt alpha) +
            eta ^ 2 * (1 + 4 * P.kappa ^ 2 * alpha / (b : ℝ))) * (P.obj xt - P.obj xStar) +
          eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) * (P.obj xtilde - P.obj xStar) := by
          ring
    _ ≤ (1 - eta / (P.kappa * Real.sqrt alpha)) * (P.obj xt - P.obj xStar) +
          eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) * (P.obj xtilde - P.obj xStar) := by
          gcongr

/-- Global expected convergence over an outer epoch of `tMax ≥ 1` inner steps under step size
$\eta = \min\{\frac{1}{2 \kappa \sqrt{\alpha}}, \frac{b}{8 \kappa^3 \alpha^{3/2}}\}$: the
expected suboptimality is bounded by $\rho' (f(\tilde{x}) - f(x^*))$ for an explicit $\rho' < 1$.
-/
theorem theorem6_global_convergence (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (htMax : 0 < tMax)
    {alpha : ℝ} {Hhat : Matrix ι ι ℝ} (hH : IsHessianApprox P alpha xtilde Hhat) :
    let eta := min (1 / (2 * P.kappa * Real.sqrt alpha))
      ((b : ℝ) / (8 * P.kappa ^ 3 * alpha ^ ((3 : ℝ) / 2)))
    let rho' := (1 / 2 : ℝ) * (1 - eta / (P.kappa * Real.sqrt alpha)) ^ tMax + 1 / 2
    rho' < 1 ∧
      ∫ ω : EpochSample n b tMax,
          (P.obj (innerIterate P Hhat eta xtilde ω tMax) - P.obj xStar)
            ∂(epochMeasure n b tMax) ≤
        rho' * (P.obj xtilde - P.obj xStar) := by
  intro eta rho'
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hα : 1 ≤ alpha := hH.1
  have hsα : 1 ≤ Real.sqrt alpha := by simpa using Real.sqrt_le_sqrt hα
  have hκ : 1 ≤ P.kappa := P.one_le_kappa
  have hκ_pos : 0 < P.kappa := P.kappa_pos
  have heta_pos : 0 < eta := lt_min (by positivity) (by positivity)
  have heta1 : eta ≤ 1 / (2 * P.kappa * Real.sqrt alpha) := min_le_left _ _
  have heta2 : eta ≤ (b : ℝ) / (8 * P.kappa ^ 3 * alpha ^ ((3 : ℝ) / 2)) := min_le_right _ _
  set c1 : ℝ := 1 - eta / (P.kappa * Real.sqrt alpha)
  have hc1_lt : c1 < 1 := by
    have : 0 < eta / (P.kappa * Real.sqrt alpha) := div_pos heta_pos (by positivity)
    linarith
  have hsα_pos : 0 < Real.sqrt alpha := by linarith
  have hc1_nn : 0 ≤ c1 := by
    have h1 : eta / (P.kappa * Real.sqrt alpha) ≤ 1 / (2 * P.kappa ^ 2 * alpha) := by
      have hle := div_le_div_of_nonneg_right heta1 (by positivity : 0 ≤ P.kappa * Real.sqrt alpha)
      refine hle.trans_eq ?_
      have hκ0 : P.kappa ≠ 0 := hκ_pos.ne'
      have hs0 : Real.sqrt alpha ≠ 0 := hsα_pos.ne'
      have hsq : Real.sqrt alpha ^ 2 = alpha := Real.sq_sqrt (by linarith)
      field_simp
      rw [hsq]
    have h2 : 1 / (2 * P.kappa ^ 2 * alpha) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le zero_lt_two ?_
      nlinarith [sq_nonneg P.kappa, show (1 : ℝ) ≤ P.kappa ^ 2 by nlinarith]
    linarith
  have hrho_lt : rho' < 1 := by
    have hpow_lt : c1 ^ tMax < 1 := pow_lt_one₀ hc1_nn hc1_lt htMax.ne'
    dsimp [rho']
    linarith
  refine ⟨hrho_lt, ?_⟩
  have hc2_le : eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) ≤ (1 / 2 : ℝ) * (1 - c1) := by
    have hrpow : alpha ^ ((3 : ℝ) / 2) = alpha * Real.sqrt alpha := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
        Real.rpow_one, Real.sqrt_eq_rpow]
    have h2' : eta ≤ (b : ℝ) / (8 * P.kappa ^ 3 * (alpha * Real.sqrt alpha)) := by
      simpa only [hrpow] using heta2
    have hb_le : eta * (8 * P.kappa ^ 3 * (alpha * Real.sqrt alpha)) ≤ (b : ℝ) :=
      (le_div_iff₀ (by positivity)).mp h2'
    have hmul : eta * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) ≤
        (1 / 2 : ℝ) * (1 / (P.kappa * Real.sqrt alpha)) := by
      rw [mul_div_assoc', show (1 / 2 : ℝ) * (1 / (P.kappa * Real.sqrt alpha)) =
          1 / (2 * P.kappa * Real.sqrt alpha) by ring, div_le_div_iff₀ hb_pos (by positivity)]
      nlinarith [show (0 : ℝ) < P.kappa * Real.sqrt alpha by positivity]
    calc
      eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ))
          = eta * (eta * (4 * P.kappa ^ 2 * alpha / (b : ℝ))) := by ring
      _ ≤ eta * ((1 / 2 : ℝ) * (1 / (P.kappa * Real.sqrt alpha))) :=
          mul_le_mul_of_nonneg_left hmul heta_pos.le
      _ = (1 / 2 : ℝ) * (1 - c1) := by dsimp [c1]; ring
  let u : ℕ → ℝ := fun k ↦
    ∫ ω : EpochSample n b tMax,
      (P.obj (innerIterate P Hhat eta xtilde ω k) - P.obj xStar) ∂(epochMeasure n b tMax)
  have hu0 : u 0 = P.obj xtilde - P.obj xStar := by
    dsimp [u]
    simp [integral_const, probReal_univ]
  have hu0_nn : 0 ≤ u 0 := by
    rw [hu0]
    exact sub_nonneg.mpr (hxStar (Set.mem_univ xtilde))
  have hrec : ∀ k < tMax, u (k + 1) ≤ c1 * u k + (1 / 2 : ℝ) * (1 - c1) * u 0 := by
    intro k hk
    have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ P.obj x - P.obj xStar) :=
      P.obj_contDiff.continuous.sub continuous_const
    have hce := condExp_innerIterate_step P Hhat eta xtilde (b := b) hk _ hcont
    have hpt : (fun ω : EpochSample n b tMax ↦
          ∫ β : Batch n b, (P.obj (svrnStep P Hhat eta xtilde β
            (innerIterate P Hhat eta xtilde ω k)) - P.obj xStar) ∂(uniformBatch n b)) ≤
        fun ω ↦ c1 * (P.obj (innerIterate P Hhat eta xtilde ω k) - P.obj xStar) +
          eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) * (P.obj xtilde - P.obj xStar) :=
      fun ω ↦ theorem6_global_step P hxStar hb hH heta_pos.le heta1 heta2
    calc
      u (k + 1)
          = ∫ ω, (epochMeasure n b tMax)[
              fun ω' ↦ P.obj (innerIterate P Hhat eta xtilde ω' (k + 1)) - P.obj xStar |
                epochFiltration n b tMax k] ω ∂(epochMeasure n b tMax) :=
            (integral_condExp ((epochFiltration n b tMax).le k)).symm
      _ = ∫ ω, ∫ β : Batch n b, (P.obj (svrnStep P Hhat eta xtilde β
            (innerIterate P Hhat eta xtilde ω k)) - P.obj xStar) ∂(uniformBatch n b)
            ∂(epochMeasure n b tMax) := integral_congr_ae hce
      _ ≤ ∫ ω, (c1 * (P.obj (innerIterate P Hhat eta xtilde ω k) - P.obj xStar) +
            eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) * (P.obj xtilde - P.obj xStar))
            ∂(epochMeasure n b tMax) :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = c1 * u k + eta ^ 2 * (4 * P.kappa ^ 2 * alpha / (b : ℝ)) * u 0 := by
          rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul, hu0]
      _ ≤ c1 * u k + (1 / 2 : ℝ) * (1 - c1) * u 0 := by
          gcongr
  have hind : ∀ k, k ≤ tMax → u k ≤ ((1 / 2 : ℝ) * c1 ^ k + 1 / 2) * u 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      linarith
    | succ k ih =>
      have hk' : k < tMax := Nat.lt_of_succ_le hk
      have ihk := ih hk'.le
      have hr := hrec k hk'
      calc
        u (k + 1) ≤ c1 * (((1 / 2 : ℝ) * c1 ^ k + 1 / 2) * u 0) + (1 / 2 : ℝ) * (1 - c1) * u 0 :=
            hr.trans (add_le_add (mul_le_mul_of_nonneg_left ihk hc1_nn) le_rfl)
        _ = ((1 / 2 : ℝ) * c1 ^ (k + 1) + 1 / 2) * u 0 := by ring
  simpa only [u, hu0] using hind tMax le_rfl

/-- Strict contraction form of `theorem6_global_convergence` when `xtilde ≠ xStar` and `b ≤ n`
with `tMax = n / b`. -/
theorem theorem6_global_convergence_strict (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    (hne : xtilde ≠ xStar) {b : ℕ} (hb : 0 < b) (hbn : b ≤ n)
    {alpha : ℝ} {Hhat : Matrix ι ι ℝ} (hH : IsHessianApprox P alpha xtilde Hhat) :
    let eta := min (1 / (2 * P.kappa * Real.sqrt alpha))
      ((b : ℝ) / (8 * P.kappa ^ 3 * alpha ^ ((3 : ℝ) / 2)))
    ∃ rho'' < 1,
      ∫ ω : EpochSample n b (n / b),
          (P.obj (innerIterate P Hhat eta xtilde ω (n / b)) - P.obj xStar)
            ∂(epochMeasure n b (n / b)) <
        rho'' * (P.obj xtilde - P.obj xStar) := by
  intro eta
  have htMax : 0 < n / b := Nat.div_pos hbn hb
  obtain ⟨hrho_lt, hle⟩ := theorem6_global_convergence P hxStar hb htMax hH
  set rho' := (1 / 2 : ℝ) * (1 - eta / (P.kappa * Real.sqrt alpha)) ^ (n / b) + 1 / 2
  have hu0_pos : 0 < P.obj xtilde - P.obj xStar := by
    have hgrad_xStar : P.grad xStar = 0 := P.obj_hasLipschitzGrad.grad_eq_zero_of_isMin hxStar
    have hsc := P.obj_strongConvex.add_inner_add_half_le_of_hasFDerivAt
      (P.obj_hasLipschitzGrad.hasFDerivAt xStar) xtilde
    rw [hgrad_xStar, inner_zero_left, add_zero] at hsc
    have hnorm_pos : 0 < ‖xtilde - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hquad_pos : 0 < P.mu / 2 * ‖xtilde - xStar‖ ^ 2 :=
      mul_pos (div_pos P.hmu_pos zero_lt_two) (sq_pos_of_pos hnorm_pos)
    linarith
  refine ⟨(rho' + 1) / 2, by linarith, ?_⟩
  refine hle.trans_lt ?_
  have hr_lt : rho' < (rho' + 1) / 2 := by linarith
  exact mul_lt_mul_of_pos_right hr_lt hu0_pos

end GlobalConvergence

end Papers.arxiv_2404_14758
