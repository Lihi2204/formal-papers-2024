module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yinjun Wang, Haixiang Lan, and Yinyu Ye, "A Tuning-Free Primal-Dual Splitting Algorithm for
Large-Scale Semidefinite Programming", arXiv:2402.00311, https://arxiv.org/abs/2402.00311.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_00311.Defs

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of Generic Adaptive PDHG for Semidefinite Programming (Theorem 2.1)

Formalization of the convergence theorem for Generic Adaptive PDHG (Algorithm 1,
`pdhgSeq`) from Section 2.2 of Wang, Lan, and Ye,
*A Tuning-Free Primal-Dual Splitting Algorithm for Large-Scale Semidefinite Programming*
(`arXiv:2402.00311`):

1. **Primal–dual Lyapunov metric and one-step descent**: `pdhgLyapunov A R α X y X* y*`,
   two-sided coercivity relative to the weighted squared norm under $0 < R$ and
   $R \lVert \mathcal{A} \rVert_{\mathrm{op}}^2 < 1$, and one-step quasi-Fejér inequality along
   `pdhgSeq`.
2. **Convergence of Generic Adaptive PDHG (`theorem_pdhg4sdp`)**: under
   $\alpha_k \in [\alpha_{\min}, \alpha_{\max}]$ ($0 < \alpha_{\min}$),
   $\sum_{k} \lvert \alpha_{k+1} - \alpha_k \rvert < \infty$, $\theta_k = \alpha_k / \alpha_{k-1}$
   ($k \ge 1$), $\alpha_k \beta_k = R$ with $0 < R$ and
   $R \lambda_{\max}(\mathcal{A}^T \mathcal{A}) < 1$, and existence of a KKT pair, the iterates
   `(X k, y k) = pdhgSeq A b C α β θ X₀ y₀ k` converge (both strongly and weakly) to a primal–dual
   KKT pair `(X*, y*)` satisfying `IsSdpKktPair A b C X* y*` and `IsSdpSubdiffKkt A b C X*`.
3. **Vanilla constant-stepsize specialization**: specialization to $\theta_k = 1$,
   $\alpha_k = \alpha$, $\beta_k = \beta$ (Souto et al., 2022).

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `Papers.arxiv_2402_00311`:

- `pdhgLyapunov`, `pdhgLyapunov_def`, `pdhgLyapunov_nonneg`, `pdhgLyapunov_bounds`,
  `pdhgLyapunov_step_le`.
- `theorem_pdhg4sdp`, `theorem_pdhg4sdp_weak`, `theorem_pdhg4sdp_constant`.

## Source correspondence

- `Algm_Conv.tex`: Algorithm 1 (lines 67–80),
  constant-stepsize reduction ($\theta_k \equiv 1$, lines 26–30), and Theorem 2.1
  (lines 82–89).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_00311

section PDHGLyapunov

variable {n m : ℕ}

/-- Positive-definite primal–dual Lyapunov energy
$$V(\alpha, X, y; X^*, y^*) = \frac{1}{2\alpha} \lVert X - X^* \rVert_F^2 +
  \frac{\alpha}{2 R} \lVert y - y^* \rVert_2^2 - \langle y - y^*, \mathcal{A}(X - X^*) \rangle$$
used to prove convergence of Generic Adaptive PDHG. -/
noncomputable def pdhgLyapunov (A : Fin m → Matrix.SymmFrobenius (Fin n)) (R α : ℝ)
    (X : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (XStar : Matrix.SymmFrobenius (Fin n)) (yStar : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (2 * α)⁻¹ * ‖X - XStar‖ ^ 2 + α / (2 * R) * ‖y - yStar‖ ^ 2 -
    inner ℝ (y - yStar) (sdpForwardOp A (X - XStar))

/-- Definitional formula for `pdhgLyapunov`. -/
theorem pdhgLyapunov_def (A : Fin m → Matrix.SymmFrobenius (Fin n)) (R α : ℝ)
    (X : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (XStar : Matrix.SymmFrobenius (Fin n)) (yStar : EuclideanSpace ℝ (Fin m)) :
    pdhgLyapunov A R α X y XStar yStar =
      (2 * α)⁻¹ * ‖X - XStar‖ ^ 2 + α / (2 * R) * ‖y - yStar‖ ^ 2 -
        inner ℝ (y - yStar) (sdpForwardOp A (X - XStar)) := by rfl

private lemma inner_sub_sdpForwardOp_le {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    (dX : Matrix.SymmFrobenius (Fin n)) (dy : EuclideanSpace ℝ (Fin m)) :
    |inner ℝ dy (sdpForwardOp A dX)| ≤
      Real.sqrt (R * sdpOpNormSq A) *
        ((2 * α)⁻¹ * ‖dX‖ ^ 2 + α / (2 * R) * ‖dy‖ ^ 2) := by
  set ρ := Real.sqrt (R * sdpOpNormSq A)
  have hcs := abs_real_inner_le_norm dy (sdpForwardOp A dX)
  have hnorm : ‖sdpForwardOp A dX‖ ≤ Real.sqrt (sdpOpNormSq A) * ‖dX‖ := by
    have hsq : ‖sdpForwardOp A dX‖ ^ 2 ≤ (Real.sqrt (sdpOpNormSq A) * ‖dX‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sdpOpNormSq_nonneg A)]
      exact norm_sdpForwardOp_sq_le A dX
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq
  have hprod : ‖dy‖ * ‖sdpForwardOp A dX‖ ≤
      ρ * ((Real.sqrt α)⁻¹ * ‖dX‖ * (Real.sqrt (α / R) * ‖dy‖)) := by
    have hρ_eq : ρ = Real.sqrt R * Real.sqrt (sdpOpNormSq A) :=
      Real.sqrt_mul hR.le (sdpOpNormSq A)
    have hcancel : Real.sqrt R * (Real.sqrt α)⁻¹ * Real.sqrt (α / R) = 1 := by
      rw [Real.sqrt_div hα.le R]
      have hR0 : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
      have hα0 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      field_simp [hR0, hα0]
    have hle : ‖dy‖ * ‖sdpForwardOp A dX‖ ≤
        ‖dy‖ * (Real.sqrt (sdpOpNormSq A) * ‖dX‖) :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg dy)
    refine hle.trans_eq ?_
    rw [hρ_eq]
    calc ‖dy‖ * (Real.sqrt (sdpOpNormSq A) * ‖dX‖)
        = Real.sqrt (sdpOpNormSq A) * (Real.sqrt R * (Real.sqrt α)⁻¹ * Real.sqrt (α / R)) *
            ‖dX‖ * ‖dy‖ := by rw [hcancel]; ring
      _ = Real.sqrt R * Real.sqrt (sdpOpNormSq A) *
            ((Real.sqrt α)⁻¹ * ‖dX‖ * (Real.sqrt (α / R) * ‖dy‖)) := by ring
  have hyoung : (Real.sqrt α)⁻¹ * ‖dX‖ * (Real.sqrt (α / R) * ‖dy‖) ≤
      (2 * α)⁻¹ * ‖dX‖ ^ 2 + α / (2 * R) * ‖dy‖ ^ 2 := by
    have ha : ((Real.sqrt α)⁻¹ * ‖dX‖) ^ 2 = α⁻¹ * ‖dX‖ ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hα.le]
    have hb : (Real.sqrt (α / R) * ‖dy‖) ^ 2 = α / R * ‖dy‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hα.le hR.le)]
    have h2ab : 2 * ((Real.sqrt α)⁻¹ * ‖dX‖ * (Real.sqrt (α / R) * ‖dy‖)) ≤
        ((Real.sqrt α)⁻¹ * ‖dX‖) ^ 2 + (Real.sqrt (α / R) * ‖dy‖) ^ 2 := by
      rw [← mul_assoc]
      exact two_mul_le_add_sq _ _
    rw [ha, hb] at h2ab
    have hhalf : (2 * α)⁻¹ * ‖dX‖ ^ 2 + α / (2 * R) * ‖dy‖ ^ 2 =
        (1 / 2 : ℝ) * (α⁻¹ * ‖dX‖ ^ 2 + α / R * ‖dy‖ ^ 2) := by ring
    linarith
  exact hcs.trans (hprod.trans (mul_le_mul_of_nonneg_left hyoung (Real.sqrt_nonneg _)))

/-- Two-sided quadratic equivalence between `pdhgLyapunov` and the weighted squared error
$(2\alpha)^{-1}\lVert X - X^* \rVert_F^2 + \frac{\alpha}{2R}\lVert y - y^* \rVert_2^2$. -/
theorem pdhgLyapunov_bounds {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    (X XStar : Matrix.SymmFrobenius (Fin n)) (y yStar : EuclideanSpace ℝ (Fin m)) :
    let ρ := Real.sqrt (R * sdpOpNormSq A)
    let Q := (2 * α)⁻¹ * ‖X - XStar‖ ^ 2 + α / (2 * R) * ‖y - yStar‖ ^ 2
    (1 - ρ) * Q ≤ pdhgLyapunov A R α X y XStar yStar ∧
      pdhgLyapunov A R α X y XStar yStar ≤ (1 + ρ) * Q := by
  dsimp only
  have hbound := inner_sub_sdpForwardOp_le (A := A) hR hα (X - XStar) (y - yStar)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbound
  rw [pdhgLyapunov_def]
  exact ⟨by linarith, by linarith⟩

/-- Nonnegativity of `pdhgLyapunov` whenever `0 < R`, `0 < α`, and `R * sdpOpNormSq A ≤ 1`. -/
theorem pdhgLyapunov_nonneg {A : Fin m → Matrix.SymmFrobenius (Fin n)}
    {R α : ℝ} (hR : 0 < R) (hRA : R * sdpOpNormSq A ≤ 1) (hα : 0 < α)
    (X XStar : Matrix.SymmFrobenius (Fin n)) (y yStar : EuclideanSpace ℝ (Fin m)) :
    0 ≤ pdhgLyapunov A R α X y XStar yStar := by
  have h1 := (pdhgLyapunov_bounds (A := A) hR hα X XStar y yStar).1
  have hρ : Real.sqrt (R * sdpOpNormSq A) ≤ 1 := Real.sqrt_le_one.mpr hRA
  have hQ : 0 ≤ (2 * α)⁻¹ * ‖X - XStar‖ ^ 2 + α / (2 * R) * ‖y - yStar‖ ^ 2 := by positivity
  exact le_trans (mul_nonneg (sub_nonneg.mpr hρ) hQ) h1

/-- One-step descent identity / inequality for `pdhgStep` at any KKT pair `(XStar, yStar)`. -/
theorem pdhgLyapunov_step_le
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {R α β θ : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hR_eq : α * β = R)
    {XStar : Matrix.SymmFrobenius (Fin n)} {yStar : EuclideanSpace ℝ (Fin m)}
    (hkkt : IsSdpKktPair A b C XStar yStar)
    (X : Matrix.SymmFrobenius (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    let st := pdhgStep A b C α β θ X y
    pdhgLyapunov A R α st.1 st.2 XStar yStar ≤
      pdhgLyapunov A R α X y XStar yStar -
        ((2 * α)⁻¹ * ‖st.1 - X‖ ^ 2 + α / (2 * R) * ‖st.2 - y‖ ^ 2 -
          inner ℝ (st.2 - y) (sdpForwardOp A (st.1 - X))) +
        (θ - 1) * inner ℝ (st.2 - yStar) (sdpForwardOp A (st.1 - X)) := by
  intro st
  have hkkt' := isSdpKktPair_iff.mp hkkt
  have hβ_pos : 0 < β := by
    have hmul : 0 < α * β := hR_eq ▸ hR
    exact pos_of_mul_pos_right hmul hα.le
  have hβ_inv : β⁻¹ = α / R := by
    rw [← hR_eq, div_mul_eq_div_div, div_self hα.ne', one_div]
  have hX_proj : st.1 = (ProperCone.psdCone (Fin n)).proj (X - α • (sdpAdjointOp A y + C)) :=
    pdhgStep_fst A b C α β θ X y
  have hX_mem : st.1 ∈ ProperCone.psdCone (Fin n) := by
    rw [hX_proj]
    exact ProperCone.proj_mem (ProperCone.psdCone (Fin n)) _
  have hvar := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
    (ProperCone.psdCone (Fin n)).nonempty (ProperCone.psdCone (Fin n)).isClosed
    (ProperCone.psdCone (Fin n)).convex (X - α • (sdpAdjointOp A y + C))
  rw [VariationalAnalysis.nearestPointProj_properCone_eq_proj, ← hX_proj] at hvar
  have hvar_kkt : inner ℝ (X - α • (sdpAdjointOp A y + C) - st.1) (XStar - st.1) ≤ 0 :=
    (VariationalAnalysis.mem_convexNormalCone_iff.mp hvar).2 XStar hkkt'.1
  have hkkt_ineq : 0 ≤ inner ℝ (C + sdpAdjointOp A yStar) (st.1 - XStar) := by
    rw [inner_sub_right, hkkt'.2.2.2, sub_zero]
    exact ProperCone.inner_nonneg_of_mem_psdCone hkkt'.2.2.1 hX_mem
  have hprimal_raw : 0 ≤ inner ℝ (st.1 - X) (XStar - st.1) +
      α * inner ℝ (y - yStar) (sdpForwardOp A (XStar - st.1)) := by
    have h1 : 0 ≤ inner ℝ (st.1 - X + α • (sdpAdjointOp A y + C)) (XStar - st.1) := by
      have heq : -(X - α • (sdpAdjointOp A y + C) - st.1) =
          st.1 - X + α • (sdpAdjointOp A y + C) := by abel
      rw [← heq, inner_neg_left, neg_nonneg]
      exact hvar_kkt
    have h2 : 0 ≤ α * inner ℝ (C + sdpAdjointOp A yStar) (st.1 - XStar) :=
      mul_nonneg hα.le hkkt_ineq
    have h3 : inner ℝ (st.1 - X + α • (sdpAdjointOp A y + C)) (XStar - st.1) +
        α * inner ℝ (C + sdpAdjointOp A yStar) (st.1 - XStar) =
        inner ℝ (st.1 - X) (XStar - st.1) +
          α * inner ℝ (y - yStar) (sdpForwardOp A (XStar - st.1)) := by
      have hy_adj : inner ℝ (sdpAdjointOp A y) (XStar - st.1) =
          inner ℝ y (sdpForwardOp A (XStar - st.1)) :=
        (real_inner_comm _ _).trans
          ((inner_sdpForwardOp_eq_inner_sdpAdjointOp A (XStar - st.1) y).symm.trans
            (real_inner_comm _ _))
      have hys_adj : inner ℝ (sdpAdjointOp A yStar) (st.1 - XStar) =
          -inner ℝ yStar (sdpForwardOp A (XStar - st.1)) := by
        rw [show st.1 - XStar = -(XStar - st.1) by abel, inner_neg_right]
        congr 1
        exact (real_inner_comm _ _).trans
          ((inner_sdpForwardOp_eq_inner_sdpAdjointOp A (XStar - st.1) yStar).symm.trans
            (real_inner_comm _ _))
      have hC_neg : inner ℝ C (st.1 - XStar) = -inner ℝ C (XStar - st.1) := by
        rw [show st.1 - XStar = -(XStar - st.1) by abel, inner_neg_right]
      rw [inner_add_left, real_inner_smul_left, inner_add_left, inner_add_left,
        hy_adj, hys_adj, hC_neg, inner_sub_left y yStar]
      ring
    linarith
  have hprimal :
      (2 * α)⁻¹ * ‖st.1 - XStar‖ ^ 2 - (2 * α)⁻¹ * ‖X - XStar‖ ^ 2 +
        (2 * α)⁻¹ * ‖st.1 - X‖ ^ 2 - inner ℝ (y - yStar) (sdpForwardOp A (XStar - st.1)) ≤ 0 := by
    have hdiv : 0 ≤ α⁻¹ * inner ℝ (st.1 - X) (XStar - st.1) +
        inner ℝ (y - yStar) (sdpForwardOp A (XStar - st.1)) := by
      have hmul := mul_nonneg (inv_nonneg.mpr hα.le) hprimal_raw
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hmul
    have hid : 2 * inner ℝ (st.1 - X) (XStar - st.1) =
        ‖X - XStar‖ ^ 2 - ‖st.1 - XStar‖ ^ 2 - ‖st.1 - X‖ ^ 2 := by
      have hsub1 : st.1 - X = (st.1 - XStar) - (X - XStar) := by abel
      have h1 : inner ℝ (st.1 - X) (XStar - st.1) =
          -‖st.1 - XStar‖ ^ 2 + inner ℝ (X - XStar) (st.1 - XStar) := by
        rw [hsub1, inner_sub_left, show XStar - st.1 = -(st.1 - XStar) by abel,
          inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq]
        ring
      have hsq : ‖st.1 - X‖ ^ 2 =
          ‖st.1 - XStar‖ ^ 2 - 2 * inner ℝ (X - XStar) (st.1 - XStar) + ‖X - XStar‖ ^ 2 := by
        rw [hsub1, norm_sub_sq_real, real_inner_comm]
      linarith
    have hdiv' : α⁻¹ * inner ℝ (st.1 - X) (XStar - st.1) =
        (2 * α)⁻¹ * (‖X - XStar‖ ^ 2 - ‖st.1 - XStar‖ ^ 2 - ‖st.1 - X‖ ^ 2) := by
      rw [← hid]
      ring
    rw [hdiv'] at hdiv
    linarith [show (2 * α)⁻¹ * (‖X - XStar‖ ^ 2 - ‖st.1 - XStar‖ ^ 2 - ‖st.1 - X‖ ^ 2) =
      (2 * α)⁻¹ * ‖X - XStar‖ ^ 2 - (2 * α)⁻¹ * ‖st.1 - XStar‖ ^ 2 -
        (2 * α)⁻¹ * ‖st.1 - X‖ ^ 2 by ring]
  have hdual_eq : β⁻¹ • (st.2 - y) =
      sdpForwardOp A (st.1 - XStar) + θ • sdpForwardOp A (st.1 - X) := by
    rw [pdhgStep_snd, add_sub_cancel_left, inv_smul_smul₀ hβ_pos.ne', map_add, map_smul,
      map_sub, map_sub, hkkt'.2.1]
    abel
  have hdual_inner : inner ℝ (β⁻¹ • (st.2 - y)) (yStar - st.2) =
      inner ℝ (sdpForwardOp A (st.1 - XStar)) (yStar - st.2) +
        θ * inner ℝ (sdpForwardOp A (st.1 - X)) (yStar - st.2) := by
    rw [hdual_eq, inner_add_left, real_inner_smul_left]
  have hdual_id : α / (2 * R) * (‖y - yStar‖ ^ 2 - ‖st.2 - yStar‖ ^ 2 - ‖st.2 - y‖ ^ 2) +
      inner ℝ (st.2 - yStar) (sdpForwardOp A (st.1 - XStar)) +
      θ * inner ℝ (st.2 - yStar) (sdpForwardOp A (st.1 - X)) = 0 := by
    have h2 : 2 * inner ℝ (st.2 - y) (yStar - st.2) =
        ‖y - yStar‖ ^ 2 - ‖st.2 - yStar‖ ^ 2 - ‖st.2 - y‖ ^ 2 := by
      have hsub2 : st.2 - y = (st.2 - yStar) - (y - yStar) := by abel
      have h1 : inner ℝ (st.2 - y) (yStar - st.2) =
          -‖st.2 - yStar‖ ^ 2 + inner ℝ (y - yStar) (st.2 - yStar) := by
        rw [hsub2, inner_sub_left, show yStar - st.2 = -(st.2 - yStar) by abel,
          inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq]
        ring
      have hsq : ‖st.2 - y‖ ^ 2 =
          ‖st.2 - yStar‖ ^ 2 - 2 * inner ℝ (y - yStar) (st.2 - yStar) + ‖y - yStar‖ ^ 2 := by
        rw [hsub2, norm_sub_sq_real, real_inner_comm]
      linarith
    have hL : inner ℝ (β⁻¹ • (st.2 - y)) (yStar - st.2) =
        α / (2 * R) * (‖y - yStar‖ ^ 2 - ‖st.2 - yStar‖ ^ 2 - ‖st.2 - y‖ ^ 2) := by
      rw [real_inner_smul_left, hβ_inv, ← h2]
      ring
    have hR1 : inner ℝ (sdpForwardOp A (st.1 - XStar)) (yStar - st.2) =
        -inner ℝ (st.2 - yStar) (sdpForwardOp A (st.1 - XStar)) := by
      rw [show yStar - st.2 = -(st.2 - yStar) by abel, inner_neg_right,
        real_inner_comm (st.2 - yStar)]
    have hR2 : inner ℝ (sdpForwardOp A (st.1 - X)) (yStar - st.2) =
        -inner ℝ (st.2 - yStar) (sdpForwardOp A (st.1 - X)) := by
      rw [show yStar - st.2 = -(st.2 - yStar) by abel, inner_neg_right,
        real_inner_comm (st.2 - yStar)]
    rw [hL, hR1, hR2] at hdual_inner
    linarith
  have hcross :
      inner ℝ (y - yStar) (sdpForwardOp A (XStar - st.1)) +
        inner ℝ (st.2 - yStar) (sdpForwardOp A (st.1 - XStar)) +
        θ * inner ℝ (st.2 - yStar) (sdpForwardOp A (st.1 - X)) =
      inner ℝ (st.2 - yStar) (sdpForwardOp A (st.1 - XStar)) -
        inner ℝ (y - yStar) (sdpForwardOp A (X - XStar)) +
        inner ℝ (st.2 - y) (sdpForwardOp A (st.1 - X)) +
        (θ - 1) * inner ℝ (st.2 - yStar) (sdpForwardOp A (st.1 - X)) := by
    have hX1 : XStar - st.1 = (XStar - X) - (st.1 - X) := by abel
    have hX2 : XStar - X = -(X - XStar) := by abel
    have hy1 : st.2 - yStar = (st.2 - y) + (y - yStar) := by abel
    rw [hX1, map_sub, hX2, map_neg, inner_sub_right, inner_neg_right]
    have hy2 : inner ℝ (st.2 - yStar) (sdpForwardOp A (st.1 - X)) =
        inner ℝ (st.2 - y) (sdpForwardOp A (st.1 - X)) +
          inner ℝ (y - yStar) (sdpForwardOp A (st.1 - X)) := by
      rw [hy1, inner_add_left]
    linarith
  rw [pdhgLyapunov_def, pdhgLyapunov_def]
  rw [mul_sub, mul_sub] at hdual_id
  linarith [hprimal, hdual_id, hcross]

end PDHGLyapunov

section TheoremPDHG4SDP

variable {n m : ℕ}

private lemma summable_abs_sub_one_of_summable {α : ℕ → ℝ} {αMin αMax : ℝ}
    (hαMin : 0 < αMin) (hα_Icc : ∀ k, α k ∈ Set.Icc αMin αMax)
    (hα_var : Summable (fun k ↦ |α (k + 1) - α k|)) :
    Summable (fun k ↦ |α (k + 1) / α k - 1|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hα_var.div_const αMin)
  have hk_pos : 0 < α k := hαMin.trans_le (hα_Icc k).1
  rw [show α (k + 1) / α k - 1 = (α (k + 1) - α k) / α k by field_simp [hk_pos.ne'],
    abs_div, abs_of_pos hk_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hαMin (hα_Icc k).1

private lemma tendsto_of_summable_abs_diff' {α : ℕ → ℝ} {αMin αMax : ℝ}
    (hα_Icc : ∀ k, α k ∈ Set.Icc αMin αMax)
    (hα_var : Summable (fun k ↦ |α (k + 1) - α k|)) :
    ∃ αLim ∈ Set.Icc αMin αMax, Tendsto α atTop (𝓝 αLim) := by
  have hsum : Summable (fun k ↦ α (k + 1) - α k) := hα_var.of_norm
  have hlim_sum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (α (k + 1) - α k)) atTop
      (𝓝 (∑' k, (α (k + 1) - α k))) := hsum.hasSum.tendsto_sum_nat
  have hlim : Tendsto α atTop (𝓝 (α 0 + ∑' k, (α (k + 1) - α k))) := by
    have hconst : Tendsto (fun N ↦ α 0 + ∑ k ∈ Finset.range N, (α (k + 1) - α k)) atTop
        (𝓝 (α 0 + ∑' k, (α (k + 1) - α k))) := tendsto_const_nhds.add hlim_sum
    refine hconst.congr fun N ↦ ?_
    rw [Finset.sum_range_sub α N, add_sub_cancel]
  exact ⟨_, isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hα_Icc), hlim⟩

private lemma pdhg_lyapunov_tail_properties
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {α β θ : ℕ → ℝ} {αMin αMax R : ℝ}
    (hαMin : 0 < αMin) (hα_Icc : ∀ k, α k ∈ Set.Icc αMin αMax)
    (hα_var : Summable (fun k ↦ |α (k + 1) - α k|))
    (hθ : ∀ k ≥ 1, θ k = α k / α (k - 1))
    (hR : 0 < R) (hRA : R * sdpOpNormSq A < 1) (hR_eq : ∀ k, α k * β k = R)
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m))
    (hkkt_ex : ∃ XStar yStar, IsSdpKktPair A b C XStar yStar) :
    let seq := pdhgSeq A b C α β θ X₀ y₀
    (∀ XStar yStar, IsSdpKktPair A b C XStar yStar →
      ∃ L ≥ 0, Tendsto (fun k ↦ pdhgLyapunov A R (α k) (seq k).1 (seq k).2 XStar yStar)
        atTop (𝓝 L)) ∧
    Bornology.IsBounded (Set.range (fun k ↦ (seq k).1)) ∧
    Bornology.IsBounded (Set.range (fun k ↦ (seq k).2)) ∧
    Tendsto (fun k ↦ (seq (k + 1)).1 - (seq k).1) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ (seq (k + 1)).2 - (seq k).2) atTop (𝓝 0) := by
  intro seq
  set ρ : ℝ := Real.sqrt (R * sdpOpNormSq A)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ_lt : ρ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (mul_nonneg hR.le (sdpOpNormSq_nonneg A)) hRA
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hα_pos : ∀ k, 0 < α k := fun k ↦ hαMin.trans_le (hα_Icc k).1
  let eθ : ℕ → ℝ := fun k ↦ |α (k + 1) / α k - 1|
  have heθ_sum : Summable eθ := summable_abs_sub_one_of_summable hαMin hα_Icc hα_var
  have heθ_lim : Tendsto eθ atTop (𝓝 0) := heθ_sum.tendsto_atTop_zero
  let eα : ℕ → ℝ := fun k ↦ |α (k + 1) - α k| / αMin
  have heα_sum : Summable eα := hα_var.div_const αMin
  have heα_lim : Tendsto eα atTop (𝓝 0) := heα_sum.tendsto_atTop_zero
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((tendsto_order.mp heθ_lim).2
    (min (1 / 2) ((1 - ρ) / 2)) (lt_min (by norm_num) (by linarith)))
  have hK₁' : ∀ k ≥ K₁, eθ k * ρ ≤ (1 - ρ) / 2 ∧ eθ k * ρ / (1 - ρ) ≤ 1 / 2 := fun k hk ↦ by
    have hlt := hK₁ k hk
    have hle1 : eθ k ≤ 1 / 2 := (hlt.trans_le (min_le_left _ _)).le
    have hle2 : eθ k ≤ (1 - ρ) / 2 := (hlt.trans_le (min_le_right _ _)).le
    have hρ_le1 : ρ ≤ 1 := hρ_lt.le
    refine ⟨?_, ?_⟩
    · calc eθ k * ρ ≤ eθ k * 1 := mul_le_mul_of_nonneg_left hρ_le1 (abs_nonneg _)
        _ = eθ k := mul_one _
        _ ≤ (1 - ρ) / 2 := hle2
    · rw [div_le_iff₀ h1mρ]
      calc eθ k * ρ ≤ (1 - ρ) / 2 := by nlinarith [abs_nonneg (α (k + 1) / α k - 1)]
        _ = 1 / 2 * (1 - ρ) := by ring
  let K : ℕ := max 1 (K₁ + 1)
  have hK_step : ∀ XStar yStar, IsSdpKktPair A b C XStar yStar →
      let V : ℕ → ℝ := fun k ↦
        pdhgLyapunov A R (α (k + K)) (seq (k + K)).1 (seq (k + K)).2 XStar yStar
      let d : ℕ → ℝ := fun k ↦
        (1 - ρ) / 2 *
          ((2 * α (k + K))⁻¹ * ‖(seq (k + K + 1)).1 - (seq (k + K)).1‖ ^ 2 +
            α (k + K) / (2 * R) * ‖(seq (k + K + 1)).2 - (seq (k + K)).2‖ ^ 2)
      let γ : ℕ → ℝ := fun k ↦
        2 * (eθ (k + K - 1) * ρ / (1 - ρ) + eα (k + K) / (1 - ρ))
      (∀ k, 0 ≤ V k) ∧ (∀ k, 0 ≤ γ k) ∧ (∀ k, 0 ≤ d k) ∧
      (∀ k, V (k + 1) ≤ (1 + γ k) * V k - d k + 0) ∧ Summable γ := by
    intro XStar yStar hkkt V d γ
    have hV_nn : ∀ k, 0 ≤ V k := fun k ↦
      pdhgLyapunov_nonneg hR hRA.le (hα_pos (k + K)) _ _ _ _
    have hγ_nn : ∀ k, 0 ≤ γ k := fun k ↦ by
      dsimp only [γ, eθ, eα]
      positivity
    have hd_nn : ∀ k, 0 ≤ d k := fun k ↦ by
      dsimp only [d]
      have ha := hα_pos (k + K)
      positivity
    have hγ_sum : Summable γ := by
      have h1 : Summable (fun k ↦ eθ (k + K - 1) * ρ / (1 - ρ)) := by
        have hs := ((summable_nat_add_iff (K - 1)).mpr heθ_sum).mul_right ρ |>.div_const (1 - ρ)
        refine hs.congr fun k ↦ ?_
        have hk1 : k + K - 1 = k + (K - 1) := by have := le_max_left 1 (K₁ + 1); omega
        rw [hk1]
      have h2 : Summable (fun k ↦ eα (k + K) / (1 - ρ)) :=
        ((summable_nat_add_iff K).mpr heα_sum).div_const (1 - ρ)
      exact (h1.add h2).mul_left 2
    have hrec : ∀ k, V (k + 1) ≤ (1 + γ k) * V k - d k + 0 := fun k ↦ by
      set t := k + K
      have ht1 : 1 ≤ t := le_trans (le_max_left 1 (K₁ + 1)) (Nat.le_add_left K k)
      have htm1_ge : K₁ ≤ t - 1 := by
        have hK1 : K₁ + 1 ≤ K := le_max_right 1 (K₁ + 1)
        omega
      have ht_ge : K₁ ≤ t := le_trans htm1_ge (Nat.sub_le t 1)
      have hst : seq (t + 1) =
          pdhgStep A b C (α t) (β t) (θ t) (seq t).1 (seq t).2 :=
        pdhgSeq_succ A b C α β θ X₀ y₀ t
      have hstep_le := pdhgLyapunov_step_le hR (hα_pos t) (hR_eq t) hkkt
        (seq t).1 (seq t).2 (θ := θ t)
      rw [← hst] at hstep_le
      set Vmid := pdhgLyapunov A R (α t) (seq (t + 1)).1 (seq (t + 1)).2 XStar yStar
      set Qnext := (2 * α t)⁻¹ * ‖(seq (t + 1)).1 - XStar‖ ^ 2 +
        α t / (2 * R) * ‖(seq (t + 1)).2 - yStar‖ ^ 2
      set Qdiff := (2 * α t)⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖ ^ 2 +
        α t / (2 * R) * ‖(seq (t + 1)).2 - (seq t).2‖ ^ 2
      have hQnext_nn : 0 ≤ Qnext := by have := hα_pos t; positivity
      have hQdiff_nn : 0 ≤ Qdiff := by have := hα_pos t; positivity
      have hVmid_bd := pdhgLyapunov_bounds (A := A) hR (hα_pos t)
        (seq (t + 1)).1 XStar (seq (t + 1)).2 yStar
      have hD_bd := inner_sub_sdpForwardOp_le (A := A) hR (hα_pos t)
        ((seq (t + 1)).1 - (seq t).1) ((seq (t + 1)).2 - (seq t).2)
      have hD_ge : (1 - ρ) * Qdiff ≤
          Qdiff - inner ℝ ((seq (t + 1)).2 - (seq t).2)
            (sdpForwardOp A ((seq (t + 1)).1 - (seq t).1)) := by
        linarith [(abs_le.mp hD_bd).2]
      have hcross_bd : (θ t - 1) *
          inner ℝ ((seq (t + 1)).2 - yStar) (sdpForwardOp A ((seq (t + 1)).1 - (seq t).1)) ≤
          eθ (t - 1) * ρ * (Qnext + Qdiff) := by
        have hθ_eq : |θ t - 1| = eθ (t - 1) := by
          dsimp only [eθ]
          rw [hθ t ht1, show t - 1 + 1 = t by omega]
        have hcs := abs_real_inner_le_norm ((seq (t + 1)).2 - yStar)
          (sdpForwardOp A ((seq (t + 1)).1 - (seq t).1))
        have hnormA : ‖sdpForwardOp A ((seq (t + 1)).1 - (seq t).1)‖ ≤
            Real.sqrt (sdpOpNormSq A) * ‖(seq (t + 1)).1 - (seq t).1‖ := by
          have hsq : ‖sdpForwardOp A ((seq (t + 1)).1 - (seq t).1)‖ ^ 2 ≤
              (Real.sqrt (sdpOpNormSq A) * ‖(seq (t + 1)).1 - (seq t).1‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (sdpOpNormSq_nonneg A)]
            exact norm_sdpForwardOp_sq_le A _
          exact le_of_pow_le_pow_left₀ two_ne_zero
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hsq
        have hprod : ‖(seq (t + 1)).2 - yStar‖ *
            ‖sdpForwardOp A ((seq (t + 1)).1 - (seq t).1)‖ ≤
            ρ * (Qnext + Qdiff) := by
          have hρ_eq : ρ = Real.sqrt R * Real.sqrt (sdpOpNormSq A) :=
            Real.sqrt_mul hR.le (sdpOpNormSq A)
          have hcancel : Real.sqrt R * (Real.sqrt (α t))⁻¹ * Real.sqrt (α t / R) = 1 := by
            rw [Real.sqrt_div (hα_pos t).le R]
            have hR0 : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
            have hα0 : Real.sqrt (α t) ≠ 0 := (Real.sqrt_pos.mpr (hα_pos t)).ne'
            field_simp [hR0, hα0]
          have h2ab : 2 * ((Real.sqrt (α t))⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖ *
              (Real.sqrt (α t / R) * ‖(seq (t + 1)).2 - yStar‖)) ≤
              ((Real.sqrt (α t))⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖) ^ 2 +
                (Real.sqrt (α t / R) * ‖(seq (t + 1)).2 - yStar‖) ^ 2 := by
            rw [← mul_assoc]
            exact two_mul_le_add_sq _ _
          have ha2 : ((Real.sqrt (α t))⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖) ^ 2 =
              (α t)⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖ ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt (hα_pos t).le]
          have hb2 : (Real.sqrt (α t / R) * ‖(seq (t + 1)).2 - yStar‖) ^ 2 =
              α t / R * ‖(seq (t + 1)).2 - yStar‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg (hα_pos t).le hR.le)]
          rw [ha2, hb2] at h2ab
          have hsum_le : (2 * α t)⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖ ^ 2 +
              α t / (2 * R) * ‖(seq (t + 1)).2 - yStar‖ ^ 2 ≤ Qnext + Qdiff := by
            dsimp only [Qnext, Qdiff]
            have := hα_pos t
            have hp1 : 0 ≤ (2 * α t)⁻¹ * ‖(seq (t + 1)).1 - XStar‖ ^ 2 := by positivity
            have hp2 : 0 ≤ α t / (2 * R) * ‖(seq (t + 1)).2 - (seq t).2‖ ^ 2 := by positivity
            linarith
          have h1 := mul_le_mul_of_nonneg_left hnormA (norm_nonneg ((seq (t + 1)).2 - yStar))
          have h2 : ‖(seq (t + 1)).2 - yStar‖ *
              (Real.sqrt (sdpOpNormSq A) * ‖(seq (t + 1)).1 - (seq t).1‖) =
              ρ * ((Real.sqrt (α t))⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖ *
                (Real.sqrt (α t / R) * ‖(seq (t + 1)).2 - yStar‖)) := by
            rw [hρ_eq]
            calc ‖(seq (t + 1)).2 - yStar‖ *
                  (Real.sqrt (sdpOpNormSq A) * ‖(seq (t + 1)).1 - (seq t).1‖)
                = Real.sqrt (sdpOpNormSq A) *
                    (Real.sqrt R * (Real.sqrt (α t))⁻¹ * Real.sqrt (α t / R)) *
                    ‖(seq (t + 1)).1 - (seq t).1‖ * ‖(seq (t + 1)).2 - yStar‖ := by
                    rw [hcancel]; ring
              _ = Real.sqrt R * Real.sqrt (sdpOpNormSq A) *
                    ((Real.sqrt (α t))⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖ *
                      (Real.sqrt (α t / R) * ‖(seq (t + 1)).2 - yStar‖)) := by ring
          have h3 : (Real.sqrt (α t))⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖ *
              (Real.sqrt (α t / R) * ‖(seq (t + 1)).2 - yStar‖) ≤ Qnext + Qdiff := by
            have hhalf : (Real.sqrt (α t))⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖ *
                (Real.sqrt (α t / R) * ‖(seq (t + 1)).2 - yStar‖) ≤
                (2 * α t)⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖ ^ 2 +
                  α t / (2 * R) * ‖(seq (t + 1)).2 - yStar‖ ^ 2 := by
              have hhalf_eq : (2 * α t)⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖ ^ 2 +
                  α t / (2 * R) * ‖(seq (t + 1)).2 - yStar‖ ^ 2 =
                  (1 / 2 : ℝ) * ((α t)⁻¹ * ‖(seq (t + 1)).1 - (seq t).1‖ ^ 2 +
                    α t / R * ‖(seq (t + 1)).2 - yStar‖ ^ 2) := by ring
              linarith
            exact hhalf.trans hsum_le
          exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left h3 hρ_nn))
        calc (θ t - 1) *
              inner ℝ ((seq (t + 1)).2 - yStar) (sdpForwardOp A ((seq (t + 1)).1 - (seq t).1))
            ≤ |θ t - 1| * |inner ℝ ((seq (t + 1)).2 - yStar)
                (sdpForwardOp A ((seq (t + 1)).1 - (seq t).1))| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ eθ (t - 1) * (‖(seq (t + 1)).2 - yStar‖ *
                ‖sdpForwardOp A ((seq (t + 1)).1 - (seq t).1)‖) := by
              rw [hθ_eq]
              exact mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
          _ ≤ eθ (t - 1) * (ρ * (Qnext + Qdiff)) :=
              mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
          _ = eθ (t - 1) * ρ * (Qnext + Qdiff) := by ring
      obtain ⟨h_er_le, h_er_div⟩ := hK₁' (t - 1) htm1_ge
      have hQnext_le_Vmid : Qnext ≤ Vmid / (1 - ρ) := (le_div_iff₀ h1mρ).mpr (by
        rw [mul_comm]; exact hVmid_bd.1)
      have hVmid_nonneg : 0 ≤ Vmid := (mul_nonneg h1mρ.le hQnext_nn).trans hVmid_bd.1
      have hVmid_step : (1 - eθ (t - 1) * ρ / (1 - ρ)) * Vmid ≤
          V k - (1 - ρ) / 2 * Qdiff := by
        have hcross_le2 : eθ (t - 1) * ρ * Qnext ≤ eθ (t - 1) * ρ / (1 - ρ) * Vmid := by
          calc eθ (t - 1) * ρ * Qnext
              ≤ eθ (t - 1) * ρ * (Vmid / (1 - ρ)) :=
                mul_le_mul_of_nonneg_left hQnext_le_Vmid (mul_nonneg (abs_nonneg _) hρ_nn)
            _ = eθ (t - 1) * ρ / (1 - ρ) * Vmid := by ring
        have hdiff_le2 : eθ (t - 1) * ρ * Qdiff ≤ (1 - ρ) / 2 * Qdiff :=
          mul_le_mul_of_nonneg_right h_er_le hQdiff_nn
        change Vmid ≤ V k - (Qdiff - inner ℝ ((seq (t + 1)).2 - (seq t).2)
          (sdpForwardOp A ((seq (t + 1)).1 - (seq t).1))) +
          (θ t - 1) * inner ℝ ((seq (t + 1)).2 - yStar)
            (sdpForwardOp A ((seq (t + 1)).1 - (seq t).1)) at hstep_le
        linarith
      have hV_next_le : V (k + 1) ≤ (1 + eα t / (1 - ρ)) * Vmid := by
        have hdiff_V : V (k + 1) - Vmid =
            ((2 * α (t + 1))⁻¹ - (2 * α t)⁻¹) * ‖(seq (t + 1)).1 - XStar‖ ^ 2 +
              (α (t + 1) - α t) / (2 * R) * ‖(seq (t + 1)).2 - yStar‖ ^ 2 := by
          dsimp only [V, Vmid]
          rw [show k + 1 + K = t + 1 by omega, pdhgLyapunov_def, pdhgLyapunov_def]
          ring
        have hc1 : (2 * α (t + 1))⁻¹ - (2 * α t)⁻¹ ≤ eα t * (2 * α t)⁻¹ := by
          have hpos1 : 0 < α (t + 1) := hα_pos (t + 1)
          have hpos2 : 0 < α t := hα_pos t
          have heq : (2 * α (t + 1))⁻¹ - (2 * α t)⁻¹ =
              ((α t - α (t + 1)) / α (t + 1)) * (2 * α t)⁻¹ := by
            field_simp [hpos1.ne', hpos2.ne']
          rw [heq]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (α t - α (t + 1)) / α (t + 1)
              ≤ |α (t + 1) - α t| / α (t + 1) := by
                refine div_le_div_of_nonneg_right ?_ hpos1.le
                rw [abs_sub_comm]
                exact le_abs_self _
            _ ≤ eα t := div_le_div_of_nonneg_left (abs_nonneg _) hαMin (hα_Icc (t + 1)).1
        have hc2 : (α (t + 1) - α t) / (2 * R) ≤ eα t * (α t / (2 * R)) := by
          have hpos2 : 0 < α t := hα_pos t
          have heq : (α (t + 1) - α t) / (2 * R) =
              ((α (t + 1) - α t) / α t) * (α t / (2 * R)) := by
            field_simp [hpos2.ne', hR.ne']
          rw [heq]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (α (t + 1) - α t) / α t
              ≤ |α (t + 1) - α t| / α t :=
                div_le_div_of_nonneg_right (le_abs_self _) hpos2.le
            _ ≤ eα t := div_le_div_of_nonneg_left (abs_nonneg _) hαMin (hα_Icc t).1
        have hVdiff_le : V (k + 1) - Vmid ≤ eα t * Qnext := by
          rw [hdiff_V]
          have hp1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖(seq (t + 1)).1 - XStar‖)
          have hp2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖(seq (t + 1)).2 - yStar‖)
          dsimp only [Qnext]
          linarith
        have hQnext_le : eα t * Qnext ≤ eα t / (1 - ρ) * Vmid := by
          calc eα t * Qnext
              ≤ eα t * (Vmid / (1 - ρ)) :=
                mul_le_mul_of_nonneg_left hQnext_le_Vmid (div_nonneg (abs_nonneg _) hαMin.le)
            _ = eα t / (1 - ρ) * Vmid := by ring
        linarith
      set δ₁ := eθ (t - 1) * ρ / (1 - ρ)
      set δ₂ := eα t / (1 - ρ)
      have hδ₁_nn : 0 ≤ δ₁ := by positivity
      have hδ₁_le : δ₁ ≤ 1 / 2 := h_er_div
      have hδ₂_nn : 0 ≤ δ₂ := by positivity
      have h1mδ₁ : 1 / 2 ≤ 1 - δ₁ := by linarith
      have hquot : (1 + δ₂) / (1 - δ₁) ≤ 1 + 2 * (δ₁ + δ₂) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hmul_step : V (k + 1) ≤ ((1 + δ₂) / (1 - δ₁)) * (V k - (1 - ρ) / 2 * Qdiff) := by
        have hVmid_le' : Vmid ≤ (V k - (1 - ρ) / 2 * Qdiff) / (1 - δ₁) :=
          (le_div_iff₀ (by linarith)).mpr (by rw [mul_comm]; exact hVmid_step)
        calc V (k + 1)
            ≤ (1 + δ₂) * Vmid := hV_next_le
          _ ≤ (1 + δ₂) * ((V k - (1 - ρ) / 2 * Qdiff) / (1 - δ₁)) :=
              mul_le_mul_of_nonneg_left hVmid_le' (by linarith)
          _ = ((1 + δ₂) / (1 - δ₁)) * (V k - (1 - ρ) / 2 * Qdiff) := by ring
      have hfactor_ge : 1 ≤ (1 + δ₂) / (1 - δ₁) := by
        rw [one_le_div (by linarith)]
        linarith
      have hVk_nn : 0 ≤ V k := hV_nn k
      have hsub_ge : 0 ≤ (1 - ρ) / 2 * Qdiff := mul_nonneg (by positivity) hQdiff_nn
      calc V (k + 1)
          ≤ ((1 + δ₂) / (1 - δ₁)) * V k - ((1 + δ₂) / (1 - δ₁)) * ((1 - ρ) / 2 * Qdiff) := by
            linarith
        _ ≤ (1 + 2 * (δ₁ + δ₂)) * V k - 1 * ((1 - ρ) / 2 * Qdiff) := by
            exact sub_le_sub (mul_le_mul_of_nonneg_right hquot hVk_nn)
              (mul_le_mul_of_nonneg_right hfactor_ge hsub_ge)
        _ = (1 + γ k) * V k - d k + 0 := by
            dsimp only [γ, d, δ₁, δ₂]
            rw [show k + K - 1 = t - 1 by omega]
            ring
    exact ⟨hV_nn, hγ_nn, hd_nn, hrec, hγ_sum⟩
  have hL_all : ∀ XStar yStar, IsSdpKktPair A b C XStar yStar →
      (∃ L ≥ 0, Tendsto (fun k ↦ pdhgLyapunov A R (α k) (seq k).1 (seq k).2 XStar yStar)
        atTop (𝓝 L)) ∧
      Bornology.IsBounded (Set.range (fun k ↦ (seq k).1)) ∧
      Bornology.IsBounded (Set.range (fun k ↦ (seq k).2)) ∧
      Tendsto (fun k ↦ (seq (k + 1)).1 - (seq k).1) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (seq (k + 1)).2 - (seq k).2) atTop (𝓝 0) := by
    intro XStar yStar hkkt
    obtain ⟨hV_nn, hγ_nn, hd_nn, hrec, hγ_sum⟩ := hK_step XStar yStar hkkt
    obtain ⟨hbV, -, hd0, ⟨L, hL0, hLV⟩⟩ := robbins_siegmund_deterministic
      (ε := fun _ ↦ 0) hV_nn hγ_nn hd_nn (fun _ ↦ le_rfl) hrec hγ_sum summable_zero
    have hV_lim : Tendsto (fun k ↦ pdhgLyapunov A R (α k) (seq k).1 (seq k).2 XStar yStar)
        atTop (𝓝 L) := (tendsto_add_atTop_iff_nat K).mp hLV
    obtain ⟨M, hM⟩ := hbV
    have hM0 : 0 ≤ M := (hV_nn 0).trans (hM (Set.mem_range_self 0))
    have hbdd_X : Bornology.IsBounded (Set.range (fun k ↦ (seq k).1)) := by
      have htail : Bornology.IsBounded (Set.range (fun k ↦ (seq (k + K)).1)) := by
        rw [isBounded_iff_forall_norm_le]
        refine ⟨Real.sqrt (2 * αMax * (M / (1 - ρ))) + ‖XStar‖, ?_⟩
        rintro _ ⟨k, rfl⟩
        have hkM := hM (Set.mem_range_self k)
        have hlo := (pdhgLyapunov_bounds (A := A) hR (hα_pos (k + K))
          (seq (k + K)).1 XStar (seq (k + K)).2 yStar).1
        have hQ : (2 * α (k + K))⁻¹ * ‖(seq (k + K)).1 - XStar‖ ^ 2 ≤ M / (1 - ρ) := by
          have ha := hα_pos (k + K)
          have hp2 : 0 ≤ α (k + K) / (2 * R) * ‖(seq (k + K)).2 - yStar‖ ^ 2 := by positivity
          have hdiv := (le_div_iff₀' h1mρ).mpr (hlo.trans hkM)
          linarith
        have hsq : ‖(seq (k + K)).1 - XStar‖ ^ 2 ≤ 2 * αMax * (M / (1 - ρ)) := by
          have ha := hα_pos (k + K)
          have haMax : α (k + K) ≤ αMax := (hα_Icc (k + K)).2
          have h2a : 0 < 2 * α (k + K) := by positivity
          have hm := (inv_mul_le_iff₀ h2a).mp hQ
          calc ‖(seq (k + K)).1 - XStar‖ ^ 2
              ≤ 2 * α (k + K) * (M / (1 - ρ)) := hm
            _ ≤ 2 * αMax * (M / (1 - ρ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hM0 h1mρ.le)
        have hnorm_sub : ‖(seq (k + K)).1 - XStar‖ ≤ Real.sqrt (2 * αMax * (M / (1 - ρ))) :=
          Real.le_sqrt_of_sq_le hsq
        calc ‖(seq (k + K)).1‖
            = ‖((seq (k + K)).1 - XStar) + XStar‖ := by rw [sub_add_cancel]
          _ ≤ ‖(seq (k + K)).1 - XStar‖ + ‖XStar‖ := norm_add_le _ _
          _ ≤ Real.sqrt (2 * αMax * (M / (1 - ρ))) + ‖XStar‖ := by linarith
      have hfin : (Set.range (fun k ↦ (seq k).1)) ⊆
          (Set.image (fun k ↦ (seq k).1) (Finset.range K)) ∪
            Set.range (fun k ↦ (seq (k + K)).1) := by
        rintro _ ⟨k, rfl⟩
        by_cases hk : k < K
        · exact Or.inl ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
        · exact Or.inr ⟨k - K, by simp [Nat.sub_add_cancel (Nat.le_of_not_lt hk)]⟩
      exact (((Finset.finite_toSet (Finset.range K)).image _).isBounded.union htail).subset hfin
    have hbdd_y : Bornology.IsBounded (Set.range (fun k ↦ (seq k).2)) := by
      have htail : Bornology.IsBounded (Set.range (fun k ↦ (seq (k + K)).2)) := by
        rw [isBounded_iff_forall_norm_le]
        refine ⟨Real.sqrt (2 * R / αMin * (M / (1 - ρ))) + ‖yStar‖, ?_⟩
        rintro _ ⟨k, rfl⟩
        have hkM := hM (Set.mem_range_self k)
        have hlo := (pdhgLyapunov_bounds (A := A) hR (hα_pos (k + K))
          (seq (k + K)).1 XStar (seq (k + K)).2 yStar).1
        have hQ : α (k + K) / (2 * R) * ‖(seq (k + K)).2 - yStar‖ ^ 2 ≤ M / (1 - ρ) := by
          have ha := hα_pos (k + K)
          have hp1 : 0 ≤ (2 * α (k + K))⁻¹ * ‖(seq (k + K)).1 - XStar‖ ^ 2 := by positivity
          have hdiv := (le_div_iff₀' h1mρ).mpr (hlo.trans hkM)
          linarith
        have hsq : ‖(seq (k + K)).2 - yStar‖ ^ 2 ≤ 2 * R / αMin * (M / (1 - ρ)) := by
          have ha := hα_pos (k + K)
          have haMin : αMin ≤ α (k + K) := (hα_Icc (k + K)).1
          have hpos : 0 < α (k + K) / (2 * R) := by positivity
          calc ‖(seq (k + K)).2 - yStar‖ ^ 2
              ≤ (M / (1 - ρ)) / (α (k + K) / (2 * R)) := (le_div_iff₀' hpos).mpr hQ
            _ = 2 * R / α (k + K) * (M / (1 - ρ)) := by field_simp [hR.ne', ha.ne']
            _ ≤ 2 * R / αMin * (M / (1 - ρ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hM0 h1mρ.le)
              exact div_le_div_of_nonneg_left (by positivity) hαMin haMin
        have hnorm_sub : ‖(seq (k + K)).2 - yStar‖ ≤
            Real.sqrt (2 * R / αMin * (M / (1 - ρ))) :=
          Real.le_sqrt_of_sq_le hsq
        calc ‖(seq (k + K)).2‖
            = ‖((seq (k + K)).2 - yStar) + yStar‖ := by rw [sub_add_cancel]
          _ ≤ ‖(seq (k + K)).2 - yStar‖ + ‖yStar‖ := norm_add_le _ _
          _ ≤ Real.sqrt (2 * R / αMin * (M / (1 - ρ))) + ‖yStar‖ := by linarith
      have hfin : (Set.range (fun k ↦ (seq k).2)) ⊆
          (Set.image (fun k ↦ (seq k).2) (Finset.range K)) ∪
            Set.range (fun k ↦ (seq (k + K)).2) := by
        rintro _ ⟨k, rfl⟩
        by_cases hk : k < K
        · exact Or.inl ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
        · exact Or.inr ⟨k - K, by simp [Nat.sub_add_cancel (Nat.le_of_not_lt hk)]⟩
      exact (((Finset.finite_toSet (Finset.range K)).image _).isBounded.union htail).subset hfin
    have hαMax_pos : 0 < αMax := hαMin.trans_le ((hα_Icc 0).1.trans (hα_Icc 0).2)
    have hdX0 : Tendsto (fun k ↦ (seq (k + 1)).1 - (seq k).1) atTop (𝓝 0) := by
      refine (tendsto_add_atTop_iff_nat K).mp ?_
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hsq0 : Tendsto (fun k ↦ ‖(seq (k + K + 1)).1 - (seq (k + K)).1‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
          (by simpa using hd0.const_mul (2 * αMax / ((1 - ρ) / 2)))
        have ha := hα_pos (k + K)
        have haMax : α (k + K) ≤ αMax := (hα_Icc (k + K)).2
        have hp : (1 - ρ) / 2 * ((2 * α (k + K))⁻¹ *
            ‖(seq (k + K + 1)).1 - (seq (k + K)).1‖ ^ 2) ≤
            (1 - ρ) / 2 * ((2 * α (k + K))⁻¹ * ‖(seq (k + K + 1)).1 - (seq (k + K)).1‖ ^ 2 +
              α (k + K) / (2 * R) * ‖(seq (k + K + 1)).2 - (seq (k + K)).2‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_add_of_nonneg_right (by positivity)
        have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * αMax / ((1 - ρ) / 2) by positivity)
        have h1mρ_ne : (1 - ρ) / 2 ≠ 0 := by linarith
        have hcoeff : 1 ≤ 2 * αMax / ((1 - ρ) / 2) * ((1 - ρ) / 2 * (2 * α (k + K))⁻¹) := by
          rw [show 2 * αMax / ((1 - ρ) / 2) * ((1 - ρ) / 2 * (2 * α (k + K))⁻¹) =
            αMax / α (k + K) by field_simp [h1mρ_ne, ha.ne']]
          exact (one_le_div ha).mpr haMax
        calc ‖(seq (k + K + 1)).1 - (seq (k + K)).1‖ ^ 2
            ≤ (2 * αMax / ((1 - ρ) / 2) * ((1 - ρ) / 2 * (2 * α (k + K))⁻¹)) *
                ‖(seq (k + K + 1)).1 - (seq (k + K)).1‖ ^ 2 :=
              le_mul_of_one_le_left (sq_nonneg _) hcoeff
          _ = 2 * αMax / ((1 - ρ) / 2) * ((1 - ρ) / 2 * ((2 * α (k + K))⁻¹ *
                ‖(seq (k + K + 1)).1 - (seq (k + K)).1‖ ^ 2)) := by ring
          _ ≤ 2 * αMax / ((1 - ρ) / 2) * _ := hm
          _ = _ := by ring
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq0
    have hdy0 : Tendsto (fun k ↦ (seq (k + 1)).2 - (seq k).2) atTop (𝓝 0) := by
      refine (tendsto_add_atTop_iff_nat K).mp ?_
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hsq0 : Tendsto (fun k ↦ ‖(seq (k + K + 1)).2 - (seq (k + K)).2‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
          (by simpa using hd0.const_mul (2 * R / αMin / ((1 - ρ) / 2)))
        have ha := hα_pos (k + K)
        have haMin : αMin ≤ α (k + K) := (hα_Icc (k + K)).1
        have hp : (1 - ρ) / 2 * (α (k + K) / (2 * R) *
            ‖(seq (k + K + 1)).2 - (seq (k + K)).2‖ ^ 2) ≤
            (1 - ρ) / 2 * ((2 * α (k + K))⁻¹ * ‖(seq (k + K + 1)).1 - (seq (k + K)).1‖ ^ 2 +
              α (k + K) / (2 * R) * ‖(seq (k + K + 1)).2 - (seq (k + K)).2‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_add_of_nonneg_left (by positivity)
        have hm := mul_le_mul_of_nonneg_left hp
          (show 0 ≤ 2 * R / αMin / ((1 - ρ) / 2) by positivity)
        have h1mρ_ne : (1 - ρ) / 2 ≠ 0 := by linarith
        have hcoeff :
            1 ≤ 2 * R / αMin / ((1 - ρ) / 2) * ((1 - ρ) / 2 * (α (k + K) / (2 * R))) := by
          rw [show 2 * R / αMin / ((1 - ρ) / 2) * ((1 - ρ) / 2 * (α (k + K) / (2 * R))) =
            α (k + K) / αMin by field_simp [h1mρ_ne, hR.ne', hαMin.ne']]
          exact (one_le_div hαMin).mpr haMin
        calc ‖(seq (k + K + 1)).2 - (seq (k + K)).2‖ ^ 2
            ≤ (2 * R / αMin / ((1 - ρ) / 2) * ((1 - ρ) / 2 * (α (k + K) / (2 * R)))) *
                ‖(seq (k + K + 1)).2 - (seq (k + K)).2‖ ^ 2 :=
              le_mul_of_one_le_left (sq_nonneg _) hcoeff
          _ = 2 * R / αMin / ((1 - ρ) / 2) * ((1 - ρ) / 2 * (α (k + K) / (2 * R) *
                ‖(seq (k + K + 1)).2 - (seq (k + K)).2‖ ^ 2)) := by ring
          _ ≤ 2 * R / αMin / ((1 - ρ) / 2) * _ := hm
          _ = _ := by ring
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq0
    exact ⟨⟨L, hL0, hV_lim⟩, hbdd_X, hbdd_y, hdX0, hdy0⟩
  obtain ⟨X₀Star, y₀Star, hkkt₀⟩ := hkkt_ex
  have hbase := hL_all X₀Star y₀Star hkkt₀
  exact ⟨fun XStar yStar hkkt ↦ (hL_all XStar yStar hkkt).1, hbase.2⟩

/-- **Theorem 2.1**: Convergence of Generic Adaptive PDHG (Algorithm 1,
`pdhgSeq`) for standard-form SDP.

Under step-size bounds $\alpha_k \in [\alpha_{\min}, \alpha_{\max}]$ ($0 < \alpha_{\min}$),
bounded variation $\sum_{k=0}^\infty \lvert \alpha_{k+1} - \alpha_k \rvert < \infty$,
extrapolation $\theta_k = \alpha_k / \alpha_{k-1}$ ($k \ge 1$), dual step coupling
$\alpha_k \beta_k = R$ with $0 < R$ and $R \lambda_{\max}(\mathcal{A}^T \mathcal{A}) < 1$, and
existence of a KKT pair, the iterates `(seq k).1, (seq k).2` converge strongly to a primal–dual
KKT pair `(X*, y*)` satisfying `IsSdpKktPair A b C X* y*` and `IsSdpSubdiffKkt A b C X*`. -/
theorem theorem_pdhg4sdp
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {α β θ : ℕ → ℝ} {αMin αMax R : ℝ}
    (hαMin : 0 < αMin) (hα_Icc : ∀ k, α k ∈ Set.Icc αMin αMax)
    (hα_var : Summable (fun k ↦ |α (k + 1) - α k|))
    (hθ : ∀ k ≥ 1, θ k = α k / α (k - 1))
    (hR : 0 < R) (hRA : R * sdpOpNormSq A < 1) (hR_eq : ∀ k, α k * β k = R)
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m))
    (hkkt_ex : ∃ XStar yStar, IsSdpKktPair A b C XStar yStar) :
    ∃ XStar : Matrix.SymmFrobenius (Fin n), ∃ yStar : EuclideanSpace ℝ (Fin m),
      IsSdpKktPair A b C XStar yStar ∧
      IsSdpSubdiffKkt A b C XStar ∧
      Tendsto (fun k ↦ (pdhgSeq A b C α β θ X₀ y₀ k).1) atTop (𝓝 XStar) ∧
      Tendsto (fun k ↦ (pdhgSeq A b C α β θ X₀ y₀ k).2) atTop (𝓝 yStar) := by
  set seq := pdhgSeq A b C α β θ X₀ y₀
  obtain ⟨αLim, hαLim, hα_lim⟩ := tendsto_of_summable_abs_diff' hα_Icc hα_var
  have hαLim_pos : 0 < αLim := hαMin.trans_le hαLim.1
  have hβ_lim : Tendsto β atTop (𝓝 (R / αLim)) := by
    have hinv := (tendsto_const_nhds (x := R)).div hα_lim hαLim_pos.ne'
    refine hinv.congr fun k ↦ ?_
    have hk_pos : 0 < α k := hαMin.trans_le (hα_Icc k).1
    exact ((eq_div_iff hk_pos.ne').mpr (by rw [mul_comm]; exact hR_eq k)).symm
  have hθ_lim : Tendsto θ atTop (𝓝 1) := by
    have hsub : Tendsto (fun k ↦ α (k + 1) / α k) atTop (𝓝 1) := by
      have hd : Tendsto (fun k ↦ α (k + 1) / α k) atTop (𝓝 (αLim / αLim)) :=
        ((tendsto_add_atTop_iff_nat 1).mpr hα_lim).div hα_lim hαLim_pos.ne'
      rwa [div_self hαLim_pos.ne'] at hd
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hsub.congr fun k ↦ (hθ (k + 1) (Nat.succ_pos k)).symm
  obtain ⟨hL_all, hbdd_X, hbdd_y, hdX0, hdy0⟩ :=
    pdhg_lyapunov_tail_properties hαMin hα_Icc hα_var hθ hR hRA hR_eq X₀ y₀ hkkt_ex
  have hbdd_pair : Bornology.IsBounded (Set.range seq) := by
    obtain ⟨MX, hMX⟩ := hbdd_X.subset_closedBall 0
    obtain ⟨My, hMy⟩ := hbdd_y.subset_closedBall 0
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max MX My, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : ‖(seq k).1‖ ≤ MX := mem_closedBall_zero_iff.mp (hMX (Set.mem_range_self k))
    have h2 : ‖(seq k).2‖ ≤ My := mem_closedBall_zero_iff.mp (hMy (Set.mem_range_self k))
    exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))
  have hcompact : IsCompact (closure (Set.range seq)) :=
    hbdd_pair.isCompact_closure
  obtain ⟨⟨XStar, yStar⟩, -, φ₀, hφ₀, hlim₀⟩ :=
    hcompact.tendsto_subseq (fun k ↦ subset_closure (Set.mem_range_self k))
  have hcluster_kkt : ∀ {φ : ℕ → ℕ}, StrictMono φ →
      ∀ {Xw : Matrix.SymmFrobenius (Fin n)} {yw : EuclideanSpace ℝ (Fin m)},
      Tendsto (fun k ↦ seq (φ k)) atTop (𝓝 (Xw, yw)) →
      IsSdpKktPair A b C Xw yw := fun {φ} hφ {Xw} {yw} hlim ↦ by
    have hstep_cont : Tendsto (fun k ↦ pdhgStep A b C (α (φ k)) (β (φ k)) (θ (φ k))
        (seq (φ k)).1 (seq (φ k)).2) atTop
        (𝓝 (pdhgStep A b C αLim (R / αLim) 1 Xw yw)) := by
      have hX_lim : Tendsto (fun k ↦ (pdhgStep A b C (α (φ k)) (β (φ k)) (θ (φ k))
          (seq (φ k)).1 (seq (φ k)).2).1) atTop
          (𝓝 ((pdhgStep A b C αLim (R / αLim) 1 Xw yw).1)) := by
        simp only [pdhgStep_fst]
        have hXφ : Tendsto (fun k ↦ (seq (φ k)).1) atTop (𝓝 Xw) :=
          continuous_fst.continuousAt.tendsto.comp hlim
        have hyφ : Tendsto (fun k ↦ (seq (φ k)).2) atTop (𝓝 yw) :=
          continuous_snd.continuousAt.tendsto.comp hlim
        have harg : Tendsto (fun k ↦ (seq (φ k)).1 - α (φ k) • (sdpAdjointOp A (seq (φ k)).2 + C))
            atTop (𝓝 (Xw - αLim • (sdpAdjointOp A yw + C))) :=
          hXφ.sub ((hα_lim.comp hφ.tendsto_atTop).smul
            (((sdpAdjointOp A).continuous.tendsto yw |>.comp hyφ).add tendsto_const_nhds))
        exact (ProperCone.continuous_proj (ProperCone.psdCone (Fin n))).continuousAt.tendsto.comp
          harg
      have hy_lim : Tendsto (fun k ↦ (pdhgStep A b C (α (φ k)) (β (φ k)) (θ (φ k))
          (seq (φ k)).1 (seq (φ k)).2).2) atTop
          (𝓝 ((pdhgStep A b C αLim (R / αLim) 1 Xw yw).2)) := by
        simp only [pdhgStep_snd]
        refine (continuous_snd.tendsto (Xw, yw)).comp hlim |>.add ?_
        refine (hβ_lim.comp hφ.tendsto_atTop).smul ?_
        refine (((sdpForwardOp A).continuous.tendsto _).comp ?_).sub tendsto_const_nhds
        exact hX_lim.add ((hθ_lim.comp hφ.tendsto_atTop).smul
          (hX_lim.sub ((continuous_fst.tendsto (Xw, yw)).comp hlim)))
      exact hX_lim.prodMk_nhds hy_lim
    have hsucc_lim : Tendsto (fun k ↦ seq (φ k + 1)) atTop (𝓝 (Xw, yw)) := by
      have hdiff : Tendsto (fun k ↦ seq (φ k + 1) - seq (φ k)) atTop (𝓝 0) :=
        ((hdX0.comp hφ.tendsto_atTop).prodMk_nhds (hdy0.comp hφ.tendsto_atTop))
      simpa using hlim.add hdiff
    simp_rw [seq, pdhgSeq_succ] at hsucc_lim
    have hfix : pdhgStep A b C αLim (R / αLim) 1 Xw yw = (Xw, yw) :=
      tendsto_nhds_unique hstep_cont hsucc_lim
    have hβLim_ne : R / αLim ≠ 0 := div_ne_zero hR.ne' hαLim_pos.ne'
    exact (pdhgStep_eq_self_iff_isSdpKktPair
      (A := A) (b := b) (C := C) 1 hαLim_pos hβLim_ne).mp hfix
  have hkktStar : IsSdpKktPair A b C XStar yStar := hcluster_kkt hφ₀ hlim₀
  have huniq : ∀ {φ : ℕ → ℕ}, StrictMono φ →
      ∀ {Xw : Matrix.SymmFrobenius (Fin n)} {yw : EuclideanSpace ℝ (Fin m)},
      Tendsto (fun k ↦ seq (φ k)) atTop (𝓝 (Xw, yw)) →
      (Xw, yw) = (XStar, yStar) := fun {φ} hφ {Xw} {yw} hlim ↦ by
    have hkkt_w : IsSdpKktPair A b C Xw yw := hcluster_kkt hφ hlim
    obtain ⟨L₁, -, hL₁⟩ := hL_all Xw yw hkkt_w
    have hV_tendsto : ∀ {ψ : ℕ → ℕ}, StrictMono ψ →
        ∀ {Xu : Matrix.SymmFrobenius (Fin n)} {yu : EuclideanSpace ℝ (Fin m)},
        Tendsto (fun k ↦ seq (ψ k)) atTop (𝓝 (Xu, yu)) →
        Tendsto (fun k ↦ pdhgLyapunov A R (α (ψ k)) (seq (ψ k)).1 (seq (ψ k)).2 Xw yw)
          atTop (𝓝 (pdhgLyapunov A R αLim Xu yu Xw yw)) := by
      intro ψ hψ Xu yu hψlim
      simp only [pdhgLyapunov_def]
      have hαψ := hα_lim.comp hψ.tendsto_atTop
      have hXψ : Tendsto (fun k ↦ (seq (ψ k)).1) atTop (𝓝 Xu) :=
        continuous_fst.continuousAt.tendsto.comp hψlim
      have hyψ : Tendsto (fun k ↦ (seq (ψ k)).2) atTop (𝓝 yu) :=
        continuous_snd.continuousAt.tendsto.comp hψlim
      have ht1 : Tendsto (fun k ↦ (2 * α (ψ k))⁻¹ * ‖(seq (ψ k)).1 - Xw‖ ^ 2) atTop
          (𝓝 ((2 * αLim)⁻¹ * ‖Xu - Xw‖ ^ 2)) :=
        ((tendsto_const_nhds.mul hαψ).inv₀ (mul_ne_zero two_ne_zero hαLim_pos.ne')).mul
          (((hXψ.sub tendsto_const_nhds).norm).pow 2)
      have ht2 : Tendsto (fun k ↦ α (ψ k) / (2 * R) * ‖(seq (ψ k)).2 - yw‖ ^ 2) atTop
          (𝓝 (αLim / (2 * R) * ‖yu - yw‖ ^ 2)) :=
        (hαψ.div_const (2 * R)).mul (((hyψ.sub tendsto_const_nhds).norm).pow 2)
      have ht3 : Tendsto (fun k ↦ inner ℝ ((seq (ψ k)).2 - yw)
            (sdpForwardOp A ((seq (ψ k)).1 - Xw))) atTop
          (𝓝 (inner ℝ (yu - yw) (sdpForwardOp A (Xu - Xw)))) :=
        (hyψ.sub tendsto_const_nhds).inner
          (((sdpForwardOp A).continuous.tendsto _).comp (hXψ.sub tendsto_const_nhds))
      exact (ht1.add ht2).sub ht3
    have hL₁_zero : L₁ = 0 := by
      have hself : pdhgLyapunov A R αLim Xw yw Xw yw = 0 := by
        simp [pdhgLyapunov_def]
      exact hself ▸ tendsto_nhds_unique (hL₁.comp hφ.tendsto_atTop) (hV_tendsto hφ hlim)
    have hV_star : pdhgLyapunov A R αLim XStar yStar Xw yw = 0 := by
      rw [← hL₁_zero]
      exact tendsto_nhds_unique (hV_tendsto hφ₀ hlim₀) (hL₁.comp hφ₀.tendsto_atTop)
    have hbd := (pdhgLyapunov_bounds (A := A) hR hαLim_pos XStar Xw yStar yw).1
    rw [hV_star] at hbd
    set ρ := Real.sqrt (R * sdpOpNormSq A)
    have h1mρ : 0 < 1 - ρ := sub_pos.mpr (by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (mul_nonneg hR.le (sdpOpNormSq_nonneg A)) hRA)
    have hQ_nn : 0 ≤ (2 * αLim)⁻¹ * ‖XStar - Xw‖ ^ 2 + αLim / (2 * R) * ‖yStar - yw‖ ^ 2 := by
      positivity
    have hQ_zero : (2 * αLim)⁻¹ * ‖XStar - Xw‖ ^ 2 + αLim / (2 * R) * ‖yStar - yw‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hbd h1mρ) hQ_nn
    have h1_nonneg : 0 ≤ (2 * αLim)⁻¹ * ‖XStar - Xw‖ ^ 2 := by positivity
    have h2_nonneg : 0 ≤ αLim / (2 * R) * ‖yStar - yw‖ ^ 2 := by positivity
    have hX_zero : (2 * αLim)⁻¹ * ‖XStar - Xw‖ ^ 2 = 0 := by linarith
    have hy_zero : αLim / (2 * R) * ‖yStar - yw‖ ^ 2 = 0 := by linarith
    have hX_eq : Xw = XStar := by
      have hc : (2 * αLim)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hαLim_pos.ne')
      rw [mul_eq_zero, or_iff_right hc, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hX_zero
      exact hX_zero.symm
    have hy_eq : yw = yStar := by
      have hc : αLim / (2 * R) ≠ 0 := div_ne_zero hαLim_pos.ne' (mul_ne_zero two_ne_zero hR.ne')
      rw [mul_eq_zero, or_iff_right hc, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hy_zero
      exact hy_zero.symm
    exact Prod.ext hX_eq hy_eq
  have hseq_tendsto : Tendsto seq atTop (𝓝 (XStar, yStar)) := by
    refine hcompact.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun k ↦ subset_closure (Set.mem_range_self k)) ?_
    intro z _ hz
    obtain ⟨ψ, hψ, hψlim⟩ := hz.tendsto_subseq
    exact huniq hψ hψlim
  exact ⟨XStar, yStar, hkktStar, hkktStar.isSdpSubdiffKkt,
    continuous_fst.continuousAt.tendsto.comp hseq_tendsto,
    continuous_snd.continuousAt.tendsto.comp hseq_tendsto⟩

/-- Weak-convergence form of **Theorem 2.1**: the iterates of Generic
Adaptive PDHG converge in the weak topology (`toWeakSpace`) to a KKT pair `(X*, y*)` satisfying
`IsSdpKktPair A b C X* y*` and `IsSdpSubdiffKkt A b C X*`. -/
theorem theorem_pdhg4sdp_weak
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {α β θ : ℕ → ℝ} {αMin αMax R : ℝ}
    (hαMin : 0 < αMin) (hα_Icc : ∀ k, α k ∈ Set.Icc αMin αMax)
    (hα_var : Summable (fun k ↦ |α (k + 1) - α k|))
    (hθ : ∀ k ≥ 1, θ k = α k / α (k - 1))
    (hR : 0 < R) (hRA : R * sdpOpNormSq A < 1) (hR_eq : ∀ k, α k * β k = R)
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m))
    (hkkt_ex : ∃ XStar yStar, IsSdpKktPair A b C XStar yStar) :
    ∃ XStar : Matrix.SymmFrobenius (Fin n), ∃ yStar : EuclideanSpace ℝ (Fin m),
      IsSdpKktPair A b C XStar yStar ∧
      IsSdpSubdiffKkt A b C XStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _ (pdhgSeq A b C α β θ X₀ y₀ k).1)
        atTop (𝓝 (toWeakSpace ℝ _ XStar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ _ (pdhgSeq A b C α β θ X₀ y₀ k).2)
        atTop (𝓝 (toWeakSpace ℝ _ yStar)) := by
  obtain ⟨XStar, yStar, hkkt, hsub, hX, hy⟩ :=
    theorem_pdhg4sdp hαMin hα_Icc hα_var hθ hR hRA hR_eq X₀ y₀ hkkt_ex
  refine ⟨XStar, yStar, hkkt, hsub, ?_, ?_⟩
  · simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using
      (toWeakSpaceCLM ℝ (Matrix.SymmFrobenius (Fin n))).continuous.continuousAt.tendsto.comp hX
  · simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace] using
      (toWeakSpaceCLM ℝ (EuclideanSpace ℝ (Fin m))).continuous.continuousAt.tendsto.comp hy

/-- Specialization of `theorem_pdhg4sdp` to constant step sizes `α_k = α`, `β_k = β`, and
`θ_k = 1` (`Algm_Conv.tex`, lines 26–30). -/
theorem theorem_pdhg4sdp_constant
    {A : Fin m → Matrix.SymmFrobenius (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {C : Matrix.SymmFrobenius (Fin n)} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hRA : (α * β) * sdpOpNormSq A < 1)
    (X₀ : Matrix.SymmFrobenius (Fin n)) (y₀ : EuclideanSpace ℝ (Fin m))
    (hkkt_ex : ∃ XStar yStar, IsSdpKktPair A b C XStar yStar) :
    ∃ XStar : Matrix.SymmFrobenius (Fin n), ∃ yStar : EuclideanSpace ℝ (Fin m),
      IsSdpKktPair A b C XStar yStar ∧
      IsSdpSubdiffKkt A b C XStar ∧
      Tendsto (fun k ↦ (pdhgSeq A b C (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ 1) X₀ y₀ k).1)
        atTop (𝓝 XStar) ∧
      Tendsto (fun k ↦ (pdhgSeq A b C (fun _ ↦ α) (fun _ ↦ β) (fun _ ↦ 1) X₀ y₀ k).2)
        atTop (𝓝 yStar) :=
  theorem_pdhg4sdp (α := fun _ ↦ α) (β := fun _ ↦ β) (θ := fun _ ↦ 1)
    hα (fun _ ↦ ⟨le_rfl, le_rfl⟩) (by simp [summable_zero])
    (fun _ _ ↦ (div_self hα.ne').symm) (mul_pos hα hβ) hRA (fun _ ↦ rfl) X₀ y₀ hkkt_ex

end TheoremPDHG4SDP

end Papers.arxiv_2402_00311
