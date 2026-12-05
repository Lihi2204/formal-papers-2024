

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kiessling, Sven Leyffer, Charlie
   Vanaret, "A Unified Funnel Restoration SQP Algorithm", arXiv:2409.09208,
   https://arxiv.org/abs/2409.09208. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09208.Subproblems

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local Taylor Reduction Bounds and Inner-Loop Lemmas (Funnel-SQP)

Formalization of Sections 5.2.1–5.2.4 of David Kiessling, Sven Leyffer, and Charlie Vanaret,
*A Unified Funnel Restoration SQP Algorithm* (`arXiv:2409.09208`), with all documented errata
repaired:

1. **1D quadratic minimization** (`05-convergence.tex:105-108`, Lemma 1): characterization of
   minimality at `α = 1` on `[0, 1]` and guaranteed half-slope reduction `-(1 / 2) * φ'(0)`.
2. **Second-order Taylor reduction bounds** (`05-convergence.tex:110-136`, Lemma 2, Eqs. (18)–(19)):
   repaired error bounds `Δm_f(d) - Δf(d)` and `|c_j(x + d)|` under explicit
   `segment ℝ x (x + d) ⊆ X` (or local `U`) and `‖W₁‖ ≤ M_W`.
3. **Sufficient reduction to the funnel** (`05-convergence.tex:151-159`, Lemma 3): trust-region
   radius threshold ensuring `h(x + d) ≤ β * τ` for `(TR-QP)`-feasible steps.
4. **Local sufficient reduction near feasible MFCQ non-KKT points** (`05-convergence.tex:191-212`,
   Lemma 4): repaired with `x ∈ nonnegOrthant n`, `σ < 1`, and uniform `‖W₁ x‖ ≤ M_W`.
5. **Finite inner-loop termination** (`05-convergence.tex:214-258`, Lemma 5): exact termination at
   KKT when `W₁.PosSemidef`, restoration switch for infeasible `(TR-QP)` (`h(x) > 0`), and
   `f`-type acceptance for small radius at feasible non-KKT points.
6. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: active local sufficient reduction + `f`-step
   inner-loop termination witness and small-radius `(TR-QP)` infeasibility witness.

## Main declarations

- `Optimization.isMinOn_quad1D_one_iff`, `Optimization.quad1D_drop_ge_of_add_nonpos`,
  `Optimization.isMinOn_funnelObjModel_line_iff`,
  `Optimization.funnelPredObjRed_line_ge_of_isMinOn_one`.
- `Optimization.funnelActualObjRed_sub_predObjRed_abs_le`,
  `Optimization.funnelActualObjRed_ge_predObjRed_sub`,
  `Optimization.abs_con_add_le_of_segment_bound`,
  `Optimization.abs_con_add_le_of_isTRQPFeasible`,
  `Optimization.ncoInfeasibility_add_le_of_isTRQPFeasible`.
- `Optimization.funnelAcceptable_of_isTRQPFeasible_local`,
  `Optimization.funnelAcceptable_of_isTRQPFeasible_mul`,
  `Optimization.funnelAcceptable_of_isTRQPFeasible`.
- `Optimization.exists_local_trqp_feasible_near_mfcq`,
  `Optimization.exists_local_trqp_bounds_near_mfcq_non_kkt`,
  `Optimization.exists_local_sufficient_reduction_near_mfcq_non_kkt`.
- `Optimization.isTRQPPrimalOpt_zero_of_isNCOKKT_posSemidef`,
  `Optimization.isTRQPPrimalOpt_zero_iff_exists_isNCOKKT`,
  `Optimization.not_isTRQPFeasible_of_lt_violation`,
  `Optimization.feasible_zero_violation_accepts_f_step_of_small_radius`,
  `Optimization.tendsto_zero_of_radius_contraction`,
  `Optimization.exists_finite_inner_loop_termination`.
- `Optimization.exists_local_reduction_and_inner_loop_witness_fin2`,
  `Optimization.exists_infeasible_trqp_empty_of_small_radius_fin2`.

## Source correspondence

- `05-convergence.tex`:
  - Lemma 1 (lines 105–108), Lemma 2 / Taylor bounds (lines 110–136), Lemma 3
    (`\label{lemma:sufficient_reduction}`, lines 151–159), Lemma 4
    (`\label{lemma:sufficient_reduction_at_feasible_point}`, lines 191–212),
    and Lemma 5 (`\label{lemma:finite_inner_loop}`, lines 214–258).

## Formalization notes

Repairs documented gaps in `05-convergence.tex:110-258`: adds `segment ℝ x (x + d) ⊆ X` (or local
open `U`) and `‖W₁‖ ≤ M_W` to Lemma 2 (Eqs. (18)–(19)) and Lemma 3; adds `x ∈ nonnegOrthant n`,
`σ < 1`, and uniform `‖W₁ x‖ ≤ M_W` to Lemma 4; and restricts KKT `d = 0` termination in Lemma 5
to `W₁.PosSemidef`.
-/

@[expose] public section

open Filter Matrix Metric Optimization Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2409_09208

/-! ### 1. 1D Quadratic Minimization (`05-convergence.tex:105-108`, Lemma 1) -/

section Quad1D

/-- Characterization of minimality at `α = 1` on `[0, 1]` for `φ(α) = (1 / 2) * a * α² + b * α + c₀`
with negative initial slope `b < 0`: `1` minimizes `φ` on `[0, 1]` iff `a + b ≤ 0`. -/
theorem isMinOn_quad1D_one_iff (a b c₀ : ℝ) (hb : b < 0) :
    IsMinOn (fun α : ℝ ↦ (1 / 2 : ℝ) * a * α ^ 2 + b * α + c₀) (Set.Icc 0 1) 1 ↔ a + b ≤ 0 := by
  constructor
  · intro hmin
    have hmem : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (1 - ε : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun ε hε ↦
      ⟨sub_nonneg.2 hε.2.le, sub_le_self 1 hε.1.le⟩
    by_contra hlt
    push Not at hlt
    let ε : ℝ := min (1 / 2 : ℝ) ((a + b) / (2 * max 1 |a|))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hlt (by positivity))
    have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hle : (1 / 2 : ℝ) * a * (1 : ℝ) ^ 2 + b * 1 + c₀ ≤
        (1 / 2 : ℝ) * a * (1 - ε) ^ 2 + b * (1 - ε) + c₀ := hmin (hmem ε ⟨hε_pos, hε_lt1⟩)
    have hdiff : ((1 / 2 : ℝ) * a * (1 - ε) ^ 2 + b * (1 - ε) + c₀) -
        ((1 / 2 : ℝ) * a * (1 : ℝ) ^ 2 + b * 1 + c₀) =
        ε * (-(a + b) + (1 / 2 : ℝ) * a * ε) := by ring
    have haε : (1 / 2 : ℝ) * a * ε ≤ (1 / 2 : ℝ) * (a + b) := by
      have ha_abs : a * ε ≤ |a| * ε := mul_le_mul_of_nonneg_right (le_abs_self a) hε_pos.le
      have hε2 : ε ≤ (a + b) / (2 * max 1 |a|) := min_le_right _ _
      have hmul : |a| * ε ≤ |a| * ((a + b) / (2 * max 1 |a|)) :=
        mul_le_mul_of_nonneg_left hε2 (abs_nonneg a)
      have hmax : |a| * ((a + b) / (2 * max 1 |a|)) ≤ (a + b) / 2 := by
        have hpos_m : (0 : ℝ) < max 1 |a| := by positivity
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        have hle_m : |a| ≤ max 1 |a| := le_max_right _ _
        nlinarith
      linarith
    have hneg : -(a + b) + (1 / 2 : ℝ) * a * ε < 0 := by linarith
    have hprod : ε * (-(a + b) + (1 / 2 : ℝ) * a * ε) < 0 := mul_neg_of_pos_of_neg hε_pos hneg
    linarith
  · intro hab α hα
    have hsub : ((1 / 2 : ℝ) * a * α ^ 2 + b * α + c₀) -
        ((1 / 2 : ℝ) * a * (1 : ℝ) ^ 2 + b * 1 + c₀) =
        (1 - α) * (-((1 / 2 : ℝ) * a * (1 + α) + b)) := by ring
    have h1a : 0 ≤ 1 - α := sub_nonneg.2 hα.2
    have hquad : (1 / 2 : ℝ) * a * (1 + α) + b ≤ 0 := by
      rcases le_total a 0 with ha | ha
      · have h1le : (1 : ℝ) ≤ 1 + α := by linarith [hα.1]
        have ha_le : (1 / 2 : ℝ) * a * (1 + α) ≤ (1 / 2 : ℝ) * a := by nlinarith
        linarith
      · have hle2 : 1 + α ≤ 2 := by linarith [hα.2]
        have ha_le : (1 / 2 : ℝ) * a * (1 + α) ≤ a := by nlinarith
        linarith
    have hmul : 0 ≤ (1 - α) * (-((1 / 2 : ℝ) * a * (1 + α) + b)) :=
      mul_nonneg h1a (neg_nonneg.2 hquad)
    rw [← hsub] at hmul
    exact sub_nonneg.1 hmul

/-- Whenever `1` minimizes `φ(α) = (1 / 2) * a * α² + b * α + c₀` on `[0, 1]` with `b < 0`
(so `a + b ≤ 0`), the reduction `φ(0) - φ(1)` is at least `-(1 / 2) * b`. -/
theorem quad1D_drop_ge_of_add_nonpos {a b c₀ : ℝ} (hab : a + b ≤ 0) :
    -(1 / 2 : ℝ) * b ≤
      ((1 / 2 : ℝ) * a * (0 : ℝ) ^ 2 + b * 0 + c₀) -
        ((1 / 2 : ℝ) * a * (1 : ℝ) ^ 2 + b * 1 + c₀) := by
  have hval : ((1 / 2 : ℝ) * a * (0 : ℝ) ^ 2 + b * 0 + c₀) -
      ((1 / 2 : ℝ) * a * (1 : ℝ) ^ 2 + b * 1 + c₀) = -(1 / 2 : ℝ) * a - b := by ring
  rw [hval]
  linarith

/-- Line-restriction identity for `funnelObjModel` along `α • d`. -/
theorem funnelObjModel_smul {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    funnelObjModel f W x (α • d) =
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W *ᵥ d.ofLp)) * α ^ 2 + ⟪∇ f x, d⟫_ℝ * α + f x := by
  rw [funnelObjModel_apply, inner_smul_right]
  have hsmul : (α • d).ofLp = α • d.ofLp := rfl
  rw [hsmul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Along any descent direction `d` (`⟪∇ f x, d⟫_ℝ < 0`), `α = 1` minimizes `α ↦ m_f(α • d)` on
`[0, 1]` iff `dᵀ W d + ⟨∇ f x, d⟩ ≤ 0`. -/
theorem isMinOn_funnelObjModel_line_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (x d : EuclideanSpace ℝ (Fin n))
    (hdesc : ⟪∇ f x, d⟫_ℝ < 0) :
    IsMinOn (fun α : ℝ ↦ funnelObjModel f W x (α • d)) (Set.Icc 0 1) 1 ↔
      d.ofLp ⬝ᵥ (W *ᵥ d.ofLp) + ⟪∇ f x, d⟫_ℝ ≤ 0 := by
  have heq : (fun α : ℝ ↦ funnelObjModel f W x (α • d)) =
      fun α : ℝ ↦ (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W *ᵥ d.ofLp)) * α ^ 2 + ⟪∇ f x, d⟫_ℝ * α + f x :=
    funext (funnelObjModel_smul f W x d)
  rw [heq]
  exact isMinOn_quad1D_one_iff (d.ofLp ⬝ᵥ (W *ᵥ d.ofLp)) ⟪∇ f x, d⟫_ℝ (f x) hdesc

/-- When `α = 1` minimizes `α ↦ m_f(α • d)` on `[0, 1]` along a descent direction `d`, the
predicted objective reduction satisfies `Δm_f(d) ≥ -(1 / 2) * ⟨∇ f x, d⟩`. -/
theorem funnelPredObjRed_line_ge_of_isMinOn_one {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (hdesc : ⟪∇ f x, d⟫_ℝ < 0)
    (hmin : IsMinOn (fun α : ℝ ↦ funnelObjModel f W x (α • d)) (Set.Icc 0 1) 1) :
    -(1 / 2 : ℝ) * ⟪∇ f x, d⟫_ℝ ≤ funnelPredObjRed f W x d := by
  have hab := (isMinOn_funnelObjModel_line_iff f W x d hdesc).1 hmin
  have hdrop := quad1D_drop_ge_of_add_nonpos (c₀ := f x) hab
  simpa [funnelPredObjRed_def, funnelObjModel_smul] using hdrop

end Quad1D

/-! ### 2. Second-Order Taylor Reduction Bounds (`05-convergence.tex:110-136`) -/

section TaylorReductionBounds

variable {n m : ℕ}

/-- General segment-local objective reduction error bound: when `f` is `C²` on an open
set `U ⊇ segment ℝ x (x + d)`, all Hessians on the segment satisfy `‖∇²f(z)‖ ≤ M_f`, `‖W₁‖ ≤ M_W`,
and `‖d‖_∞ ≤ Δ`, we have `|Δf(d) - Δm_f(d)| ≤ ((M_W + M_f) / 2) * n * Δ²`. -/
theorem funnelActualObjRed_sub_predObjRed_abs_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {W₁ : Matrix (Fin n) (Fin n) ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {M_f M_W Δ : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hseg : segment ℝ x (x + d) ⊆ U)
    (hMf : ∀ z ∈ segment ℝ x (x + d), ‖hessianMatrix f z‖ ≤ M_f)
    (hW : ‖W₁‖ ≤ M_W) (hd : linfVecNorm d ≤ Δ) :
    |funnelActualObjRed f x d - funnelPredObjRed f W₁ x d| ≤
      ((M_W + M_f) / 2) * (n : ℝ) * Δ ^ 2 := by
  have htay := second_order_taylor_bound_of_hessian_bound hU hf hseg hMf
  have hquad : |(1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W₁ *ᵥ d.ofLp))| ≤ (M_W / 2) * ‖d‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hq := (abs_dotProduct_mulVec_self_le_l2OpNorm W₁ d).trans
      (mul_le_mul_of_nonneg_right hW (sq_nonneg _))
    linarith
  have hdiff : funnelActualObjRed f x d - funnelPredObjRed f W₁ x d =
      -(f (x + d) - f x - ⟪∇ f x, d⟫_ℝ) + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W₁ *ᵥ d.ofLp)) := by
    rw [funnelActualObjRed_apply, funnelPredObjRed_eq]
    ring
  have hnorm_sq : ‖d‖ ^ 2 ≤ (n : ℝ) * Δ ^ 2 := by
    have h1 := norm_sq_le_card_mul_linfVecNorm_sq d
    have h2 : (linfVecNorm d) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (linfVecNorm_nonneg d) hd 2
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hMW_nn : 0 ≤ M_W := (norm_nonneg W₁).trans hW
  have hMf_nn : 0 ≤ M_f :=
    (norm_nonneg (hessianMatrix f x)).trans (hMf x (left_mem_segment ℝ x (x + d)))
  rw [hdiff]
  calc |-(f (x + d) - f x - ⟪∇ f x, d⟫_ℝ) + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W₁ *ᵥ d.ofLp))|
      ≤ |-(f (x + d) - f x - ⟪∇ f x, d⟫_ℝ)| + |(1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W₁ *ᵥ d.ofLp))| :=
        abs_add_le _ _
    _ = |f (x + d) - f x - ⟪∇ f x, d⟫_ℝ| + |(1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W₁ *ᵥ d.ofLp))| := by
        rw [abs_neg]
    _ ≤ (M_f / 2) * ‖d‖ ^ 2 + (M_W / 2) * ‖d‖ ^ 2 := add_le_add htay hquad
    _ = ((M_W + M_f) / 2) * ‖d‖ ^ 2 := by ring
    _ ≤ ((M_W + M_f) / 2) * ((n : ℝ) * Δ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq (by linarith)
    _ = ((M_W + M_f) / 2) * (n : ℝ) * Δ ^ 2 := by ring

/-- Objective reduction Taylor bound under `HasNCOAssumptions`: when
`segment ℝ x (x + d) ⊆ X`, `‖W₁‖ ≤ M`, and `linfVecNorm d ≤ Δ`,
`Δm_f(d) - n * Δ² * M ≤ Δf(d)`. -/
theorem funnelActualObjRed_ge_predObjRed_sub {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    (hA : HasNCOAssumptions f c X M) {W₁ : Matrix (Fin n) (Fin n) ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hseg : segment ℝ x (x + d) ⊆ X) (hW : ‖W₁‖ ≤ M) (hd : linfVecNorm d ≤ Δ) :
    funnelPredObjRed f W₁ x d - (n : ℝ) * Δ ^ 2 * M ≤ funnelActualObjRed f x d := by
  obtain ⟨_, _, ⟨U, hU, hXU, hf, _⟩, _, hM⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  have habs := funnelActualObjRed_sub_predObjRed_abs_le hU hf (hseg.trans hXU)
    (fun z hz ↦ (hM z (hseg hz)).1) hW hd
  have h1 := (abs_le.1 habs).1
  linarith

/-- Segment-local linearized equality-constraint Taylor bound: if
`c_j(x) + ⟨∇c_j(x), d⟩ = 0` and `linfVecNorm d ≤ Δ`, then
`|c_j(x + d)| ≤ (1 / 2) * n * Δ² * M_c`. -/
theorem abs_con_add_le_of_segment_bound
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x d : EuclideanSpace ℝ (Fin n)} {M_c Δ : ℝ}
    (hU : IsOpen U) (hc : ContDiffOn ℝ 2 c U) (hseg : segment ℝ x (x + d) ⊆ U)
    (hMc : ∀ z ∈ segment ℝ x (x + d), ∀ j : Fin m,
      ‖hessianMatrix (fun y ↦ c y j) z‖ ≤ M_c)
    {j : Fin m} (hlin : c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) (hd : linfVecNorm d ≤ Δ) :
    |c (x + d) j| ≤ (1 / 2 : ℝ) * (n : ℝ) * Δ ^ 2 * M_c := by
  have hc_j : ContDiffOn ℝ 2 (fun y ↦ c y j) U := (contDiffOn_euclidean_iff.1 hc) j
  have htay := second_order_taylor_bound_of_hessian_bound hU hc_j hseg fun z hz ↦ hMc z hz j
  have heq : c (x + d) j - c x j - ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = c (x + d) j := by linarith
  rw [heq] at htay
  have hMc_nn : 0 ≤ M_c :=
    (norm_nonneg (hessianMatrix (fun y ↦ c y j) x)).trans
      (hMc x (left_mem_segment ℝ x (x + d)) j)
  have hnorm_sq : ‖d‖ ^ 2 ≤ (n : ℝ) * Δ ^ 2 := by
    have h1 := norm_sq_le_card_mul_linfVecNorm_sq d
    have h2 : (linfVecNorm d) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (linfVecNorm_nonneg d) hd 2
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  calc |c (x + d) j| ≤ (M_c / 2) * ‖d‖ ^ 2 := htay
    _ ≤ (M_c / 2) * ((n : ℝ) * Δ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq (by linarith)
    _ = (1 / 2 : ℝ) * (n : ℝ) * Δ ^ 2 * M_c := by ring

/-- Coordinate constraint Taylor bound for any `(TR-QP)`-feasible step `d`
with `segment ℝ x (x + d) ⊆ X` under `HasNCOAssumptions`. -/
theorem abs_con_add_le_of_isTRQPFeasible {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    (hA : HasNCOAssumptions f c X M) {x d : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hfeas : IsTRQPFeasible c x Δ d) (hseg : segment ℝ x (x + d) ⊆ X) (j : Fin m) :
    |c (x + d) j| ≤ (1 / 2 : ℝ) * (n : ℝ) * Δ ^ 2 * M := by
  obtain ⟨_, _, ⟨U, hU, hXU, _, hc⟩, _, hM⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  exact abs_con_add_le_of_segment_bound hU hc (hseg.trans hXU)
    (fun z hz k ↦ (hM z (hseg hz)).2 k) (hfeas.1.1 j) hfeas.2

/-- Segment-local `ℓ₁` infeasibility Taylor bound for `(TR-QP)`-feasible steps. -/
theorem ncoInfeasibility_add_le_of_segment_bound
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x d : EuclideanSpace ℝ (Fin n)} {M_c Δ : ℝ}
    (hU : IsOpen U) (hc : ContDiffOn ℝ 2 c U) (hseg : segment ℝ x (x + d) ⊆ U)
    (hMc : ∀ z ∈ segment ℝ x (x + d), ∀ j : Fin m,
      ‖hessianMatrix (fun y ↦ c y j) z‖ ≤ M_c)
    (hfeas : IsTRQPFeasible c x Δ d) :
    ncoInfeasibility c (x + d) ≤ (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * Δ ^ 2 * M_c := by
  rw [ncoInfeasibility_def, l1VecNorm_def]
  calc ∑ j : Fin m, |c (x + d) j|
      ≤ ∑ _j : Fin m, (1 / 2 : ℝ) * (n : ℝ) * Δ ^ 2 * M_c :=
        Finset.sum_le_sum fun j _ ↦
          abs_con_add_le_of_segment_bound hU hc hseg hMc (hfeas.1.1 j) hfeas.2
    _ = (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * Δ ^ 2 * M_c := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- `ℓ₁` infeasibility bound for any `(TR-QP)`-feasible step `d` with
`segment ℝ x (x + d) ⊆ X` under `HasNCOAssumptions`. -/
theorem ncoInfeasibility_add_le_of_isTRQPFeasible {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    (hA : HasNCOAssumptions f c X M) {x d : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hfeas : IsTRQPFeasible c x Δ d) (hseg : segment ℝ x (x + d) ⊆ X) :
    ncoInfeasibility c (x + d) ≤ (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * Δ ^ 2 * M := by
  obtain ⟨_, _, ⟨U, hU, hXU, _, hc⟩, _, hM⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  exact ncoInfeasibility_add_le_of_segment_bound hU hc (hseg.trans hXU)
    (fun z hz j ↦ (hM z (hseg hz)).2 j) hfeas

end TaylorReductionBounds

/-! ### 3. Sufficient Reduction to Funnel (`05-convergence.tex:151-159`, Lemma 3) -/

section Lemma3FunnelAcceptability

variable {n m : ℕ}

/-- Local segment sufficient funnel reduction: on any open `U` where `c` is `C²` with
segment Hessian bound `M_c`, any `(TR-QP)`-feasible step `d` satisfying
`m * n * Δ² * M_c ≤ 2 * β * τ` achieves `h(x + d) ≤ β * τ`. -/
theorem funnelAcceptable_of_isTRQPFeasible_local
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x d : EuclideanSpace ℝ (Fin n)} {M_c Δ β τ : ℝ}
    (hU : IsOpen U) (hc : ContDiffOn ℝ 2 c U) (hseg : segment ℝ x (x + d) ⊆ U)
    (hMc : ∀ z ∈ segment ℝ x (x + d), ∀ j : Fin m,
      ‖hessianMatrix (fun y ↦ c y j) z‖ ≤ M_c)
    (hfeas : IsTRQPFeasible c x Δ d)
    (hΔ : (m : ℝ) * (n : ℝ) * Δ ^ 2 * M_c ≤ 2 * β * τ) :
    ncoInfeasibility c (x + d) ≤ β * τ := by
  have hinf := ncoInfeasibility_add_le_of_segment_bound hU hc hseg hMc hfeas
  linarith

/-- Division-free funnel acceptability under `HasNCOAssumptions` (handles `m = 0` or `n = 0`
cleanly): whenever `segment ℝ x (x + d) ⊆ X`, `IsTRQPFeasible c x Δ d`, and
`m * n * Δ² * M ≤ 2 * β * τ`, we obtain `h(x + d) ≤ β * τ`. -/
theorem funnelAcceptable_of_isTRQPFeasible_mul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    (hA : HasNCOAssumptions f c X M) {x d : EuclideanSpace ℝ (Fin n)} {Δ β τ : ℝ}
    (hfeas : IsTRQPFeasible c x Δ d) (hseg : segment ℝ x (x + d) ⊆ X)
    (hΔ : (m : ℝ) * (n : ℝ) * Δ ^ 2 * M ≤ 2 * β * τ) :
    ncoInfeasibility c (x + d) ≤ β * τ := by
  have hinf := ncoInfeasibility_add_le_of_isTRQPFeasible hA hfeas hseg
  linarith

/-- Funnel sufficient reduction in division form with explicit positivity guards `0 < m`
and `0 < n`: if `Δ² ≤ 2 * β * τ / (m * n * M)` and `segment ℝ x (x + d) ⊆ X`, then
`h(x + d) ≤ β * τ`. -/
theorem funnelAcceptable_of_isTRQPFeasible {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    (hA : HasNCOAssumptions f c X M) {x d : EuclideanSpace ℝ (Fin n)} {Δ β τ : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hfeas : IsTRQPFeasible c x Δ d) (hseg : segment ℝ x (x + d) ⊆ X)
    (hΔ : Δ ^ 2 ≤ 2 * β * τ / ((m : ℝ) * (n : ℝ) * M)) :
    ncoInfeasibility c (x + d) ≤ β * τ := by
  have hMpos : 0 < M := hA.2.2.2.1
  have hdenom : 0 < (m : ℝ) * (n : ℝ) * M := by positivity
  have hmul : (m : ℝ) * (n : ℝ) * Δ ^ 2 * M ≤ 2 * β * τ := by
    have h1 := (le_div_iff₀ hdenom).1 hΔ
    linarith
  exact funnelAcceptable_of_isTRQPFeasible_mul hA hfeas hseg hmul

end Lemma3FunnelAcceptability

/-! ### 4. Local Reduction Near Feasible MFCQ Non-KKT Points (`05-convergence.tex:191-212`) -/

section Lemma4LocalReduction

variable {n m : ℕ}

private lemma qpObj_eq_neg_funnelPredObjRed (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    qpObj W (∇ f x).ofLp d.ofLp = -funnelPredObjRed f W x d := by
  rw [qpObj_def, funnelPredObjRed_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [star_trivial]; ring

private lemma linfVecNorm_add_le (u v : EuclideanSpace ℝ (Fin n)) :
    linfVecNorm (u + v) ≤ linfVecNorm u + linfVecNorm v :=
  norm_add_le u.ofLp v.ofLp

private lemma continuousOn_gradient_of_contDiffOn {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) :
    ContinuousOn (∇ φ) U := by
  have hfd : ContinuousOn (fderiv ℝ φ) U := by
    have hcont := (hφ.fderivWithin (m := 1) hU.uniqueDiffOn (by norm_num)).continuousOn
    exact hcont.congr fun x hx ↦
      (fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hx)
        ((hφ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx))).symm
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
    hfd

private lemma exists_local_hessian_bound {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hc : ContDiffOn ℝ 2 c U)
    (hx₀U : x₀ ∈ U) (hM : 0 < M) :
    ∃ (r_U M_loc : ℝ), 0 < r_U ∧ M ≤ M_loc ∧ 0 < M_loc ∧
      Metric.closedBall x₀ r_U ⊆ U ∧
      ∀ z ∈ Metric.closedBall x₀ r_U,
        ‖hessianMatrix f z‖ ≤ M_loc ∧ ∀ j : Fin m, ‖hessianMatrix (fun y ↦ c y j) z‖ ≤ M_loc := by
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 hU x₀ hx₀U
  let r_U : ℝ := min (r₀ / 2) 1
  have hrU : 0 < r_U := lt_min (half_pos hr₀) one_pos
  have hcb_sub : Metric.closedBall x₀ r_U ⊆ U :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₀))).trans hr₀U
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ r_U
  have hKne : K.Nonempty := ⟨x₀, Metric.mem_closedBall_self hrU.le⟩
  have hK : IsCompact K := isCompact_closedBall x₀ r_U
  obtain ⟨xf, _, hxf⟩ := hK.exists_isMaxOn hKne
    (((continuousOn_hessianMatrix_of_contDiffOn hU hf).norm).mono hcb_sub)
  have hc_j : ∀ j : Fin m, ContDiffOn ℝ 2 (fun y ↦ c y j) U := (contDiffOn_euclidean_iff).1 hc
  have hmax_c : ∀ j : Fin m, ∃ xj ∈ K, ∀ z ∈ K,
      ‖hessianMatrix (fun y ↦ c y j) z‖ ≤ ‖hessianMatrix (fun y ↦ c y j) xj‖ := fun j ↦ by
    obtain ⟨xj, hxjK, hxj⟩ := hK.exists_isMaxOn hKne
      (((continuousOn_hessianMatrix_of_contDiffOn hU (hc_j j)).norm).mono hcb_sub)
    exact ⟨xj, hxjK, fun z hz ↦ hxj hz⟩
  choose xj _ hxj using hmax_c
  let M_loc : ℝ := max M
    (max ‖hessianMatrix f xf‖ (∑ k : Fin m, ‖hessianMatrix (fun y ↦ c y k) (xj k)‖))
  have hM_le : M ≤ M_loc := le_max_left _ _
  refine ⟨r_U, M_loc, hrU, hM_le, hM.trans_le hM_le, hcb_sub, fun z hz ↦ ⟨?_, fun j ↦ ?_⟩⟩
  · exact (hxf hz).trans ((le_max_left _ _).trans (le_max_right M _))
  · have hsum : ‖hessianMatrix (fun y ↦ c y j) (xj j)‖ ≤
        ∑ k : Fin m, ‖hessianMatrix (fun y ↦ c y k) (xj k)‖ :=
      Finset.single_le_sum (f := fun k ↦ ‖hessianMatrix (fun y ↦ c y k) (xj k)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    exact (hxj j z hz).trans (hsum.trans ((le_max_right _ _).trans (le_max_right M _)))

private lemma dual_linearIndependent_range_pi_eq_top {E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite κ] (f : κ → StrongDual ℝ E) (hf : LinearIndependent ℝ f) :
    (ContinuousLinearMap.pi f).range = ⊤ := by
  classical
  cases nonempty_fintype κ
  by_contra hne
  obtain ⟨Λ, hΛ0, hker⟩ :=
    Submodule.exists_le_ker_of_lt_top (ContinuousLinearMap.pi f).range (lt_top_iff_ne_top.2 hne)
  obtain ⟨c, rfl⟩ := (LinearEquiv.piRing ℝ ℝ κ ℝ).symm.surjective Λ
  have hc_sum : ∑ k : κ, c k • f k = 0 := by
    ext v
    simpa [FunLike.coe_sum, Finset.sum_apply, mul_comm] using
      (LinearMap.mem_ker.1 (hker ⟨v, rfl⟩))
  exact hΛ0 (by simp [show c = 0 from funext ((Fintype.linearIndependent_iff.1 hf) c hc_sum)])

private lemma exists_descent_of_feasible_not_kkt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hfeas : IsNCOFeasible c x) (hnot : ∀ lam mu, ¬ IsNCOKKT f c x lam mu) :
    ∃ s : EuclideanSpace ℝ (Fin n),
      (∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, s⟫_ℝ = 0) ∧
      (∀ i : Fin n, x i = 0 → 0 ≤ s i) ∧ ⟪∇ f x, s⟫_ℝ < 0 := by
  classical
  by_contra hnone
  push Not at hnone
  let φ : (Fin m ⊕ Fin m) ⊕ Fin n → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := Sum.elim
    (Sum.elim (fun j ↦ InnerProductSpace.toDual ℝ _ (∇ (fun y ↦ c y j) x))
      (fun j ↦ -InnerProductSpace.toDual ℝ _ (∇ (fun y ↦ c y j) x)))
    (fun i ↦ if x i = 0 then EuclideanSpace.proj (𝕜 := ℝ) i else 0)
  obtain ⟨coeff, hnn, hsum⟩ := exists_nonneg_sum_smul_eq_of_forall_nonneg φ
    (InnerProductSpace.toDual ℝ _ (∇ f x)) fun s hs ↦ by
      change 0 ≤ ⟪∇ f x, s⟫_ℝ
      exact hnone s
        (fun j ↦ by linarith [show 0 ≤ ⟪∇ (fun y ↦ c y j) x, s⟫_ℝ from hs (Sum.inl (Sum.inl j)),
          show 0 ≤ -⟪∇ (fun y ↦ c y j) x, s⟫_ℝ from hs (Sum.inl (Sum.inr j))])
        (fun i hi ↦ by simpa [φ, hi] using hs (Sum.inr i))
  let lam : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j ↦ coeff (Sum.inl (Sum.inl j)) - coeff (Sum.inl (Sum.inr j))
  let mu : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ if x i = 0 then coeff (Sum.inr i) else 0
  have hsum_vec : (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + mu = ∇ f x := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [map_add, map_sum, ← hsum, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hlam : ∑ j : Fin m, (InnerProductSpace.toDual ℝ _) (lam j • ∇ (fun y ↦ c y j) x) =
        (∑ j : Fin m, coeff (Sum.inl (Sum.inl j)) • φ (Sum.inl (Sum.inl j))) +
        (∑ j : Fin m, coeff (Sum.inl (Sum.inr j)) • φ (Sum.inl (Sum.inr j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext v
      simp [φ, lam, sub_eq_add_neg]; ring
    have hmu : (InnerProductSpace.toDual ℝ _) mu =
        ∑ i : Fin n, coeff (Sum.inr i) • φ (Sum.inr i) := by
      ext v
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, φ, Sum.elim_inr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [mu]; split_ifs <;> simp [mul_comm]
    rw [hlam, hmu]
  refine hnot lam mu ((isNCOKKT_iff f c x lam mu).2 ⟨?_, hfeas.1, hfeas.2, fun i ↦ ?_, ?_⟩)
  · rw [scaledLagrangianGrad_def, one_smul, ← hsum_vec]; abel
  · dsimp only [mu]; split_ifs
    · exact hnn (Sum.inr i)
    · exact le_rfl
  · rw [hadamardProd_eq_zero_iff]; intro i; dsimp only [mu]; split_ifs with hi <;> simp [hi]

private lemma exists_local_mfcq_correction {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x₀ s₀ : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hc : ContDiffOn ℝ 2 c U) (hx₀U : x₀ ∈ U) (hmfcq : IsNCOMFCQ c x₀)
    (hs₀_lin : ∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x₀, s₀⟫_ℝ = 0)
    (hs₀_act : ∀ i : Fin n, x₀ i = 0 → 0 < s₀ i) (hs₀_norm : linfVecNorm s₀ ≤ 1 / 2) :
    ∃ (N₁ : Set (EuclideanSpace ℝ (Fin n)))
      (q s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (Cq aMin κ₁ : ℝ),
      IsOpen N₁ ∧ x₀ ∈ N₁ ∧ N₁ ⊆ U ∧ 0 < Cq ∧ 0 < aMin ∧ 0 < κ₁ ∧
      s x₀ = s₀ ∧ ContinuousAt s x₀ ∧
      ∀ x ∈ N₁, (∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, q x⟫_ℝ = 0) ∧
        (∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, s x⟫_ℝ = 0) ∧
        linfVecNorm (q x) ≤ Cq * ncoInfeasibility c x ∧ linfVecNorm (s x) ≤ 1 ∧
        (∀ i : Fin n, x₀ i = 0 → aMin ≤ s x i) ∧ (∀ i : Fin n, x₀ i ≠ 0 → κ₁ ≤ x i) := by
  classical
  have hg_ind : LinearIndependent ℝ (fun j : Fin m ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (fun y ↦ c y j) x₀)) :=
    hmfcq.2.1.map' (InnerProductSpace.toDual ℝ _).toLinearMap (InnerProductSpace.toDual ℝ _).ker
  have htop := dual_linearIndependent_range_pi_eq_top _ hg_ind
  have hv_ex : ∀ k : Fin m, ∃ v : EuclideanSpace ℝ (Fin n),
      ∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x₀, v⟫_ℝ = if j = k then 1 else 0 := fun k ↦ by
    obtain ⟨v, hv⟩ : (Pi.single k (1 : ℝ) : Fin m → ℝ) ∈ (ContinuousLinearMap.pi _).range := by
      rw [htop]; trivial
    exact ⟨v, fun j ↦ by simpa [Pi.single_apply] using congr_fun hv j⟩
  choose v hv using hv_ex
  let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin m) ℝ := fun x ↦
    Matrix.of fun j k ↦ ⟪∇ (fun y ↦ c y j) x, v k⟫_ℝ
  have hA0 : A x₀ = 1 := by ext j k; simp only [A, Matrix.of_apply, Matrix.one_apply, hv]
  have hdet0 : (A x₀).det = 1 := by rw [hA0, Matrix.det_one]
  have hc_j : ∀ j : Fin m, ContDiffOn ℝ 2 (fun y ↦ c y j) U := (contDiffOn_euclidean_iff).1 hc
  have hgrad_cont : ∀ j : Fin m, ContinuousAt (∇ (fun y ↦ c y j)) x₀ := fun j ↦
    (continuousOn_gradient_of_contDiffOn hU (hc_j j)).continuousAt (hU.mem_nhds hx₀U)
  have hA_cont : ContinuousAt A x₀ :=
    continuousAt_pi.2 fun j ↦ continuousAt_pi.2 fun k ↦ (hgrad_cont j).inner continuousAt_const
  have hdet_cont : ContinuousAt (fun x ↦ (A x).det) x₀ :=
    continuous_id.matrix_det.continuousAt.comp hA_cont
  have hinv_cont : ContinuousAt (fun x ↦ (A x)⁻¹) x₀ :=
    (continuousAt_matrix_inv (A x₀) (by simp [hdet0])).comp hA_cont
  have hinv_entry : ∀ i j : Fin m, ContinuousAt (fun x ↦ (A x)⁻¹ i j) x₀ := fun i j ↦
    ((continuous_id : Continuous (id : Matrix (Fin m) (Fin m) ℝ → _)).matrix_elem i
      j).continuousAt.comp hinv_cont
  let q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    -∑ k : Fin m, ((A x)⁻¹ *ᵥ (fun j ↦ c x j)) k • v k
  let s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    s₀ - ∑ k : Fin m, ((A x)⁻¹ *ᵥ (fun j ↦ ⟪∇ (fun y ↦ c y j) x, s₀⟫_ℝ)) k • v k
  have hs0 : s x₀ = s₀ := by
    have hz : (fun j : Fin m ↦ ⟪∇ (fun y ↦ c y j) x₀, s₀⟫_ℝ) = 0 := funext hs₀_lin
    simp only [s, hz, mulVec_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero]
  have hs_cont : ContinuousAt s x₀ := by
    refine continuousAt_const.sub (tendsto_finsetSum Finset.univ fun k _ ↦ ?_)
    have hvec : ContinuousAt (fun x ↦ (A x)⁻¹ *ᵥ (fun j ↦ ⟪∇ (fun y ↦ c y j) x, s₀⟫_ℝ)) x₀ :=
      continuousAt_pi.2 fun i ↦ tendsto_finsetSum Finset.univ fun j _ ↦
        (hinv_entry i j).mul ((hgrad_cont j).inner continuousAt_const)
    exact ((continuous_apply k).continuousAt.comp hvec).smul continuousAt_const
  let actSet := (Finset.univ.filter fun i : Fin n ↦ x₀ i = 0).image fun i ↦ s₀ i
  let aMin : ℝ := (1 / 2 : ℝ) * if h : actSet.Nonempty then actSet.min' h else 1
  have haMin_pos : 0 < aMin := by
    dsimp only [aMin]; split_ifs with h
    · refine mul_pos (by norm_num) ((Finset.lt_min'_iff actSet h).2 fun y hy ↦ ?_)
      rcases Finset.mem_image.1 hy with ⟨i, hi, rfl⟩
      exact hs₀_act i (Finset.mem_filter.1 hi).2
    · norm_num
  let inactSet := (Finset.univ.filter fun i : Fin n ↦ x₀ i ≠ 0).image fun i ↦ x₀ i
  let κ₁ : ℝ := (1 / 2 : ℝ) * if h : inactSet.Nonempty then inactSet.min' h else 1
  have hκ₁_pos : 0 < κ₁ := by
    dsimp only [κ₁]; split_ifs with h
    · refine mul_pos (by norm_num) ((Finset.lt_min'_iff inactSet h).2 fun y hy ↦ ?_)
      rcases Finset.mem_image.1 hy with ⟨i, hi, rfl⟩
      exact lt_of_le_of_ne (hmfcq.1.2 i) (Ne.symm (Finset.mem_filter.1 hi).2)
    · norm_num
  have hev_det : ∀ᶠ x in 𝓝 x₀, 1 / 2 < (A x).det :=
    hdet_cont.eventually (Ioi_mem_nhds (by linarith [hdet0]))
  have hev_inv : ∀ᶠ x in 𝓝 x₀, ∀ j k : Fin m, |(A x)⁻¹ j k| ≤ 2 :=
    Filter.eventually_all.2 fun j ↦ Filter.eventually_all.2 fun k ↦ by
      have hlt : |(A x₀)⁻¹ j k| < 2 := by
        rw [hA0, inv_one]
        by_cases hjk : j = k <;> simp [Matrix.one_apply, hjk]
      exact ((continuous_abs.continuousAt.comp (hinv_entry j k)).eventually
        (Iio_mem_nhds hlt)).mono fun _ h ↦ h.le
  have hev_snorm : ∀ᶠ x in 𝓝 x₀, linfVecNorm (s x) ≤ 1 := by
    have hcont : ContinuousAt (fun x ↦ linfVecNorm (s x)) x₀ :=
      (continuous_norm.comp (PiLp.continuous_ofLp 2 _)).continuousAt.comp hs_cont
    have hlt : linfVecNorm (s x₀) < 1 := by rw [hs0]; linarith [hs₀_norm]
    exact (hcont.eventually (Iio_mem_nhds hlt)).mono fun _ h ↦ h.le
  have hev_act : ∀ᶠ x in 𝓝 x₀, ∀ i : Fin n, x₀ i = 0 → aMin ≤ s x i :=
    Filter.eventually_all.2 fun i ↦ by
      by_cases hi : x₀ i = 0
      · have hle : 2 * aMin ≤ s x₀ i := by
          have hmem : s₀ i ∈ actSet :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
          have hmin : actSet.min' ⟨_, hmem⟩ ≤ s₀ i := Finset.min'_le _ _ hmem
          dsimp only [aMin]; split_ifs with h <;> [rw [hs0]; exact absurd ⟨_, hmem⟩ h]
          linarith
        have hc0 : ContinuousAt (fun x ↦ s x i) x₀ :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp hs_cont
        exact (hc0.eventually (Ioi_mem_nhds (by linarith : aMin < s x₀ i))).mono fun _ h _ ↦ h.le
      · exact Eventually.of_forall fun _ hbad ↦ absurd hbad hi
  have hev_inact : ∀ᶠ x in 𝓝 x₀, ∀ i : Fin n, x₀ i ≠ 0 → κ₁ ≤ x i :=
    Filter.eventually_all.2 fun i ↦ by
      by_cases hi : x₀ i ≠ 0
      · have hle : 2 * κ₁ ≤ x₀ i := by
          have hmem : x₀ i ∈ inactSet :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
          have hmin : inactSet.min' ⟨_, hmem⟩ ≤ x₀ i := Finset.min'_le _ _ hmem
          dsimp only [κ₁]; split_ifs with h <;> [linarith; exact absurd ⟨_, hmem⟩ h]
        have hc0 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) x₀ :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt
        exact (hc0.eventually (Ioi_mem_nhds (by linarith : κ₁ < x₀ i))).mono fun _ h _ ↦ h.le
      · exact Eventually.of_forall fun _ hbad ↦ absurd hbad hi
  have hev_all : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ 1 / 2 < (A x).det ∧
      (∀ j k : Fin m, |(A x)⁻¹ j k| ≤ 2) ∧ linfVecNorm (s x) ≤ 1 ∧
      (∀ i : Fin n, x₀ i = 0 → aMin ≤ s x i) ∧ (∀ i : Fin n, x₀ i ≠ 0 → κ₁ ≤ x i) :=
    Eventually.and (hU.mem_nhds hx₀U)
      (hev_det.and (hev_inv.and (hev_snorm.and (hev_act.and hev_inact))))
  obtain ⟨N₁, hN₁_sub, hN₁_open, hx₀N₁⟩ := _root_.mem_nhds_iff.1 hev_all
  let Cq : ℝ := 2 * (∑ k : Fin m, linfVecNorm (v k)) + 1
  have hCq_pos : 0 < Cq := by
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ linfVecNorm_nonneg (v k)]
  refine ⟨N₁, q, s, Cq, aMin, κ₁, hN₁_open, hx₀N₁, fun x hx ↦ (hN₁_sub hx).1, hCq_pos,
    haMin_pos, hκ₁_pos, hs0, hs_cont, fun x hx ↦ ?_⟩
  obtain ⟨_, hdet, hinv, hsnorm, hact, hinact⟩ := hN₁_sub hx
  have hunit : IsUnit (A x).det := isUnit_iff_ne_zero.2 (by linarith)
  have hmul_inv : A x * (A x)⁻¹ = 1 := Matrix.mul_nonsing_inv (A x) hunit
  have hcancel : ∀ w : Fin m → ℝ, ∀ j : Fin m,
      (∑ k : Fin m, ((A x)⁻¹ *ᵥ w) k * ⟪∇ (fun y ↦ c y j) x, v k⟫_ℝ) = w j := fun w j ↦ by
    have hmat : (A x *ᵥ ((A x)⁻¹ *ᵥ w)) j = w j := by
      rw [Matrix.mulVec_mulVec, hmul_inv, one_mulVec]
    simpa [mulVec, dotProduct, A, mul_comm] using hmat
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, hsnorm, hact, hinact⟩
  · have hsum_j : ⟪∇ (fun y ↦ c y j) x, q x⟫_ℝ =
        -(∑ k : Fin m, ((A x)⁻¹ *ᵥ (fun j' ↦ c x j')) k * ⟪∇ (fun y ↦ c y j) x, v k⟫_ℝ) := by
      simp [q, inner_neg_right, inner_sum, inner_smul_right]
    rw [hsum_j, hcancel]; ring
  · have hsum_j : ⟪∇ (fun y ↦ c y j) x, s x⟫_ℝ = ⟪∇ (fun y ↦ c y j) x, s₀⟫_ℝ -
        (∑ k : Fin m, ((A x)⁻¹ *ᵥ (fun j' ↦ ⟪∇ (fun y ↦ c y j') x, s₀⟫_ℝ)) k *
          ⟪∇ (fun y ↦ c y j) x, v k⟫_ℝ) := by
      simp [s, inner_sub_right, inner_sum, inner_smul_right]
    rw [hsum_j, hcancel]; ring
  · rw [linfVecNorm_le_iff]
    refine ⟨mul_nonneg hCq_pos.le (ncoInfeasibility_nonneg c x), fun i ↦ ?_⟩
    have hcoord : |q x i| ≤ ∑ k : Fin m, |((A x)⁻¹ *ᵥ (fun j ↦ c x j)) k| * |v k i| := by
      have hq_i : q x i = -∑ k : Fin m, ((A x)⁻¹ *ᵥ (fun j ↦ c x j)) k * v k i := by
        simp [q]
      rw [hq_i, abs_neg]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ ↦ by rw [abs_mul])
    have hk_le : ∀ k : Fin m, |((A x)⁻¹ *ᵥ (fun j ↦ c x j)) k| ≤ 2 * ncoInfeasibility c x :=
      fun k ↦ by
        rw [ncoInfeasibility_def, l1VecNorm_def, mulVec, dotProduct]
        calc |∑ j : Fin m, (A x)⁻¹ k j * c x j|
            ≤ ∑ j : Fin m, |(A x)⁻¹ k j * c x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin m, 2 * |c x j| := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hinv k j) (abs_nonneg _)
          _ = 2 * ∑ j : Fin m, |c x j| := (Finset.mul_sum _ _ _).symm
    calc |q x i|
        ≤ ∑ k : Fin m, (2 * ncoInfeasibility c x) * linfVecNorm (v k) :=
          hcoord.trans (Finset.sum_le_sum fun k _ ↦
            mul_le_mul (hk_le k) (abs_apply_le_linfVecNorm (v k) i) (abs_nonneg _)
              (mul_nonneg (by norm_num) (ncoInfeasibility_nonneg c x)))
      _ = (2 * ∑ k : Fin m, linfVecNorm (v k)) * ncoInfeasibility c x := by
          rw [← Finset.mul_sum]; ring
      _ ≤ Cq * ncoInfeasibility c x :=
          mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ Cq by linarith])
            (ncoInfeasibility_nonneg c x)

private lemma trqp_feasible_step_of_correction
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ x q s : EuclideanSpace ℝ (Fin n)} {Cq aMin κ₁ μ Δ : ℝ}
    (hx_orth : x ∈ nonnegOrthant n) (hCq : 0 < Cq) (haMin : 0 < aMin)
    (hq_lin : ∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, q⟫_ℝ = 0)
    (hs_lin : ∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, s⟫_ℝ = 0)
    (hq_norm : linfVecNorm q ≤ Cq * ncoInfeasibility c x) (hs_norm : linfVecNorm s ≤ 1)
    (hs_act : ∀ i : Fin n, x₀ i = 0 → aMin ≤ s i)
    (hx_inact : ∀ i : Fin n, x₀ i ≠ 0 → κ₁ ≤ x i)
    (hμ1 : 2 * Cq ≤ μ) (hμ2 : 2 * Cq / aMin ≤ μ)
    (hΔ_lb : μ * ncoInfeasibility c x ≤ Δ) (hΔ_ub : Δ ≤ κ₁ / 2) :
    IsTRQPFeasible c x Δ (q + (Δ / 2 : ℝ) • s) := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ1
  have hΔ_nn : 0 ≤ Δ := (mul_nonneg hμ_pos.le (ncoInfeasibility_nonneg c x)).trans hΔ_lb
  have hκ₁_nn : 0 ≤ κ₁ := by linarith
  have hd_norm : linfVecNorm (q + (Δ / 2 : ℝ) • s) ≤ Δ := calc
    linfVecNorm (q + (Δ / 2 : ℝ) • s)
        ≤ linfVecNorm q + linfVecNorm ((Δ / 2 : ℝ) • s) := linfVecNorm_add_le _ _
    _ = linfVecNorm q + (Δ / 2) * linfVecNorm s := by
        rw [linfVecNorm_smul_of_nonneg (by positivity)]
    _ ≤ Cq * ncoInfeasibility c x + (Δ / 2) * 1 :=
        add_le_add hq_norm (mul_le_mul_of_nonneg_left hs_norm (by positivity))
    _ ≤ (μ / 2) * ncoInfeasibility c x + Δ / 2 := by
        have := mul_le_mul_of_nonneg_right (by linarith : Cq ≤ μ / 2) (ncoInfeasibility_nonneg c x)
        linarith
    _ ≤ Δ := by linarith
  refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, hd_norm⟩
  · rw [inner_add_right, inner_smul_right, hs_lin j, mul_zero, add_zero]; exact hq_lin j
  · by_cases hi : x₀ i = 0
    · have hCq_le : Cq ≤ (aMin / 2) * μ := by linarith [(div_le_iff₀ haMin).1 hμ2]
      have hq_i : -q i ≤ Cq * ncoInfeasibility c x :=
        (neg_le_abs (q i)).trans ((abs_apply_le_linfVecNorm q i).trans hq_norm)
      have hCqh : Cq * ncoInfeasibility c x ≤ (Δ / 2) * aMin := calc
        Cq * ncoInfeasibility c x ≤ ((aMin / 2) * μ) * ncoInfeasibility c x :=
          mul_le_mul_of_nonneg_right hCq_le (ncoInfeasibility_nonneg c x)
        _ = (aMin / 2) * (μ * ncoInfeasibility c x) := by ring
        _ ≤ (aMin / 2) * Δ := mul_le_mul_of_nonneg_left hΔ_lb (by positivity)
        _ = (Δ / 2) * aMin := by ring
      have hs_i : (Δ / 2) * aMin ≤ (Δ / 2) * s i :=
        mul_le_mul_of_nonneg_left (hs_act i hi) (by positivity)
      have hxi : 0 ≤ x i := (mem_nonnegOrthant_iff x).1 hx_orth i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · have hdi : -(κ₁ / 2) ≤ (q + (Δ / 2 : ℝ) • s) i :=
        (abs_le.1 ((abs_apply_le_linfVecNorm _ i).trans (hd_norm.trans hΔ_ub))).1
      linarith [hx_inact i hi]

/-- Local `(TR-QP)` feasibility near any `x₀ ∈ X` satisfying `IsNCOMFCQ c x₀`. -/
theorem exists_local_trqp_feasible_near_mfcq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} (hA : HasNCOAssumptions f c X M)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀X : x₀ ∈ X) (hmfcq : IsNCOMFCQ c x₀) :
    ∃ (N₀ : Set (EuclideanSpace ℝ (Fin n))) (μ κ : ℝ),
      IsOpen N₀ ∧ x₀ ∈ N₀ ∧ 0 < μ ∧ 0 < κ ∧
      ∀ x ∈ N₀ ∩ X, x ∈ nonnegOrthant n →
        ∀ Δ : ℝ, μ * ncoInfeasibility c x ≤ Δ → Δ ≤ κ →
          ∃ d : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c x Δ d := by
  obtain ⟨_, _, ⟨U, hU, hXU, _, hc⟩, _⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  obtain ⟨p, hp_lin, hp_act⟩ := hmfcq.2.2
  let K : ℝ := 2 * (linfVecNorm p + 1)
  have hK : 2 ≤ K := by linarith [linfVecNorm_nonneg p]
  have hK_pos : 0 < K := by linarith
  let s₀ : EuclideanSpace ℝ (Fin n) := K⁻¹ • p
  have hs₀_norm : linfVecNorm s₀ ≤ 1 / 2 := by
    rw [linfVecNorm_smul_of_nonneg (inv_nonneg.2 hK_pos.le), inv_mul_le_iff₀ hK_pos]
    linarith
  obtain ⟨N₁, q, s, Cq, aMin, κ₁, hN₁_open, hx₀N₁, _, hCq, haMin, hκ₁, _, _, hprop⟩ :=
    exists_local_mfcq_correction hU hc (hXU hx₀X) hmfcq
      (fun j ↦ by simp [s₀, inner_smul_right, hp_lin j])
      (fun i hi ↦ mul_pos (inv_pos.2 hK_pos) (hp_act i hi)) hs₀_norm
  let μ : ℝ := max (2 * Cq) (2 * Cq / aMin)
  let κ : ℝ := κ₁ / 2
  refine ⟨N₁, μ, κ, hN₁_open, hx₀N₁, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    half_pos hκ₁, fun x hx hx_orth Δ hΔ_lb hΔ_ub ↦ ?_⟩
  obtain ⟨hq_lin, hs_lin, hq_norm, hs_norm, hs_act, hx_inact⟩ := hprop x hx.1
  exact ⟨q x + (Δ / 2 : ℝ) • s x, trqp_feasible_step_of_correction hx_orth hCq haMin hq_lin
    hs_lin hq_norm hs_norm hs_act hx_inact (le_max_left _ _) (le_max_right _ _) hΔ_lb hΔ_ub⟩

/-- Strong local `(TR-QP)` feasibility, reduction, Armijo, and quadratic infeasibility bounds
near a feasible `IsNCOMFCQ` non-KKT point `x₀ ∈ X`. -/
theorem exists_local_trqp_bounds_near_mfcq_non_kkt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} (hA : HasNCOAssumptions f c X M)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀X : x₀ ∈ X) (hmfcq : IsNCOMFCQ c x₀)
    (hnotkkt : ∀ lam mu, ¬ IsNCOKKT f c x₀ lam mu)
    {W₁ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {M_W σ : ℝ}
    (hW : ∀ x ∈ X, ‖W₁ x‖ ≤ M_W) (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ (N₀ : Set (EuclideanSpace ℝ (Fin n))) (ε μ κ M_loc : ℝ),
      IsOpen N₀ ∧ x₀ ∈ N₀ ∧ 0 < ε ∧ 0 < μ ∧ 0 < κ ∧ M ≤ M_loc ∧
      ∀ x ∈ N₀ ∩ X, x ∈ nonnegOrthant n →
        ∀ Δ : ℝ, μ * ncoInfeasibility c x ≤ Δ → Δ ≤ κ →
          (∃ d₀ : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c x Δ d₀ ∧
            (1 / 3 : ℝ) * Δ * ε ≤ funnelPredObjRed f (W₁ x) x d₀) ∧
          ∀ d : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c x Δ d →
            ncoInfeasibility c (x + d) ≤ (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * M_loc * Δ ^ 2 ∧
            ((1 / 3 : ℝ) * Δ * ε ≤ funnelPredObjRed f (W₁ x) x d →
              σ * funnelPredObjRed f (W₁ x) x d ≤ funnelActualObjRed f x d ∧
              Δ * σ * ncoInfeasibility c (x + d) ≤ funnelActualObjRed f x d) := by
  obtain ⟨_, _, ⟨U, hU, hXU, hf, hc⟩, hM, _⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  obtain ⟨r_U, M_loc, hr_U, hM_le, hM_loc, hcb_sub, hhess⟩ :=
    exists_local_hessian_bound hU hf hc (hXU hx₀X) hM
  obtain ⟨p, hp_lin, hp_act, hp_neg⟩ := exists_descent_of_feasible_not_kkt hmfcq.1 hnotkkt
  obtain ⟨q₀, hq₀_lin, hq₀_act⟩ := hmfcq.2.2
  let t₁ : ℝ := (-⟪∇ f x₀, p⟫_ℝ) / (2 * (|⟪∇ f x₀, q₀⟫_ℝ| + 1))
  have ht₁_pos : 0 < t₁ := div_pos (neg_pos.2 hp_neg) (by positivity)
  let p₂ : EuclideanSpace ℝ (Fin n) := p + t₁ • q₀
  have hp₂_neg : ⟪∇ f x₀, p₂⟫_ℝ < 0 := by
    have hden : (0 : ℝ) < |⟪∇ f x₀, q₀⟫_ℝ| + 1 := by positivity
    have h1 : t₁ * |⟪∇ f x₀, q₀⟫_ℝ| ≤ (-⟪∇ f x₀, p⟫_ℝ) / 2 := by
      dsimp only [t₁]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : t₁ * ⟪∇ f x₀, q₀⟫_ℝ ≤ t₁ * |⟪∇ f x₀, q₀⟫_ℝ| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) ht₁_pos.le
    rw [inner_add_right, inner_smul_right]; linarith
  let K : ℝ := 2 * (linfVecNorm p₂ + 1)
  have hK_ge : 2 ≤ K := by linarith [linfVecNorm_nonneg p₂]
  have hK_pos : 0 < K := by linarith
  let s₀ : EuclideanSpace ℝ (Fin n) := K⁻¹ • p₂
  have hs₀_lin : ∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x₀, s₀⟫_ℝ = 0 := fun j ↦ by
    simp [s₀, p₂, inner_add_right, inner_smul_right, hp_lin j, hq₀_lin j]
  have hs₀_act : ∀ i : Fin n, x₀ i = 0 → 0 < s₀ i := fun i hi ↦ by
    have hp_nn : 0 ≤ p i := hp_act i hi
    have hq_pos : 0 < q₀ i := hq₀_act i hi
    change 0 < K⁻¹ * (p i + t₁ * q₀ i)
    exact mul_pos (inv_pos.2 hK_pos) (add_pos_of_nonneg_of_pos hp_nn (mul_pos ht₁_pos hq_pos))
  have hs₀_norm : linfVecNorm s₀ ≤ 1 / 2 := by
    rw [linfVecNorm_smul_of_nonneg (inv_nonneg.2 hK_pos.le), inv_mul_le_iff₀ hK_pos]
    linarith
  let ε : ℝ := -⟪∇ f x₀, s₀⟫_ℝ
  have hε_pos : 0 < ε := neg_pos.2 (by
    dsimp only [s₀]
    rw [inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hK_pos) hp₂_neg)
  obtain ⟨N₁, q, s, Cq, aMin, κ₁, hN₁_open, hx₀N₁, _, hCq, haMin, hκ₁, hs0, hs_cont, hprop⟩ :=
    exists_local_mfcq_correction hU hc (hXU hx₀X) hmfcq hs₀_lin hs₀_act hs₀_norm
  have hgradf_cont : ContinuousAt (∇ f) x₀ :=
    (continuousOn_gradient_of_contDiffOn hU hf).continuousAt (hU.mem_nhds (hXU hx₀X))
  let Gf : ℝ := ‖∇ f x₀‖ + 1
  have hGf_pos : 0 < Gf := by positivity
  have hev_slope : ∀ᶠ x in 𝓝 x₀, ⟪∇ f x, s x⟫_ℝ ≤ -(5 / 6 : ℝ) * ε := by
    have hc : ContinuousAt (fun x ↦ ⟪∇ f x, s x⟫_ℝ) x₀ := hgradf_cont.inner hs_cont
    have hlt : ⟪∇ f x₀, s x₀⟫_ℝ < -(5 / 6 : ℝ) * ε := by rw [hs0]; linarith [hε_pos]
    exact (hc.eventually (Iio_mem_nhds hlt)).mono fun _ h ↦ h.le
  have hev_gfnorm : ∀ᶠ x in 𝓝 x₀, ‖∇ f x‖ ≤ Gf :=
    ((continuous_norm.continuousAt.comp hgradf_cont).eventually
      (Iio_mem_nhds (lt_add_one ‖∇ f x₀‖))).mono fun _ h ↦ h.le
  have hev_ball : Metric.ball x₀ (r_U / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hr_U)
  obtain ⟨N₀, hN₀_sub, hN₀_open, hx₀N₀⟩ := _root_.mem_nhds_iff.1
    (Filter.Eventually.and (hN₁_open.mem_nhds hx₀N₁)
      (Filter.Eventually.and hev_ball (Filter.Eventually.and hev_slope hev_gfnorm)))
  have hMW_nn : 0 ≤ M_W := (norm_nonneg (W₁ x₀)).trans (hW x₀ hx₀X)
  obtain ⟨μ, hμ_pos, hμ1, hμ2, hμ3⟩ :
      ∃ μ : ℝ, 0 < μ ∧ 2 * Cq ≤ μ ∧ 2 * Cq / aMin ≤ μ ∧ (24 * Gf * Real.sqrt n * Cq) / ε ≤ μ :=
    ⟨max (2 * Cq) (max (2 * Cq / aMin) ((24 * Gf * Real.sqrt n * Cq) / ε)),
      lt_of_lt_of_le (by positivity) (le_max_left _ _), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨κ, hκ_pos, hκ_k1, hκ_r, hκ_quad, hκ_arm, hκ_one, hκ_inf⟩ :
      ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ₁ / 2 ∧
        κ * (2 * (Real.sqrt n + 1)) ≤ r_U ∧
        κ * (12 * (M_W * n + 1)) ≤ ε ∧
        κ * (3 * ((M_W + M_loc) * n + 1)) ≤ 2 * (1 - σ) * ε ∧
        κ ≤ 1 ∧
        κ * (3 * ((m : ℝ) * (n : ℝ) * M_loc + 1)) ≤ 2 * ε := by
    have h1σ : 0 < 1 - σ := sub_pos.2 hσ₁
    let k0 : ℝ := min (κ₁ / 2) (min (r_U / (2 * (Real.sqrt n + 1)))
      (min (ε / (12 * (M_W * n + 1)))
        (min ((2 * (1 - σ) * ε) / (3 * ((M_W + M_loc) * n + 1)))
          (min 1 ((2 * ε) / (3 * ((m : ℝ) * (n : ℝ) * M_loc + 1)))))))
    refine ⟨k0, lt_min (half_pos hκ₁) (lt_min (div_pos hr_U (by positivity))
        (lt_min (div_pos hε_pos (by positivity)) (lt_min (div_pos (by positivity) (by positivity))
          (lt_min one_pos (div_pos (by positivity) (by positivity)))))),
      min_le_left _ _,
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀ (by positivity)).1
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (le_div_iff₀ (by positivity)).1
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))),
      (le_div_iff₀ (by positivity)).1
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  refine ⟨N₀, ε, μ, κ, M_loc, hN₀_open, hx₀N₀, hε_pos, hμ_pos, hκ_pos, hM_le, ?_⟩
  intro x hx hx_orth Δ hΔ_lb hΔ_ub
  have hxN₁ : x ∈ N₁ := (hN₀_sub hx.1).1
  have hx_ball : dist x x₀ < r_U / 2 := (hN₀_sub hx.1).2.1
  have hslope : ⟪∇ f x, s x⟫_ℝ ≤ -(5 / 6 : ℝ) * ε := (hN₀_sub hx.1).2.2.1
  have hgfnorm : ‖∇ f x‖ ≤ Gf := (hN₀_sub hx.1).2.2.2
  have hΔ_nn : 0 ≤ Δ := (mul_nonneg hμ_pos.le (ncoInfeasibility_nonneg c x)).trans hΔ_lb
  obtain ⟨hq_lin, hs_lin, hq_norm, hs_norm, hs_act, hx_inact⟩ := hprop x hxN₁
  have hd₀_feas : IsTRQPFeasible c x Δ (q x + (Δ / 2 : ℝ) • s x) :=
    trqp_feasible_step_of_correction hx_orth hCq haMin hq_lin hs_lin hq_norm hs_norm hs_act
      hx_inact hμ1 hμ2 hΔ_lb (hΔ_ub.trans hκ_k1)
  have hpred_d₀ : (1 / 3 : ℝ) * Δ * ε ≤ funnelPredObjRed f (W₁ x) x (q x + (Δ / 2 : ℝ) • s x) := by
    let d₀ := q x + (Δ / 2 : ℝ) • s x
    have hpred_eq : funnelPredObjRed f (W₁ x) x d₀ =
        -(1 / 2 : ℝ) * (d₀.ofLp ⬝ᵥ (W₁ x *ᵥ d₀.ofLp)) - ⟪∇ f x, q x⟫_ℝ -
          (Δ / 2 : ℝ) * ⟪∇ f x, s x⟫_ℝ := by
      rw [funnelPredObjRed_eq, show d₀ = q x + (Δ / 2 : ℝ) • s x from rfl,
        inner_add_right, inner_smul_right]
      ring
    have hquad_d₀ : (1 / 2 : ℝ) * (d₀.ofLp ⬝ᵥ (W₁ x *ᵥ d₀.ofLp)) ≤ (1 / 24 : ℝ) * Δ * ε := by
      have h1 : (1 / 2 : ℝ) * (d₀.ofLp ⬝ᵥ (W₁ x *ᵥ d₀.ofLp)) ≤ (M_W / 2) * ‖d₀‖ ^ 2 := by
        have := (abs_le.1 ((abs_dotProduct_mulVec_self_le_l2OpNorm (W₁ x) d₀).trans
          (mul_le_mul_of_nonneg_right (hW x hx.2) (sq_nonneg _)))).2
        linarith
      have h2 : ‖d₀‖ ^ 2 ≤ (n : ℝ) * Δ ^ 2 :=
        (norm_sq_le_card_mul_linfVecNorm_sq d₀).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfVecNorm_nonneg _) hd₀_feas.2 2)
            (Nat.cast_nonneg n))
      have h3 : Δ * (12 * (M_W * n + 1)) ≤ ε :=
        (mul_le_mul_of_nonneg_right hΔ_ub (by positivity)).trans hκ_quad
      have hΔ_bnd : (M_W / 2) * (n : ℝ) * Δ ≤ (1 / 24 : ℝ) * ε := calc
        (M_W / 2) * (n : ℝ) * Δ = (1 / 24 : ℝ) * (Δ * (12 * (M_W * n))) := by ring
        _ ≤ (1 / 24 : ℝ) * (Δ * (12 * (M_W * n + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num))
              hΔ_nn) (by norm_num)
        _ ≤ (1 / 24 : ℝ) * ε := mul_le_mul_of_nonneg_left h3 (by norm_num)
      calc (1 / 2 : ℝ) * (d₀.ofLp ⬝ᵥ (W₁ x *ᵥ d₀.ofLp))
          ≤ (M_W / 2) * ((n : ℝ) * Δ ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
        _ = Δ * ((M_W / 2) * (n : ℝ) * Δ) := by ring
        _ ≤ Δ * ((1 / 24 : ℝ) * ε) := mul_le_mul_of_nonneg_left hΔ_bnd hΔ_nn
        _ = (1 / 24 : ℝ) * Δ * ε := by ring
    have hq_term : ⟪∇ f x, q x⟫_ℝ ≤ (1 / 24 : ℝ) * Δ * ε := calc
      ⟪∇ f x, q x⟫_ℝ ≤ ‖∇ f x‖ * ‖q x‖ := real_inner_le_norm _ _
      _ ≤ Gf * (Real.sqrt n * linfVecNorm (q x)) := mul_le_mul hgfnorm
            (norm_le_sqrt_card_mul_linfVecNorm (q x)) (norm_nonneg _) hGf_pos.le
      _ ≤ Gf * (Real.sqrt n * (Cq * ncoInfeasibility c x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_norm (Real.sqrt_nonneg n))
              hGf_pos.le
      _ = ((24 * Gf * Real.sqrt n * Cq) / ε) * (ε / 24) * ncoInfeasibility c x := by
            field_simp [hε_pos.ne']
      _ ≤ μ * (ε / 24) * ncoInfeasibility c x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ3 (by positivity))
              (ncoInfeasibility_nonneg c x)
      _ = (ε / 24) * (μ * ncoInfeasibility c x) := by ring
      _ ≤ (ε / 24) * Δ := mul_le_mul_of_nonneg_left hΔ_lb (by positivity)
      _ = (1 / 24 : ℝ) * Δ * ε := by ring
    have hs_term : (5 / 12 : ℝ) * Δ * ε ≤ -(Δ / 2 : ℝ) * ⟪∇ f x, s x⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hslope (by positivity : (0 : ℝ) ≤ Δ / 2)
      linarith
    rw [hpred_eq]; linarith
  refine ⟨⟨q x + (Δ / 2 : ℝ) • s x, hd₀_feas, hpred_d₀⟩, fun d hd_feas ↦ ?_⟩
  have hseg_cb : segment ℝ x (x + d) ⊆ Metric.closedBall x₀ r_U := by
    have hx_cb : x ∈ Metric.closedBall x₀ r_U := by
      rw [Metric.mem_closedBall]; linarith [hx_ball, hr_U]
    have h1 : Δ * (2 * (Real.sqrt n + 1)) ≤ r_U :=
      (mul_le_mul_of_nonneg_right hΔ_ub (by positivity)).trans hκ_r
    have hd_len : ‖d‖ ≤ r_U / 2 := calc
      ‖d‖ ≤ Real.sqrt n * linfVecNorm d := norm_le_sqrt_card_mul_linfVecNorm d
      _ ≤ Real.sqrt n * Δ := mul_le_mul_of_nonneg_left hd_feas.2 (Real.sqrt_nonneg n)
      _ ≤ (Real.sqrt n + 1) * Δ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hΔ_nn
      _ = (1 / 2 : ℝ) * (Δ * (2 * (Real.sqrt n + 1))) := by ring
      _ ≤ (1 / 2 : ℝ) * r_U := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = r_U / 2 := by ring
    have hxd_cb : x + d ∈ Metric.closedBall x₀ r_U := by
      rw [Metric.mem_closedBall, dist_eq_norm, show x + d - x₀ = (x - x₀) + d by abel]
      have htri := norm_add_le (x - x₀) d
      rw [← dist_eq_norm x x₀] at htri; linarith
    exact (convex_closedBall x₀ r_U).segment_subset hx_cb hxd_cb
  have hsegU : segment ℝ x (x + d) ⊆ U := hseg_cb.trans hcb_sub
  have hinf_le : ncoInfeasibility c (x + d) ≤ (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * M_loc * Δ ^ 2 :=
    (ncoInfeasibility_add_le_of_segment_bound hU hc hsegU
      (fun z hz j ↦ (hhess z (hseg_cb hz)).2 j) hd_feas).trans_eq (by ring)
  refine ⟨hinf_le, fun hpred_lb ↦ ?_⟩
  have herr := funnelActualObjRed_sub_predObjRed_abs_le hU hf hsegU
    (fun z hz ↦ (hhess z (hseg_cb hz)).1) (hW x hx.2) hd_feas.2
  have harm_r : Δ * (3 * ((M_W + M_loc) * n + 1)) ≤ 2 * (1 - σ) * ε :=
    (mul_le_mul_of_nonneg_right hΔ_ub (by positivity)).trans hκ_arm
  have htail_lin : ((M_W + M_loc) / 2) * (n : ℝ) * Δ ≤ (1 - σ) * ((1 / 3 : ℝ) * ε) := calc
    ((M_W + M_loc) / 2) * (n : ℝ) * Δ = (1 / 6 : ℝ) * (Δ * (3 * ((M_W + M_loc) * n))) := by ring
    _ ≤ (1 / 6 : ℝ) * (Δ * (3 * ((M_W + M_loc) * n + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num))
          hΔ_nn) (by norm_num)
    _ ≤ (1 / 6 : ℝ) * (2 * (1 - σ) * ε) := mul_le_mul_of_nonneg_left harm_r (by norm_num)
    _ = (1 - σ) * ((1 / 3 : ℝ) * ε) := by ring
  have htail_arm : ((M_W + M_loc) / 2) * (n : ℝ) * Δ ^ 2 ≤ (1 - σ) * ((1 / 3 : ℝ) * Δ * ε) := calc
    ((M_W + M_loc) / 2) * (n : ℝ) * Δ ^ 2 = Δ * (((M_W + M_loc) / 2) * (n : ℝ) * Δ) := by ring
    _ ≤ Δ * ((1 - σ) * ((1 / 3 : ℝ) * ε)) := mul_le_mul_of_nonneg_left htail_lin hΔ_nn
    _ = (1 - σ) * ((1 / 3 : ℝ) * Δ * ε) := by ring
  have harm : σ * funnelPredObjRed f (W₁ x) x d ≤ funnelActualObjRed f x d := by
    have h1 := (abs_le.1 herr).1
    have h2 : (1 - σ) * ((1 / 3 : ℝ) * Δ * ε) ≤ (1 - σ) * funnelPredObjRed f (W₁ x) x d :=
      mul_le_mul_of_nonneg_left hpred_lb (sub_pos.2 hσ₁).le
    linarith
  have hΔ_sq : Δ ^ 2 ≤ Δ := by rw [sq]; exact mul_le_of_le_one_right hΔ_nn (hΔ_ub.trans hκ_one)
  have hinf_r : Δ * (3 * ((m : ℝ) * (n : ℝ) * M_loc + 1)) ≤ 2 * ε :=
    (mul_le_mul_of_nonneg_right hΔ_ub (by positivity)).trans hκ_inf
  have hinf_eps : ncoInfeasibility c (x + d) ≤ (1 / 3 : ℝ) * ε := calc
    ncoInfeasibility c (x + d)
        ≤ (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * M_loc * Δ ^ 2 := hinf_le
    _ ≤ (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * M_loc * Δ :=
        mul_le_mul_of_nonneg_left hΔ_sq (by positivity)
    _ = (1 / 6 : ℝ) * (Δ * (3 * ((m : ℝ) * (n : ℝ) * M_loc))) := by ring
    _ ≤ (1 / 6 : ℝ) * (Δ * (3 * ((m : ℝ) * (n : ℝ) * M_loc + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num))
          hΔ_nn) (by norm_num)
    _ ≤ (1 / 6 : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left hinf_r (by norm_num)
    _ = (1 / 3 : ℝ) * ε := by ring
  have hΔσh : Δ * σ * ncoInfeasibility c (x + d) ≤ funnelActualObjRed f x d := by
    have h1 : Δ * σ * ncoInfeasibility c (x + d) ≤ Δ * σ * ((1 / 3 : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left hinf_eps (mul_nonneg hΔ_nn hσ₀.le)
    have h2 : Δ * σ * ((1 / 3 : ℝ) * ε) = σ * ((1 / 3 : ℝ) * Δ * ε) := by ring
    have h3 : σ * ((1 / 3 : ℝ) * Δ * ε) ≤ σ * funnelPredObjRed f (W₁ x) x d :=
      mul_le_mul_of_nonneg_left hpred_lb hσ₀.le
    linarith
  exact ⟨harm, hΔσh⟩

/-- Near any feasible `IsNCOMFCQ` non-KKT point `x₀ ∈ X`, there exist an open neighborhood
`N₀ ∋ x₀` and `ε, μ, κ > 0` such that for every `x ∈ N₀ ∩ X ∩ nonnegOrthant n` and `Δ` with
`μ * h(x) ≤ Δ ≤ κ`, `(TR-QP)` admits a feasible step with `Δm_f ≥ (1 / 3) * Δ * ε`, and every
`(TR-QP)`-feasible step achieving at least `(1 / 3) * Δ * ε` satisfies both `σ * Δm_f ≤ Δf` and
`Δ * σ * h(x + d) ≤ Δf`. -/
theorem exists_local_sufficient_reduction_near_mfcq_non_kkt
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} (hA : HasNCOAssumptions f c X M)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀X : x₀ ∈ X) (hmfcq : IsNCOMFCQ c x₀)
    (hnotkkt : ∀ lam mu, ¬ IsNCOKKT f c x₀ lam mu)
    {W₁ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {M_W σ : ℝ}
    (hW : ∀ x ∈ X, ‖W₁ x‖ ≤ M_W) (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ (N₀ : Set (EuclideanSpace ℝ (Fin n))) (ε μ κ : ℝ),
      IsOpen N₀ ∧ x₀ ∈ N₀ ∧ 0 < ε ∧ 0 < μ ∧ 0 < κ ∧
      ∀ x ∈ N₀ ∩ X, x ∈ nonnegOrthant n →
        ∀ Δ : ℝ, μ * ncoInfeasibility c x ≤ Δ → Δ ≤ κ →
          (∃ d₀ : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c x Δ d₀ ∧
            (1 / 3 : ℝ) * Δ * ε ≤ funnelPredObjRed f (W₁ x) x d₀) ∧
          ∀ d : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c x Δ d →
            (1 / 3 : ℝ) * Δ * ε ≤ funnelPredObjRed f (W₁ x) x d →
              σ * funnelPredObjRed f (W₁ x) x d ≤ funnelActualObjRed f x d ∧
              Δ * σ * ncoInfeasibility c (x + d) ≤ funnelActualObjRed f x d := by
  obtain ⟨N₀, ε, μ, κ, _, hN₀, hx₀, hε, hμ, hκ, _, hprop⟩ :=
    exists_local_trqp_bounds_near_mfcq_non_kkt hA hx₀X hmfcq hnotkkt hW hσ₀ hσ₁
  exact ⟨N₀, ε, μ, κ, hN₀, hx₀, hε, hμ, hκ, fun x hx hx_orth Δ h1 h2 ↦
    ⟨(hprop x hx hx_orth Δ h1 h2).1,
      fun d hd hpred ↦ ((hprop x hx hx_orth Δ h1 h2).2 d hd).2 hpred⟩⟩

end Lemma4LocalReduction

/-! ### 5. Finite Inner-Loop Termination (`05-convergence.tex:214-258`, Lemma 5) -/

section Lemma5FiniteInnerLoop

variable {n m : ℕ}

/-- When `W₁` is positive semidefinite and `0 ≤ Δ`, every `(NCO)` KKT point `x` makes `d = 0`
globally optimal for `(TR-QP)`. -/
theorem isTRQPPrimalOpt_zero_of_isNCOKKT_posSemidef {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₁ : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {lam : EuclideanSpace ℝ (Fin m)} {mu : EuclideanSpace ℝ (Fin n)}
    (hW : W₁.PosSemidef) (hΔ : 0 ≤ Δ) (hkkt : IsNCOKKT f c x lam mu) :
    IsTRQPPrimalOpt f c W₁ x Δ 0 := by
  have hqp := isQPSubproblemOpt_of_kkt hW
    ((isNCOKKT_iff_qpSubproblemKKT_zero f c W₁ x lam mu).1 hkkt)
  refine ⟨⟨hqp.feasible, ?_⟩, fun q hq ↦ hqp.le_of_feasible hq.1⟩
  rw [(linfVecNorm_eq_zero_iff (0 : EuclideanSpace ℝ (Fin n))).2 rfl]
  exact hΔ

/-- Exact KKT characterization at `d = 0` when `W₁.PosSemidef` and `0 < Δ`: `d = 0` solves
`(TR-QP)` iff `x` admits `(NCO)` KKT multipliers `(λ, μ)`. -/
theorem isTRQPPrimalOpt_zero_iff_exists_isNCOKKT {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₁ : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hW : W₁.PosSemidef) (hΔ : 0 < Δ) :
    IsTRQPPrimalOpt f c W₁ x Δ 0 ↔ ∃ lam mu, IsNCOKKT f c x lam mu := by
  have hsymm : W₁.IsSymm := by
    ext i j
    simpa [Matrix.conjTranspose] using congr_fun (congr_fun hW.isHermitian.eq i) j
  exact ⟨fun hopt ↦ isNCOKKT_of_zero_solves_trqp hsymm hΔ hopt,
    fun ⟨lam, mu, hkkt⟩ ↦ isTRQPPrimalOpt_zero_of_isNCOKKT_posSemidef hW hΔ.le hkkt⟩

/-- At any infeasible point `x` (`0 < h(x)`), there exists `ΔMin > 0` such that `(TR-QP)` is
infeasible for all `Δ < ΔMin`. -/
theorem not_isTRQPFeasible_of_lt_violation
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hh : 0 < ncoInfeasibility c x) :
    ∃ ΔMin > 0, ∀ Δ : ℝ, Δ < ΔMin → ∀ d : EuclideanSpace ℝ (Fin n),
      ¬ IsTRQPFeasible c x Δ d := by
  have hc_ne : ∃ j : Fin m, c x j ≠ 0 := by
    by_contra hall
    apply hh.ne'
    rw [ncoInfeasibility_eq_zero_iff]
    ext j
    exact not_not.1 fun hj ↦ hall ⟨j, hj⟩
  obtain ⟨j, hcj⟩ := hc_ne
  let g : EuclideanSpace ℝ (Fin n) := ∇ (fun y ↦ c y j) x
  let ΔMin : ℝ := |c x j| / (l1VecNorm g + 1)
  have hg_pos : 0 < l1VecNorm g + 1 := add_pos_of_nonneg_of_pos (l1VecNorm_nonneg g) one_pos
  have hΔMin_pos : 0 < ΔMin := div_pos (abs_pos.2 hcj) hg_pos
  refine ⟨ΔMin, hΔMin_pos, fun Δ hΔ d hd ↦ ?_⟩
  have hΔ_nn : 0 ≤ Δ := (linfVecNorm_nonneg d).trans hd.2
  have hinner_le : |⟪g, d⟫_ℝ| ≤ l1VecNorm g * linfVecNorm d := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, l1VecNorm_def, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [star_trivial, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_linfVecNorm d i) (abs_nonneg (g i))
  have hlt : |⟪g, d⟫_ℝ| < |c x j| := calc
    |⟪g, d⟫_ℝ| ≤ l1VecNorm g * linfVecNorm d := hinner_le
    _ ≤ l1VecNorm g * Δ := mul_le_mul_of_nonneg_left hd.2 (l1VecNorm_nonneg g)
    _ ≤ (l1VecNorm g + 1) * Δ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hΔ_nn
    _ < (l1VecNorm g + 1) * ΔMin := mul_lt_mul_of_pos_left hΔ hg_pos
    _ = |c x j| := mul_div_cancel₀ _ hg_pos.ne'
  have heq : c x j = -⟪g, d⟫_ℝ := eq_neg_of_add_eq_zero_left (hd.1.1 j)
  have habs : |c x j| = |⟪g, d⟫_ℝ| := by rw [heq, abs_neg]
  linarith

/-- At a feasible non-KKT point `x ∈ X` (`IsNCOFeasible c x`) under `HasNCOAssumptions f c X M`,
for all `0 < Δ ≤ ΔMax` (`ΔMax > 0`), `(TR-QP)` is feasible and every globally optimal step `d`
satisfies switching and Armijo/funnel `f`-step acceptance. -/
theorem feasible_zero_violation_accepts_f_step_of_small_radius
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} (hA : HasNCOAssumptions f c X M)
    {x : EuclideanSpace ℝ (Fin n)} (hxX : x ∈ X) (hfeas : IsNCOFeasible c x)
    (hnotkkt : ∀ lam mu, ¬ IsNCOKKT f c x lam mu)
    {W₁ : Matrix (Fin n) (Fin n) ℝ} {M_W β δ σ τ : ℝ}
    (hW : ‖W₁‖ ≤ M_W) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hσ₁ : σ < 1) (hτ : 0 < τ) :
    ∃ ΔMax > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ ΔMax →
      (∃ d₀ : EuclideanSpace ℝ (Fin n), IsTRQPPrimalOpt f c W₁ x Δ d₀) ∧
      ∀ d : EuclideanSpace ℝ (Fin n), IsTRQPPrimalOpt f c W₁ x Δ d →
        funnelSwitching δ (funnelPredObjRed f W₁ x d) (ncoInfeasibility c x) ∧
        funnelOptimalityAccepted β δ σ τ (ncoInfeasibility c x)
          (ncoInfeasibility c (x + d)) (funnelPredObjRed f W₁ x d) (funnelActualObjRed f x d) := by
  classical
  obtain ⟨_, _, ⟨U, hU, hXU, hf, hc⟩, hM, _⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  obtain ⟨r_U, M_loc, hr_U, _, hM_loc, hcb_sub, hhess⟩ :=
    exists_local_hessian_bound hU hf hc (hXU hxX) hM
  obtain ⟨s, hs_lin, hs_act, hs_neg⟩ := exists_descent_of_feasible_not_kkt hfeas hnotkkt
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs_neg
  have hs_norm_pos : 0 < linfVecNorm s :=
    lt_of_le_of_ne (linfVecNorm_nonneg s) (Ne.symm ((linfVecNorm_eq_zero_iff s).not.2 hs_ne))
  let s₀ : EuclideanSpace ℝ (Fin n) := (linfVecNorm s)⁻¹ • s
  have hs₀_norm : linfVecNorm s₀ = 1 := by
    rw [linfVecNorm_smul_of_nonneg (inv_nonneg.2 hs_norm_pos.le),
      inv_mul_cancel₀ hs_norm_pos.ne']
  have hs₀_lin : ∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, s₀⟫_ℝ = 0 := fun j ↦ by
    simp [s₀, inner_smul_right, hs_lin j]
  have hs₀_act : ∀ i : Fin n, x i = 0 → 0 ≤ s₀ i := fun i hi ↦
    mul_nonneg (inv_nonneg.2 hs_norm_pos.le) (hs_act i hi)
  let η : ℝ := -⟪∇ f x, s₀⟫_ℝ
  have hη_pos : 0 < η := neg_pos.2 (by
    dsimp only [s₀]
    rw [inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hs_norm_pos) hs_neg)
  let inactSet := (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).image fun i ↦ x i
  let κ₁ : ℝ := if h : inactSet.Nonempty then inactSet.min' h else 1
  have hκ₁_pos : 0 < κ₁ := by
    dsimp only [κ₁]; split_ifs with h
    · refine (Finset.lt_min'_iff inactSet h).2 fun y hy ↦ ?_
      rcases Finset.mem_image.1 hy with ⟨i, hi, rfl⟩
      exact lt_of_le_of_ne (hfeas.2 i) (Ne.symm (Finset.mem_filter.1 hi).2)
    · exact one_pos
  have hx_inact : ∀ i : Fin n, x i ≠ 0 → κ₁ ≤ x i := fun i hi ↦ by
    have hmem : x i ∈ inactSet :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
    dsimp only [κ₁]
    split_ifs with h
    · exact Finset.min'_le _ _ hmem
    · exact absurd ⟨_, hmem⟩ h
  have hMW_nn : 0 ≤ M_W := (norm_nonneg W₁).trans hW
  obtain ⟨ΔMax, hΔMax_pos, hΔ_k1, hΔ_r, hΔ_quad, hΔ_arm, hΔ_one, hΔ_fun⟩ :
      ∃ ΔMax : ℝ, 0 < ΔMax ∧ ΔMax ≤ κ₁ ∧
        ΔMax * (Real.sqrt n + 1) ≤ r_U ∧
        ΔMax * (M_W * n + 1) ≤ η ∧
        ΔMax * ((M_W + M_loc) * n + 1) ≤ (1 - σ) * η ∧
        ΔMax ≤ 1 ∧
        ΔMax * ((m : ℝ) * (n : ℝ) * M_loc + 1) ≤ 2 * β * τ := by
    have h1σ : 0 < 1 - σ := sub_pos.2 hσ₁
    let d0 : ℝ := min κ₁ (min (r_U / (Real.sqrt n + 1))
      (min (η / (M_W * n + 1)) (min (((1 - σ) * η) / ((M_W + M_loc) * n + 1))
        (min 1 ((2 * β * τ) / ((m : ℝ) * (n : ℝ) * M_loc + 1))))))
    refine ⟨d0, lt_min hκ₁_pos (lt_min (div_pos hr_U (by positivity))
        (lt_min (div_pos hη_pos (by positivity)) (lt_min (div_pos (by positivity) (by positivity))
          (lt_min one_pos (div_pos (by positivity) (by positivity)))))),
      min_le_left _ _,
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀ (by positivity)).1
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (le_div_iff₀ (by positivity)).1
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))),
      (le_div_iff₀ (by positivity)).1
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  refine ⟨ΔMax, hΔMax_pos, fun Δ hΔ_pos hΔ_ub ↦ ?_⟩
  let q : EuclideanSpace ℝ (Fin n) := Δ • s₀
  have hq_feas : IsTRQPFeasible c x Δ q := by
    refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · have hcxj : c x j = 0 := by simp [hfeas.1]
      simp [q, hcxj, inner_smul_right, hs₀_lin j]
    · by_cases hi : x i = 0
      · simp only [q, hi, PiLp.smul_apply, smul_eq_mul, zero_add]
        exact mul_nonneg hΔ_pos.le (hs₀_act i hi)
      · have hqi : |q i| ≤ Δ := by
          have h1 := abs_apply_le_linfVecNorm q i
          rwa [linfVecNorm_smul_of_nonneg hΔ_pos.le, hs₀_norm, mul_one] at h1
        have hab := (abs_le.1 hqi).1
        linarith [hx_inact i hi, hΔ_ub.trans hΔ_k1]
    · rw [linfVecNorm_smul_of_nonneg hΔ_pos.le, hs₀_norm, mul_one]
  refine ⟨exists_isTRQPPrimalOpt f c W₁ x Δ ⟨q, hq_feas⟩, fun d hd_opt ↦ ?_⟩
  have hq_norm_sq : ‖q‖ ^ 2 ≤ (n : ℝ) * Δ ^ 2 :=
    (norm_sq_le_card_mul_linfVecNorm_sq q).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linfVecNorm_nonneg q) hq_feas.2 2)
        (Nat.cast_nonneg n))
  have hq_quad : q.ofLp ⬝ᵥ (W₁ *ᵥ q.ofLp) ≤ M_W * (n : ℝ) * Δ ^ 2 := by
    have h1 := (abs_le.1 ((abs_dotProduct_mulVec_self_le_l2OpNorm W₁ q).trans
      (mul_le_mul_of_nonneg_right hW (sq_nonneg _)))).2
    calc q.ofLp ⬝ᵥ (W₁ *ᵥ q.ofLp)
        ≤ M_W * ‖q‖ ^ 2 := h1
      _ ≤ M_W * ((n : ℝ) * Δ ^ 2) := mul_le_mul_of_nonneg_left hq_norm_sq hMW_nn
      _ = M_W * (n : ℝ) * Δ ^ 2 := by ring
  have hq_grad : ⟪∇ f x, q⟫_ℝ = -Δ * η := by
    dsimp only [q, η]; rw [inner_smul_right]; ring
  have hdesc_q : ⟪∇ f x, q⟫_ℝ < 0 := by rw [hq_grad]; nlinarith
  have hq_quad_bnd : M_W * (n : ℝ) * Δ ≤ η := by
    have h1 : Δ * (M_W * n + 1) ≤ η :=
      (mul_le_mul_of_nonneg_right hΔ_ub (by positivity)).trans hΔ_quad
    calc M_W * (n : ℝ) * Δ = Δ * (M_W * n) := by ring
      _ ≤ Δ * (M_W * n + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hΔ_pos.le
      _ ≤ η := h1
  have hmin_q : IsMinOn (fun α : ℝ ↦ funnelObjModel f W₁ x (α • q)) (Set.Icc 0 1) 1 := by
    rw [isMinOn_funnelObjModel_line_iff f W₁ x q hdesc_q]
    have hmul : M_W * (n : ℝ) * Δ ^ 2 ≤ Δ * η := calc
      M_W * (n : ℝ) * Δ ^ 2 = Δ * (M_W * (n : ℝ) * Δ) := by ring
      _ ≤ Δ * η := mul_le_mul_of_nonneg_left hq_quad_bnd hΔ_pos.le
    linarith
  have hpred_q : (1 / 2 : ℝ) * Δ * η ≤ funnelPredObjRed f W₁ x q := by
    have hline := funnelPredObjRed_line_ge_of_isMinOn_one hdesc_q hmin_q
    linarith
  have hpred_d : (1 / 2 : ℝ) * Δ * η ≤ funnelPredObjRed f W₁ x d := by
    have hopt_le : qpObj W₁ (∇ f x).ofLp d.ofLp ≤ qpObj W₁ (∇ f x).ofLp q.ofLp :=
      hd_opt.le_of_feasible hq_feas
    rw [qpObj_eq_neg_funnelPredObjRed, qpObj_eq_neg_funnelPredObjRed] at hopt_le
    linarith
  have hd_feas := hd_opt.feasible
  have hseg_cb : segment ℝ x (x + d) ⊆ Metric.closedBall x r_U := by
    have h1 : Δ * (Real.sqrt n + 1) ≤ r_U :=
      (mul_le_mul_of_nonneg_right hΔ_ub (by positivity)).trans hΔ_r
    have hd_len : ‖d‖ ≤ r_U := calc
      ‖d‖ ≤ Real.sqrt n * linfVecNorm d := norm_le_sqrt_card_mul_linfVecNorm d
      _ ≤ Real.sqrt n * Δ := mul_le_mul_of_nonneg_left hd_feas.2 (Real.sqrt_nonneg n)
      _ ≤ Δ * (Real.sqrt n + 1) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
            hΔ_pos.le
      _ ≤ r_U := h1
    have hxd_cb : x + d ∈ Metric.closedBall x r_U := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hd_len
    exact (convex_closedBall x r_U).segment_subset (Metric.mem_closedBall_self hr_U.le) hxd_cb
  have hsegU : segment ℝ x (x + d) ⊆ U := hseg_cb.trans hcb_sub
  have herr := funnelActualObjRed_sub_predObjRed_abs_le hU hf hsegU
    (fun z hz ↦ (hhess z (hseg_cb hz)).1) hW hd_feas.2
  have harm : σ * funnelPredObjRed f W₁ x d ≤ funnelActualObjRed f x d := by
    have h1 : Δ * ((M_W + M_loc) * n + 1) ≤ (1 - σ) * η :=
      (mul_le_mul_of_nonneg_right hΔ_ub (by positivity)).trans hΔ_arm
    have hmn : Δ * ((M_W + M_loc) * n) ≤ Δ * ((M_W + M_loc) * n + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hΔ_pos.le
    have htail_lin : ((M_W + M_loc) / 2) * (n : ℝ) * Δ ≤ (1 - σ) * ((1 / 2 : ℝ) * η) := by
      linarith
    have htail_arm : ((M_W + M_loc) / 2) * (n : ℝ) * Δ ^ 2 ≤ (1 - σ) * ((1 / 2 : ℝ) * Δ * η) := by
      have hmul := mul_le_mul_of_nonneg_left htail_lin hΔ_pos.le
      linarith [show Δ * (((M_W + M_loc) / 2) * (n : ℝ) * Δ) =
          ((M_W + M_loc) / 2) * (n : ℝ) * Δ ^ 2 by ring,
        show Δ * ((1 - σ) * ((1 / 2 : ℝ) * η)) = (1 - σ) * ((1 / 2 : ℝ) * Δ * η) by ring]
    have h2 := (abs_le.1 herr).1
    have h3 : (1 - σ) * ((1 / 2 : ℝ) * Δ * η) ≤ (1 - σ) * funnelPredObjRed f W₁ x d :=
      mul_le_mul_of_nonneg_left hpred_d (sub_pos.2 hσ₁).le
    linarith
  have hinf0 : ncoInfeasibility c x = 0 := (ncoInfeasibility_eq_zero_iff c x).2 hfeas.1
  have hsw : funnelSwitching δ (funnelPredObjRed f W₁ x d) (ncoInfeasibility c x) := by
    rw [hinf0]
    exact funnelSwitching_of_zero_violation δ
      ((by positivity : 0 ≤ (1 / 2 : ℝ) * Δ * η).trans hpred_d)
  have hΔ_sq : Δ ^ 2 ≤ Δ := by rw [sq]; exact mul_le_of_le_one_right hΔ_pos.le (hΔ_ub.trans hΔ_one)
  have hfun_beta : ncoInfeasibility c (x + d) ≤ β * τ := by
    have h1 := ncoInfeasibility_add_le_of_segment_bound hU hc hsegU
      (fun z hz j ↦ (hhess z (hseg_cb hz)).2 j) hd_feas
    have h2 : (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * M_loc * Δ ^ 2 ≤
        (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * M_loc * Δ :=
      mul_le_mul_of_nonneg_left hΔ_sq (by positivity)
    have h3 : Δ * ((m : ℝ) * (n : ℝ) * M_loc) ≤ 2 * β * τ :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hΔ_pos.le).trans
        ((mul_le_mul_of_nonneg_right hΔ_ub (by positivity)).trans hΔ_fun)
    have h4 : (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * M_loc * Δ =
        (1 / 2 : ℝ) * (Δ * ((m : ℝ) * (n : ℝ) * M_loc)) := by ring
    linarith
  exact ⟨hsw, funnelOptimalityAccepted_f_step
    (hfun_beta.trans (mul_le_of_le_one_left hτ.le hβ₁)) hsw harm⟩

/-- Any nonnegative trust-region radius sequence contracting by `Δ (l + 1) ≤ γ₁ * Δ l` with
`0 ≤ γ₁ < 1` converges to `0`. -/
theorem tendsto_zero_of_radius_contraction {Δ : ℕ → ℝ} {γ₁ : ℝ} (hγ₀ : 0 ≤ γ₁) (hγ₁ : γ₁ < 1)
    (hΔ_nn : ∀ l, 0 ≤ Δ l) (hstep : ∀ l, Δ (l + 1) ≤ γ₁ * Δ l) :
    Filter.Tendsto Δ Filter.atTop (nhds 0) := by
  have hbound : ∀ l : ℕ, Δ l ≤ γ₁ ^ l * Δ 0 := fun l ↦ by
    induction l with
    | zero => simp
    | succ l ih => exact (hstep l).trans ((mul_le_mul_of_nonneg_left ih hγ₀).trans_eq (by ring))
  have hlim : Filter.Tendsto (fun l : ℕ ↦ γ₁ ^ l * Δ 0) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const (Δ 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hΔ_nn hbound

/-- Finite inner-loop termination: given a positive trust-region radius sequence `Δ l → 0`, at any
point `x ∈ X ∩ nonnegOrthant n` under `HasNCOAssumptions`, if
`(∃ lam mu, IsNCOKKT f c x lam mu) → W₁.PosSemidef`, then the inner loop terminates at a finite
index `l` either at a KKT point with `d = 0`, by `(TR-QP)` infeasibility when `0 < h(x)`, or by
an accepted `f`-type step when `h(x) = 0`. -/
theorem exists_finite_inner_loop_termination {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} (hA : HasNCOAssumptions f c X M)
    {x : EuclideanSpace ℝ (Fin n)} (hxX : x ∈ X) (hx_orth : x ∈ nonnegOrthant n)
    {W₁ : Matrix (Fin n) (Fin n) ℝ} {M_W β δ σ τ : ℝ}
    (hW : ‖W₁‖ ≤ M_W) (hW_psd : (∃ lam mu, IsNCOKKT f c x lam mu) → W₁.PosSemidef)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (hσ₁ : σ < 1) (hτ : 0 < τ)
    {Δ : ℕ → ℝ} (hΔ_pos : ∀ l, 0 < Δ l) (hΔ_lim : Filter.Tendsto Δ Filter.atTop (nhds 0)) :
    ∃ l : ℕ,
      (IsTRQPPrimalOpt f c W₁ x (Δ l) 0 ∧ ∃ lam mu, IsNCOKKT f c x lam mu) ∨
      (trqpFeasibleSet c x (Δ l) = ∅) ∨
      ((∃ d, IsTRQPPrimalOpt f c W₁ x (Δ l) d) ∧
        ∀ d, IsTRQPPrimalOpt f c W₁ x (Δ l) d →
          funnelSwitching δ (funnelPredObjRed f W₁ x d) (ncoInfeasibility c x) ∧
          funnelOptimalityAccepted β δ σ τ (ncoInfeasibility c x)
            (ncoInfeasibility c (x + d)) (funnelPredObjRed f W₁ x d)
            (funnelActualObjRed f x d)) := by
  by_cases hh : 0 < ncoInfeasibility c x
  · obtain ⟨ΔMin, hΔMin_pos, hinf⟩ := not_isTRQPFeasible_of_lt_violation hh
    obtain ⟨l, hl⟩ := (hΔ_lim.eventually (gt_mem_nhds hΔMin_pos)).exists
    refine ⟨l, Or.inr (Or.inl ?_)⟩
    ext d; simp only [mem_trqpFeasibleSet_iff, Set.mem_empty_iff_false, iff_false]
    exact hinf (Δ l) hl d
  · have hh0 : ncoInfeasibility c x = 0 :=
      le_antisymm (not_lt.1 hh) (ncoInfeasibility_nonneg c x)
    have hfeas : IsNCOFeasible c x :=
      (isNCOFeasible_iff_infeasibility_and_nonneg c x).2 ⟨hh0, hx_orth⟩
    by_cases hkkt : ∃ lam mu, IsNCOKKT f c x lam mu
    · rcases hkkt with ⟨lam, mu, hk⟩
      exact ⟨0, Or.inl ⟨isTRQPPrimalOpt_zero_of_isNCOKKT_posSemidef (hW_psd ⟨lam, mu, hk⟩)
        (hΔ_pos 0).le hk, lam, mu, hk⟩⟩
    · have hnotkkt : ∀ lam mu, ¬ IsNCOKKT f c x lam mu := fun lam mu h ↦ hkkt ⟨lam, mu, h⟩
      obtain ⟨ΔMax, hΔMax_pos, hacc⟩ :=
        feasible_zero_violation_accepts_f_step_of_small_radius hA hxX hfeas hnotkkt hW
          hβ₀ hβ₁ hσ₁ hτ
      obtain ⟨l, hl⟩ := (hΔ_lim.eventually (gt_mem_nhds hΔMax_pos)).exists
      exact ⟨l, Or.inr (Or.inr (hacc (Δ l) (hΔ_pos l) hl.le))⟩

end Lemma5FiniteInnerLoop

/-! ### 6. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Fin2Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev R1 := EuclideanSpace ℝ (Fin 1)

private lemma affine_fin2_props (a b k : ℝ) :
    ContDiff ℝ 2 (fun y : R2 ↦ a * y 0 + b * y 1 + k) ∧
    (∀ x, ∇ (fun y : R2 ↦ a * y 0 + b * y 1 + k) x = !₂[a, b]) ∧
    (∀ x, hessianMatrix (fun y : R2 ↦ a * y 0 + b * y 1 + k) x = 0) := by
  let L : StrongDual ℝ R2 :=
    a • EuclideanSpace.proj (𝕜 := ℝ) 0 + b • EuclideanSpace.proj (𝕜 := ℝ) 1
  have hfun : (fun y : R2 ↦ a * y 0 + b * y 1 + k) = fun y ↦ L y + k := by ext y; simp [L]
  have hL : InnerProductSpace.toDual ℝ R2 (!₂[a, b]) = L := by
    ext v; change ⟪!₂[a, b], v⟫_ℝ = a * v 0 + b * v 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  have hfd : ∀ x, HasFDerivAt (fun y : R2 ↦ a * y 0 + b * y 1 + k) L x :=
    fun x ↦ hfun ▸ (L.hasFDerivAt.add_const k)
  refine ⟨hfun ▸ (L.contDiff.add contDiff_const),
    fun x ↦ (hasGradientAt_iff_hasFDerivAt.2 ((hfd x).congr_fderiv hL.symm)).gradient, fun x ↦ ?_⟩
  have heq : fderiv ℝ (fun y : R2 ↦ a * y 0 + b * y 1 + k) = fun _ ↦ L :=
    funext fun y ↦ (hfd y).fderiv
  ext i j; rw [hessianMatrix_apply, heq]; simp

private lemma posSemidef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  ⟨Matrix.isHermitian_one, fun z ↦ Finsupp.sum_nonneg fun i _ ↦
    Finsupp.sum_nonneg fun j _ ↦ by
      by_cases h : i = j
      · subst h; simp [mul_self_nonneg]
      · simp [Matrix.one_apply_ne h]⟩

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness exercising local sufficient reduction
(`exists_local_sufficient_reduction_near_mfcq_non_kkt`), funnel acceptability
(`funnelAcceptable_of_isTRQPFeasible_mul`), and finite inner-loop termination
(`exists_finite_inner_loop_termination` terminating in an accepted `f`-type step) at an active
feasible `IsNCOMFCQ` non-KKT point `x₀ = (0, 1)`. -/
theorem exists_local_reduction_and_inner_loop_witness_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (X : Set (EuclideanSpace ℝ (Fin 2))) (x₀ d : EuclideanSpace ℝ (Fin 2))
      (W₁ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (N₀ : Set (EuclideanSpace ℝ (Fin 2))) (ε μ κ : ℝ) (l : ℕ),
      HasNCOAssumptions f c X 1 ∧ x₀ ∈ X ∧ x₀ ∈ nonnegOrthant 2 ∧
      IsNCOMFCQ c x₀ ∧ (∀ lam mu, ¬ IsNCOKKT f c x₀ lam mu) ∧
      (∀ x ∈ X, ‖W₁ x‖ ≤ 1) ∧ (W₁ x₀).PosSemidef ∧
      IsOpen N₀ ∧ x₀ ∈ N₀ ∧ 0 < ε ∧ 0 < μ ∧ 0 < κ ∧
      IsTRQPFeasible c x₀ (1 / 2) d ∧ ncoInfeasibility c (x₀ + d) ≤ (1 / 2 : ℝ) * 2 ∧
      ((∃ q, IsTRQPPrimalOpt f c (W₁ x₀) x₀ ((1 / 2 : ℝ) ^ l) q) ∧
        ∀ q, IsTRQPPrimalOpt f c (W₁ x₀) x₀ ((1 / 2 : ℝ) ^ l) q →
          funnelSwitching (1 / 2) (funnelPredObjRed f (W₁ x₀) x₀ q) (ncoInfeasibility c x₀) ∧
          funnelOptimalityAccepted (1 / 2) (1 / 2) (1 / 2) 2 (ncoInfeasibility c x₀)
            (ncoInfeasibility c (x₀ + q)) (funnelPredObjRed f (W₁ x₀) x₀ q)
            (funnelActualObjRed f x₀ q)) := by
  let f : R2 → ℝ := fun y ↦ (-1) * y 0 + 0 * y 1 + 0
  let c : R2 → R1 := fun y ↦ !₂[(1 : ℝ) * y 0 + 1 * y 1 + (-1)]
  let X : Set R2 := Metric.closedBall 0 2
  let x₀ : R2 := !₂[(0 : ℝ), 1]
  let d : R2 := !₂[(1 / 2 : ℝ), -(1 / 2 : ℝ)]
  let W₁ : R2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hc0 : (fun y : R2 ↦ c y 0) = fun y ↦ 1 * y 0 + 1 * y 1 + (-1) := by ext y; simp [c]
  have hf_p := affine_fin2_props (-1) 0 0
  have hc0_p := affine_fin2_props 1 1 (-1)
  have hx₀X : x₀ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀]
  have hA : HasNCOAssumptions f c X 1 := (hasNCOAssumptions_iff _ _ _ _).2 ⟨⟨x₀, hx₀X⟩,
    isCompact_closedBall 0 2, ⟨Set.univ, isOpen_univ, Set.subset_univ _, hf_p.1.contDiffOn,
      (contDiff_euclidean_iff.2 fun j ↦ by
        rw [Subsingleton.elim j 0, hc0]; exact hc0_p.1).contDiffOn⟩,
    one_pos, fun z _ ↦ ⟨by rw [hf_p.2.2 z, norm_zero]; exact zero_le_one,
      fun j ↦ by rw [Subsingleton.elim j 0, hc0, hc0_p.2.2 z, norm_zero]; exact zero_le_one⟩⟩
  have hx₀_orth : x₀ ∈ nonnegOrthant 2 :=
    (mem_nonnegOrthant_iff x₀).2 fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hfeas : IsNCOFeasible c x₀ :=
    (isNCOFeasible_iff c x₀).2 ⟨by ext j; rw [Subsingleton.elim j 0]; simp [c, x₀], hx₀_orth⟩
  have hmfcq : IsNCOMFCQ c x₀ := (isNCOMFCQ_iff c x₀).2
    ⟨hfeas, Fintype.linearIndependent_iff.2 fun a ha j ↦ by
        rw [Subsingleton.elim j 0]
        have h0 := congr_arg (fun v : R2 ↦ v 0) ha
        rw [Fin.sum_univ_one, hc0, hc0_p.2.1 x₀] at h0; simpa using h0,
      !₂[(1 : ℝ), -1], fun j ↦ by
        rw [Subsingleton.elim j 0, hc0, hc0_p.2.1 x₀, EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Fin.sum_univ_two],
      fun i hi ↦ by fin_cases i <;> [norm_num; norm_num [x₀] at hi]⟩
  have hnotkkt : ∀ lam mu, ¬ IsNCOKKT f c x₀ lam mu := fun lam mu hkkt ↦ by
    have hkk := (isNCOKKT_iff f c x₀ lam mu).1 hkkt
    have hcomp1 := congr_arg (fun v : R2 ↦ v 1) hkk.2.2.2.2
    have hs0 := congr_arg (fun v : R2 ↦ v 0) hkk.1
    have hs1 := congr_arg (fun v : R2 ↦ v 1) hkk.1
    rw [scaledLagrangianGrad_def, one_smul, Fin.sum_univ_one, hf_p.2.1 x₀, hc0, hc0_p.2.1 x₀]
      at hs0 hs1
    simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, PiLp.zero_apply] at hs0 hs1
    have hmu1 : mu 1 = 0 := by simpa [hadamardProd_apply, show x₀ 1 = 1 from rfl] using hcomp1
    linarith [hkk.2.2.2.1 0]
  have hW_norm : ∀ x ∈ X, ‖W₁ x‖ ≤ 1 := fun x _ ↦ by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp [W₁, Matrix.toEuclideanLin]
  obtain ⟨N₀, ε, μ, κ, hN₀, hx₀N₀, hε, hμ, hκ, _⟩ :=
    exists_local_sufficient_reduction_near_mfcq_non_kkt hA hx₀X hmfcq hnotkkt hW_norm
      (σ := 1 / 2) (by norm_num) (by norm_num)
  have hd_feas : IsTRQPFeasible c x₀ (1 / 2) d := by
    refine ⟨⟨fun j ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [x₀, d]⟩,
      linfVecNorm_le_iff.2 ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num [d]⟩⟩
    rw [Subsingleton.elim j 0, hc0, hc0_p.2.1 x₀, EuclideanSpace.inner_eq_star_dotProduct]
    simp [c, x₀, d, dotProduct, Fin.sum_univ_two]
  have hxdX : x₀ + d ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀, d]
  have hacc_l3 := funnelAcceptable_of_isTRQPFeasible_mul (β := 1 / 2) (τ := 2) hA hd_feas
    ((convex_closedBall (0 : R2) 2).segment_subset hx₀X hxdX) (by norm_num)
  have hΔ_lim : Filter.Tendsto (fun l : ℕ ↦ (1 / 2 : ℝ) ^ l) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨l, hl⟩ := exists_finite_inner_loop_termination hA hx₀X hx₀_orth
    (hW_norm x₀ hx₀X) (fun _ ↦ posSemidef_one_fin2) (β := 1 / 2) (δ := 1 / 2) (σ := 1 / 2)
    (τ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by positivity) hΔ_lim
  have hfstep : (∃ q, IsTRQPPrimalOpt f c (W₁ x₀) x₀ ((1 / 2 : ℝ) ^ l) q) ∧
      ∀ q, IsTRQPPrimalOpt f c (W₁ x₀) x₀ ((1 / 2 : ℝ) ^ l) q →
        funnelSwitching (1 / 2) (funnelPredObjRed f (W₁ x₀) x₀ q) (ncoInfeasibility c x₀) ∧
        funnelOptimalityAccepted (1 / 2) (1 / 2) (1 / 2) 2 (ncoInfeasibility c x₀)
          (ncoInfeasibility c (x₀ + q)) (funnelPredObjRed f (W₁ x₀) x₀ q)
          (funnelActualObjRed f x₀ q) := by
    rcases hl with ⟨_, lam, mu, hkkt⟩ | hemp | hgood
    · exact absurd hkkt (hnotkkt lam mu)
    · exfalso
      have h0feas : (0 : R2) ∈ trqpFeasibleSet c x₀ ((1 / 2 : ℝ) ^ l) := by
        rw [mem_trqpFeasibleSet_iff, isTRQPFeasible_iff, isQPSubproblemFeasible_iff,
          (linfVecNorm_eq_zero_iff (0 : R2)).2 rfl]
        exact ⟨⟨fun j ↦ by simp [hfeas.1], fun i ↦ by simpa using hfeas.2 i⟩, by positivity⟩
      rw [hemp] at h0feas; exact h0feas
    · exact hgood
  exact ⟨f, c, X, x₀, d, W₁, N₀, ε, μ, κ, l, hA, hx₀X, hx₀_orth, hmfcq, hnotkkt, hW_norm,
    posSemidef_one_fin2, hN₀, hx₀N₀, hε, hμ, hκ, hd_feas, hacc_l3, hfstep⟩

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness of infeasible `(TR-QP)` termination
(`not_isTRQPFeasible_of_lt_violation`): at the infeasible origin `x = 0`
(`ncoInfeasibility c x = 1`), `trqpFeasibleSet c x (1 / 4) = ∅` and there exists `ΔMin > 0` below
which `(TR-QP)` is empty. -/
theorem exists_infeasible_trqp_empty_of_small_radius_fin2 :
    ∃ (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ nonnegOrthant 2 ∧ 0 < ncoInfeasibility c x ∧ trqpFeasibleSet c x (1 / 4) = ∅ ∧
      ∃ ΔMin > 0, ∀ Δ : ℝ, Δ < ΔMin → trqpFeasibleSet c x Δ = ∅ := by
  let c : R2 → R1 := fun y ↦ !₂[(1 : ℝ) * y 0 + 1 * y 1 + (-1)]
  have hc0 : (fun y : R2 ↦ c y 0) = fun y ↦ 1 * y 0 + 1 * y 1 + (-1) := by ext y; simp [c]
  have hc0_p := affine_fin2_props 1 1 (-1)
  have hinf : ncoInfeasibility c 0 = 1 := by simp [ncoInfeasibility_def, l1VecNorm_def, c]
  have hemp : trqpFeasibleSet c 0 (1 / 4) = ∅ := by
    ext d; simp only [mem_trqpFeasibleSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hd
    have h0 := hd.1.1 0
    rw [hc0, hc0_p.2.1 0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two] at h0
    have hd0 := (abs_le.1 ((abs_apply_le_linfVecNorm d 0).trans hd.2)).2
    have hd1 := (abs_le.1 ((abs_apply_le_linfVecNorm d 1).trans hd.2)).2
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, PiLp.zero_apply,
      mul_zero, zero_add] at h0
    linarith
  obtain ⟨ΔMin, hΔMin, hsmall⟩ :=
    not_isTRQPFeasible_of_lt_violation (by linarith : 0 < ncoInfeasibility c 0)
  refine ⟨c, 0, (mem_nonnegOrthant_iff _).2 fun _ ↦ le_rfl, by linarith, hemp, ΔMin, hΔMin,
    fun Δ hΔ ↦ ?_⟩
  ext d; simp only [mem_trqpFeasibleSet_iff, Set.mem_empty_iff_false, iff_false]
  exact hsmall Δ hΔ d

end Fin2Witnesses

end Papers.arxiv_2409_09208
