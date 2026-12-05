module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Puchkin, Maxim Rakhuba, "Dimension-free Structured Covariance Estimation",
arXiv:2402.10032, https://arxiv.org/abs/2402.10032.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.MatrixShrinkage

/-!
# Nuclear-Norm Penalized Least-Squares Oracle Inequality

This module formalizes the deterministic nuclear-norm penalized least-squares oracle inequality
(originally due to Tsiligkaridis and Hero 2013) used as the first step in proving the main
dimension-free Frobenius error bound for structured covariance estimation.

## Main declarations

- `Matrix.nuclearPenalizedLSObj`, `Matrix.nuclearPenalizedLSObj_def`,
  `Matrix.nuclearPenalizedLSObj_zero_left`,
  `Matrix.nuclearPenalizedLSObj_eq_two_mul_nuclearProxObj`,
  `Matrix.isMin_nuclearPenalizedLSObj_iff_eq_singularValueThreshold`: the nuclear-norm penalized
  least-squares objective, its exact rescaling to `Matrix.nuclearProxObj`, and its unique global
  minimizer characterization via `Matrix.singularValueThreshold`.
- `Matrix.nuclearPenalizedLS_oracle_inequality`,
  `Matrix.nuclearPenalizedLS_oracle_inequality_sInf`: the sharp Frobenius oracle inequality with
  constant `(1 + √2) ^ 2 / 4` under the noise condition `2 * ‖Y - R₀‖₂ ≤ lam`.
- `Matrix.nuclearPenalizedLS_rank_bound`, `Matrix.nuclearPenalizedLS_rank_bound_le`,
  `Matrix.nuclearPenalizedLS_rank_bound_lt`: rank-constrained oracle consequences at `R = R₀`,
  including the `3 * lam ^ 2 * K / 2` bound used downstream.

## Source correspondence

Corresponds to `main_colt.tex`, lines 374–396 and 422–429:
- `\eqref{eq:estimate}` (lines 260–264): `Matrix.nuclearPenalizedLSObj`,
  `Matrix.isMin_nuclearPenalizedLSObj_iff_eq_singularValueThreshold`.
- `\eqref{eq:oracle_inequality}` (lines 374–381): `Matrix.nuclearPenalizedLS_oracle_inequality`,
  `Matrix.nuclearPenalizedLS_oracle_inequality_sInf`.
- Lines 390–396 and 424–429: `Matrix.nuclearPenalizedLS_rank_bound`,
  `Matrix.nuclearPenalizedLS_rank_bound_le`, `Matrix.nuclearPenalizedLS_rank_bound_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_10032

open Matrix
open scoped InnerProductSpace

/-! ### 1. Nuclear-Norm Penalized Least-Squares Objective -/

section PenalizedLS

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The nuclear-norm penalized least-squares objective
`R ↦ ‖R - Y‖_F ^ 2 + lam * nuclearNorm R`. -/
noncomputable def nuclearPenalizedLSObj (lam : ℝ) (Y R : Matrix m n ℝ) : ℝ :=
  ‖R - Y‖ ^ 2 + lam * nuclearNorm R

/-- Definitional expansion of `nuclearPenalizedLSObj`. -/
theorem nuclearPenalizedLSObj_def (lam : ℝ) (Y R : Matrix m n ℝ) :
    nuclearPenalizedLSObj lam Y R = ‖R - Y‖ ^ 2 + lam * nuclearNorm R := rfl

@[simp, grind =]
theorem nuclearPenalizedLSObj_zero_left (Y R : Matrix m n ℝ) :
    nuclearPenalizedLSObj 0 Y R = ‖R - Y‖ ^ 2 := by
  rw [nuclearPenalizedLSObj_def, zero_mul, add_zero]

/-- Exact scaling relation `nuclearPenalizedLSObj lam Y R = 2 * nuclearProxObj (lam / 2) Y R`. -/
theorem nuclearPenalizedLSObj_eq_two_mul_nuclearProxObj (lam : ℝ) (Y R : Matrix m n ℝ) :
    nuclearPenalizedLSObj lam Y R = 2 * nuclearProxObj (lam / 2) Y R := by
  rw [nuclearPenalizedLSObj_def, nuclearProxObj_def]
  ring

/-- For `0 ≤ lam`, `R₀` minimizes `nuclearPenalizedLSObj lam Y` globally over `Matrix m n ℝ` if and
only if `R₀ = singularValueThreshold (lam / 2) Y`. -/
theorem isMin_nuclearPenalizedLSObj_iff_eq_singularValueThreshold {lam : ℝ} (hlam : 0 ≤ lam)
    (Y R₀ : Matrix m n ℝ) :
    (∀ R : Matrix m n ℝ, nuclearPenalizedLSObj lam Y R₀ ≤ nuclearPenalizedLSObj lam Y R) ↔
      R₀ = singularValueThreshold (lam / 2) Y := by
  simp_rw [nuclearPenalizedLSObj_eq_two_mul_nuclearProxObj,
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  exact isMin_nuclearProxObj_iff_eq_singularValueThreshold (div_nonneg hlam zero_le_two) Y R₀

end PenalizedLS

/-! ### 2. Private Helpers for Subspace Projections and Frobenius-Operator Bounds -/

section Helpers

private lemma sub_perp_proj_eq {m n r : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype r] (U : Matrix m r ℝ) (V : Matrix n r ℝ) (A : Matrix m n ℝ) :
    A - (1 - U * Uᵀ) * A * (1 - V * Vᵀ) = U * Uᵀ * A + (1 - U * Uᵀ) * A * (V * Vᵀ) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

private lemma l2_opNorm_sub_mul_transpose_le_one {p r : Type*} [Fintype p] [DecidableEq p]
    [Fintype r] [DecidableEq r] {U : Matrix p r ℝ} (hU : Uᵀ * U = 1) :
    open scoped Matrix.Norms.L2Operator in ‖(1 : Matrix p p ℝ) - U * Uᵀ‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  let P : Matrix p p ℝ := U * Uᵀ
  let Q : Matrix p p ℝ := 1 - P
  have hPQ : Pᵀ * Q = 0 := by
    have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_mul]
    rw [hP_symm]
    calc P * (1 - P) = P - P * P := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = U * Uᵀ - U * (Uᵀ * U) * Uᵀ := by simp only [P, Matrix.mul_assoc]
      _ = 0 := by rw [hU, Matrix.mul_one, sub_self]
  have hsum : P.toEuclideanLin x + Q.toEuclideanLin x = x := by
    rw [← LinearMap.add_apply, ← map_add, show P + Q = (1 : Matrix p p ℝ) by simp [Q],
      Matrix.toEuclideanLin, Matrix.toLpLin_one 2, LinearMap.id_apply]
  have horth : ⟪P.toEuclideanLin x, Q.toEuclideanLin x⟫_ℝ = 0 := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul (q := 2) (r := 2), ← Matrix.toEuclideanLin, hPQ, map_zero,
      LinearMap.zero_apply, inner_zero_right]
  have hpyth : ‖x‖ ^ 2 = ‖P.toEuclideanLin x‖ ^ 2 + ‖Q.toEuclideanLin x‖ ^ 2 := by
    conv_lhs => rw [← hsum]
    rw [norm_add_sq_real, horth]; ring
  change ‖Q.toEuclideanLin x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖P.toEuclideanLin x‖]) (norm_nonneg x)

private lemma frobeniusBilin_proj_left_perp_eq_zero {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype r] [DecidableEq r] {U : Matrix m r ℝ} (hU : Uᵀ * U = 1)
    (X Y : Matrix m n ℝ) :
    frobeniusBilin m n (U * Uᵀ * X) ((1 - U * Uᵀ) * Y) = 0 := by
  rw [frobeniusBilin_eq_trace_transpose_mul]
  have hmul : (U * Uᵀ * X)ᵀ * ((1 - U * Uᵀ) * Y) = 0 := by
    calc (U * Uᵀ * X)ᵀ * ((1 - U * Uᵀ) * Y)
        = Xᵀ * (U * Uᵀ - U * (Uᵀ * U) * Uᵀ) * Y := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hU, Matrix.mul_one, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  rw [hmul, Matrix.trace_zero]

private lemma frobeniusBilin_proj_right_perp_eq_zero {m n r : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] {V : Matrix n r ℝ} (hV : Vᵀ * V = 1)
    (X Y : Matrix m n ℝ) :
    frobeniusBilin m n (X * (V * Vᵀ)) (Y * (1 - V * Vᵀ)) = 0 := by
  rw [frobeniusBilin_eq_trace_mul_transpose]
  have hmul : (X * (V * Vᵀ)) * (Y * (1 - V * Vᵀ))ᵀ = 0 := by
    calc (X * (V * Vᵀ)) * (Y * (1 - V * Vᵀ))ᵀ
        = X * (V * Vᵀ - V * (Vᵀ * V) * Vᵀ) * Yᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
              Matrix.transpose_mul, Matrix.transpose_transpose]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hV, Matrix.mul_one, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  rw [hmul, Matrix.trace_zero]

private lemma frobeniusBilin_self_mul_left_of_transpose_mul_self {m n r : Type*} [Fintype m]
    [Fintype n] [Fintype r] [DecidableEq r] {U : Matrix m r ℝ} (hU : Uᵀ * U = 1)
    (B : Matrix r n ℝ) :
    frobeniusBilin m n (U * B) (U * B) = frobeniusBilin r n B B := by
  rw [frobeniusBilin_eq_trace_transpose_mul, frobeniusBilin_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U B, hU, Matrix.one_mul]

private lemma frobeniusBilin_self_mul_transpose_of_transpose_mul_self {m n r : Type*} [Fintype m]
    [Fintype n] [Fintype r] [DecidableEq r] {V : Matrix n r ℝ} (hV : Vᵀ * V = 1)
    (B : Matrix m r ℝ) :
    frobeniusBilin m n (B * Vᵀ) (B * Vᵀ) = frobeniusBilin m r B B := by
  rw [frobeniusBilin_eq_trace_mul_transpose, frobeniusBilin_eq_trace_mul_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᵀ V Bᵀ, hV, Matrix.one_mul]

private lemma frobeniusBilin_self_mul_le_card_mul_sq_of_l2_opNorm_le {p q r : Type*} [Fintype p]
    [Fintype q] [DecidableEq q] [Fintype r] [DecidableEq r] (A : Matrix p q ℝ)
    {V : Matrix q r ℝ} (hV : Vᵀ * V = 1) {c : ℝ}
    (hA : open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ c) :
    frobeniusBilin p r (A * V) (A * V) ≤ (Fintype.card r : ℝ) * c ^ 2 := by
  have hsum : frobeniusBilin p r (A * V) (A * V) =
      ∑ k : r, ‖A.toEuclideanLin (WithLp.toLp 2 fun j : q ↦ V j k)‖ ^ 2 := by
    rw [frobeniusBilin_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ((A.toEuclideanLin (WithLp.toLp 2 fun j : q ↦ V j k)).ofLp i) = (A * V) i k := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply]
    rw [← hi, sq]
  rw [hsum]
  calc ∑ k : r, ‖A.toEuclideanLin (WithLp.toLp 2 fun j : q ↦ V j k)‖ ^ 2
      ≤ ∑ _ : r, c ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hcol : ‖WithLp.toLp 2 (fun j : q ↦ V j k)‖ = 1 := by
          have hkk : ∑ j : q, V j k * V j k = 1 := by
            simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using
              congrFun (congrFun hV k) k
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
            rw [EuclideanSpace.real_norm_sq_eq, one_pow]
            exact (Finset.sum_congr rfl fun _ _ ↦ sq _).trans hkk)
        have hle : ‖A.toEuclideanLin (WithLp.toLp 2 fun j : q ↦ V j k)‖ ≤ c := by
          open scoped Matrix.Norms.L2Operator in
          have h := ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm
            (WithLp.toLp 2 fun j : q ↦ V j k)
          rw [← Matrix.l2_opNorm_def A, hcol, mul_one] at h
          exact h.trans hA
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (Fintype.card r : ℝ) * c ^ 2 := by simp

private lemma l2_opNorm_nonneg' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    0 ≤ (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
  open scoped Matrix.Norms.L2Operator in exact norm_nonneg A

section L2MulHelper
open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_mul_le_of_le_one_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Q : Matrix m m ℝ) (Δ : Matrix m n ℝ) {c : ℝ}
    (hQ : ‖Q‖ ≤ 1) (hΔ : ‖Δ‖ ≤ c) : ‖Q * Δ‖ ≤ c :=
  (Matrix.l2_opNorm_mul Q Δ).trans ((mul_le_of_le_one_left (norm_nonneg Δ) hQ).trans hΔ)

end L2MulHelper

private lemma frobeniusBilin_self_orth_proj_le {m n r : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Fintype r] [DecidableEq r] {U : Matrix m r ℝ}
    {V : Matrix n r ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {Δ : Matrix m n ℝ} {c : ℝ}
    (hΔ : open scoped Matrix.Norms.L2Operator in ‖Δ‖ ≤ c) :
    frobeniusBilin m n (Δ - (1 - U * Uᵀ) * Δ * (1 - V * Vᵀ))
        (Δ - (1 - U * Uᵀ) * Δ * (1 - V * Vᵀ)) ≤
      2 * (Fintype.card r : ℝ) * c ^ 2 := by
  generalize hQU_def : (1 : Matrix m m ℝ) - U * Uᵀ = Q_U
  have hdecomp : Δ - Q_U * Δ * (1 - V * Vᵀ) = U * (Uᵀ * Δ) + (Q_U * Δ * V) * Vᵀ := by
    rw [← hQU_def, sub_perp_proj_eq]
    simp only [Matrix.mul_assoc]
  have horth : frobeniusBilin m n (U * (Uᵀ * Δ)) ((Q_U * Δ * V) * Vᵀ) = 0 := by
    rw [← hQU_def]
    simpa only [Matrix.mul_assoc] using
      frobeniusBilin_proj_left_perp_eq_zero hU Δ (Δ * (V * Vᵀ))
  have hpyth :
      frobeniusBilin m n (Δ - Q_U * Δ * (1 - V * Vᵀ)) (Δ - Q_U * Δ * (1 - V * Vᵀ)) =
        frobeniusBilin m n (U * (Uᵀ * Δ)) (U * (Uᵀ * Δ)) +
          frobeniusBilin m n ((Q_U * Δ * V) * Vᵀ) ((Q_U * Δ * V) * Vᵀ) := by
    rw [hdecomp, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      frobeniusBilin_symm ((Q_U * Δ * V) * Vᵀ) (U * (Uᵀ * Δ)), horth]
    ring
  have h1 : frobeniusBilin m n (U * (Uᵀ * Δ)) (U * (Uᵀ * Δ)) ≤
      (Fintype.card r : ℝ) * c ^ 2 := by
    have hnorm : frobeniusBilin m n (U * (Uᵀ * Δ)) (U * (Uᵀ * Δ)) =
        frobeniusBilin n r (Δᵀ * U) (Δᵀ * U) := by
      rw [frobeniusBilin_self_mul_left_of_transpose_mul_self hU,
        frobeniusBilin_eq_trace_transpose_mul, frobeniusBilin_eq_trace_transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.trace_mul_comm]
    have hΔt : open scoped Matrix.Norms.L2Operator in ‖Δᵀ‖ ≤ c := by
      open scoped Matrix.Norms.L2Operator in
      have hop : ‖Δᵀ‖ = ‖Δ‖ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose Δ
      rwa [hop]
    rw [hnorm]
    exact frobeniusBilin_self_mul_le_card_mul_sq_of_l2_opNorm_le Δᵀ hU hΔt
  have h2 : frobeniusBilin m n ((Q_U * Δ * V) * Vᵀ) ((Q_U * Δ * V) * Vᵀ) ≤
      (Fintype.card r : ℝ) * c ^ 2 := by
    have hnorm : frobeniusBilin m n ((Q_U * Δ * V) * Vᵀ) ((Q_U * Δ * V) * Vᵀ) =
        frobeniusBilin m r (Q_U * Δ * V) (Q_U * Δ * V) :=
      frobeniusBilin_self_mul_transpose_of_transpose_mul_self hV (Q_U * Δ * V)
    have hQU_le : open scoped Matrix.Norms.L2Operator in ‖Q_U‖ ≤ 1 := by
      rw [← hQU_def]
      exact l2_opNorm_sub_mul_transpose_le_one hU
    have hQUΔ : open scoped Matrix.Norms.L2Operator in ‖Q_U * Δ‖ ≤ c :=
      l2_opNorm_mul_le_of_le_one_left Q_U Δ hQU_le hΔ
    rw [hnorm]
    exact frobeniusBilin_self_mul_le_card_mul_sq_of_l2_opNorm_le (Q_U * Δ) hV hQUΔ
  calc frobeniusBilin m n (Δ - Q_U * Δ * (1 - V * Vᵀ)) (Δ - Q_U * Δ * (1 - V * Vᵀ))
      = frobeniusBilin m n (U * (Uᵀ * Δ)) (U * (Uᵀ * Δ)) +
          frobeniusBilin m n ((Q_U * Δ * V) * Vᵀ) ((Q_U * Δ * V) * Vᵀ) := hpyth
    _ ≤ (Fintype.card r : ℝ) * c ^ 2 + (Fintype.card r : ℝ) * c ^ 2 := add_le_add h1 h2
    _ = 2 * (Fintype.card r : ℝ) * c ^ 2 := by ring

end Helpers

/-! ### 3. Oracle Inequality and Rank-Constrained Bounds -/

section OracleInequality

open scoped Matrix.Norms.Frobenius

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Oracle inequality for nuclear-norm penalized least squares**: if `Rtilde` minimizes
`R' ↦ ‖R' - Y‖_F ^ 2 + lam * nuclearNorm R'` and `2 * ‖Y - R₀‖₂ ≤ lam`, then for every
`R : Matrix m n ℝ`,
`‖Rtilde - R₀‖_F ^ 2 ≤ ‖R - R₀‖_F ^ 2 + ((1 + √2) ^ 2 / 4) * lam ^ 2 * R.rank`. -/
theorem nuclearPenalizedLS_oracle_inequality
    {lam : ℝ} {Y R₀ Rtilde : Matrix m n ℝ}
    (hmin : ∀ R : Matrix m n ℝ,
      nuclearPenalizedLSObj lam Y Rtilde ≤ nuclearPenalizedLSObj lam Y R)
    (hlam : open scoped Matrix.Norms.L2Operator in 2 * ‖Y - R₀‖ ≤ lam)
    (R : Matrix m n ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖Rtilde - R₀‖ ^ 2 ≤
      ‖R - R₀‖ ^ 2 + (1 + Real.sqrt 2) ^ 2 / 4 * lam ^ 2 * (R.rank : ℝ) := by
  classical
  have hlam_nn : 0 ≤ lam := by
    have hnn := l2_opNorm_nonneg' (Y - R₀)
    exact le_trans (mul_nonneg zero_le_two hnn) hlam
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
  · have hΔ_zero : Y - R₀ = 0 := by
      have hnn := l2_opNorm_nonneg' (Y - R₀)
      open scoped Matrix.Norms.L2Operator in
      exact norm_eq_zero.mp (le_antisymm (by linarith) hnn)
    have hYR₀ : Y = R₀ := sub_eq_zero.mp hΔ_zero
    have h0 := hmin R₀
    rw [nuclearPenalizedLSObj_zero_left, nuclearPenalizedLSObj_zero_left, hYR₀, sub_self] at h0
    have hnorm0 : ‖Rtilde - R₀‖ ^ 2 ≤ 0 := by simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] using h0
    have hrhs : 0 ≤ ‖R - R₀‖ ^ 2 + (1 + Real.sqrt 2) ^ 2 / 4 * (0 : ℝ) ^ 2 * (R.rank : ℝ) := by
      positivity
    exact hnorm0.trans hrhs
  · have hhalf_pos : 0 < lam / 2 := half_pos hlam_pos
    have hthresh : Rtilde = singularValueThreshold (lam / 2) Y :=
      (isMin_nuclearPenalizedLSObj_iff_eq_singularValueThreshold hlam_nn Y Rtilde).mp hmin
    have hG_mem : ((lam / 2)⁻¹ : ℝ) • (Y - Rtilde) ∈ nuclearNormSubdiff Rtilde := by
      rw [hthresh]
      exact sub_singularValueThreshold_mem_smul_nuclearNormSubdiff hhalf_pos Y
    set G : Matrix m n ℝ := ((lam / 2)⁻¹ : ℝ) • (Y - Rtilde)
    have hlamG : lam • G = (2 : ℝ) • (Y - Rtilde) := by
      dsimp only [G]
      rw [smul_smul, inv_div, show lam * (2 / lam) = 2 by field_simp [hlam_pos.ne']]
    obtain ⟨U, V, σ, hU, hV, hσ, hR⟩ := exists_compactSVD_pos R
    let Q_U : Matrix m m ℝ := 1 - U * Uᵀ
    let Q_V : Matrix n n ℝ := 1 - V * Vᵀ
    let perpProj : Matrix m n ℝ → Matrix m n ℝ := fun A ↦ Q_U * A * Q_V
    let suppProj : Matrix m n ℝ → Matrix m n ℝ := fun A ↦ A - perpProj A
    have hQU_U : Q_U * U = 0 := by
      simp only [Q_U, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one,
        sub_self]
    have hUt_QU : Uᵀ * Q_U = 0 := by
      simp only [Q_U, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul,
        sub_self]
    have hQV_V : Q_V * V = 0 := by
      simp only [Q_V, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one,
        sub_self]
    have hperp_R : perpProj R = 0 := by
      dsimp only [perpProj]
      rw [hR]
      simp only [← Matrix.mul_assoc]
      rw [hQU_U, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    have hperp_sub : perpProj (Rtilde - R) = perpProj Rtilde := by
      simp only [perpProj, Matrix.mul_sub, Matrix.sub_mul, hperp_R, sub_zero]
    have horth_proj : ∀ A B : Matrix m n ℝ, frobeniusBilin m n (suppProj A) (perpProj B) = 0 := by
      intro A B
      have hsupp : suppProj A = U * Uᵀ * A + Q_U * A * (V * Vᵀ) := sub_perp_proj_eq U V A
      rw [hsupp, map_add, LinearMap.add_apply]
      have ha : frobeniusBilin m n (U * Uᵀ * A) (perpProj B) = 0 := by
        simpa only [perpProj, Q_U, Matrix.mul_assoc] using
          frobeniusBilin_proj_left_perp_eq_zero hU A (B * Q_V)
      have hb : frobeniusBilin m n (Q_U * A * (V * Vᵀ)) (perpProj B) = 0 := by
        simpa only [perpProj, Q_V, Matrix.mul_assoc] using
          frobeniusBilin_proj_right_perp_eq_zero hV (Q_U * A) (Q_U * B)
      rw [ha, hb, add_zero]
    have horth_UV_perp : ∀ B : Matrix m n ℝ, frobeniusBilin m n (U * Vᵀ) (perpProj B) = 0 := by
      intro B
      have hUV : U * Vᵀ = U * Uᵀ * (U * Vᵀ) := by
        calc U * Vᵀ = U * (Uᵀ * U) * Vᵀ := by rw [hU, Matrix.mul_one]
          _ = U * Uᵀ * (U * Vᵀ) := by simp only [Matrix.mul_assoc]
      rw [hUV]
      simpa only [perpProj, Q_U, Matrix.mul_assoc] using
        frobeniusBilin_proj_left_perp_eq_zero hU (U * Vᵀ) (B * Q_V)
    obtain ⟨W₀, hW₀_norm, hW₀_tr⟩ := exists_polar_factor_trace_eq (perpProj Rtilde)
    let W : Matrix m n ℝ := Q_U * W₀ * Q_V
    have hW_wit : IsNuclearSubgradWitness U V W := by
      refine ⟨?_, ?_, ?_⟩
      · calc Uᵀ * W = (Uᵀ * Q_U) * W₀ * Q_V := by simp only [W, Matrix.mul_assoc]
          _ = 0 := by rw [hUt_QU, Matrix.zero_mul, Matrix.zero_mul]
      · calc W * V = Q_U * W₀ * (Q_V * V) := by simp only [W, Matrix.mul_assoc]
          _ = 0 := by rw [hQV_V, Matrix.mul_zero]
      · have hW₀_nn := l2_opNorm_nonneg' W₀
        have hQV_nn := l2_opNorm_nonneg' Q_V
        open scoped Matrix.Norms.L2Operator in
        calc ‖W‖ ≤ ‖Q_U * W₀‖ * ‖Q_V‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖Q_U‖ * ‖W₀‖) * ‖Q_V‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) hQV_nn
          _ ≤ (1 * 1) * 1 :=
              mul_le_mul (mul_le_mul (l2_opNorm_sub_mul_transpose_le_one hU) hW₀_norm
                hW₀_nn zero_le_one) (l2_opNorm_sub_mul_transpose_le_one hV)
                hQV_nn (by norm_num)
          _ = 1 := by norm_num
    let GR : Matrix m n ℝ := U * Vᵀ + W
    have hGR_mem : GR ∈ nuclearNormSubdiff R :=
      (mem_nuclearNormSubdiff_iff_exists_witness hU hV hσ hR).mpr ⟨W, rfl, hW_wit⟩
    have hW_pair : frobeniusBilin m n W (Rtilde - R) = nuclearNorm (perpProj Rtilde) := by
      rw [frobeniusBilin_eq_trace_transpose_mul]
      have hQtU : Q_Uᵀ = Q_U := by simp [Q_U, Matrix.transpose_mul]
      have hQtV : Q_Vᵀ = Q_V := by simp [Q_V, Matrix.transpose_mul]
      calc (Wᵀ * (Rtilde - R)).trace
          = (Q_V * (W₀ᵀ * Q_U * (Rtilde - R))).trace := by
              simp only [W, Matrix.transpose_mul, hQtU, hQtV, Matrix.mul_assoc]
        _ = (W₀ᵀ * (Q_U * (Rtilde - R) * Q_V)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = nuclearNorm (perpProj Rtilde) := by
              change (W₀ᵀ * perpProj (Rtilde - R)).trace = _
              rw [hperp_sub, hW₀_tr]
    have hmono : frobeniusBilin m n GR (Rtilde - R) ≤ frobeniusBilin m n G (Rtilde - R) := by
      have h1 := (mem_nuclearNormSubdiff_iff.mp hG_mem) R
      have h2 := (mem_nuclearNormSubdiff_iff.mp hGR_mem) Rtilde
      rw [← frobeniusBilin_eq_trace_transpose_mul,
        show R - Rtilde = -(Rtilde - R) by abel, map_neg] at h1
      rw [← frobeniusBilin_eq_trace_transpose_mul] at h2
      linarith
    let Δ : Matrix m n ℝ := Y - R₀
    have hpol : open scoped Matrix.Norms.Frobenius in
        ‖Rtilde - R₀‖ ^ 2 + ‖Rtilde - R‖ ^ 2 - ‖R - R₀‖ ^ 2 =
          2 * frobeniusBilin m n Δ (Rtilde - R) - lam * frobeniusBilin m n G (Rtilde - R) := by
      open scoped Matrix.Norms.Frobenius in
      have hsq : ‖R - R₀‖ ^ 2 =
          ‖Rtilde - R₀‖ ^ 2 + ‖Rtilde - R‖ ^ 2 -
            2 * frobeniusBilin m n (Rtilde - R₀) (Rtilde - R) := by
        have hid : R - R₀ = (Rtilde - R₀) - (Rtilde - R) := by abel
        rw [hid, norm_sub_sq_real, Matrix.frobenius_real_inner_eq_sum_mul, ← frobeniusBilin_apply]
        ring
      have hlin : frobeniusBilin m n (Rtilde - R₀) (Rtilde - R) =
          frobeniusBilin m n Δ (Rtilde - R) - frobeniusBilin m n (Y - Rtilde) (Rtilde - R) := by
        rw [show Rtilde - R₀ = Δ - (Y - Rtilde) by dsimp [Δ]; abel]
        simp only [map_sub, LinearMap.sub_apply]
        ring
      have hGscale : (2 : ℝ) * frobeniusBilin m n (Y - Rtilde) (Rtilde - R) =
          lam * frobeniusBilin m n G (Rtilde - R) := by
        calc 2 * frobeniusBilin m n (Y - Rtilde) (Rtilde - R)
            = frobeniusBilin m n ((2 : ℝ) • (Y - Rtilde)) (Rtilde - R) := by
                rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          _ = frobeniusBilin m n (lam • G) (Rtilde - R) := by rw [hlamG]
          _ = lam * frobeniusBilin m n G (Rtilde - R) := by
                rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [hsq, hlin, ← hGscale]
      ring
    have hperp_cancel :
        2 * frobeniusBilin m n Δ (perpProj Rtilde) - lam * nuclearNorm (perpProj Rtilde) ≤ 0 := by
      open scoped Matrix.Norms.L2Operator in
      have hdual : frobeniusBilin m n Δ (perpProj Rtilde) ≤
          ‖Δ‖ * nuclearNorm (perpProj Rtilde) := by
        rw [frobeniusBilin_eq_trace_transpose_mul]
        exact (le_abs_self _).trans
          (abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm Δ (perpProj Rtilde))
      have h2Δ : 2 * ‖Δ‖ ≤ lam := hlam
      nlinarith [nuclearNorm_nonneg (perpProj Rtilde)]
    have hsplit_pair : ∀ A B : Matrix m n ℝ,
        frobeniusBilin m n A B =
          frobeniusBilin m n A (suppProj B) + frobeniusBilin m n A (perpProj B) := fun A B ↦ by
      rw [← map_add, show suppProj B + perpProj B = B by dsimp [suppProj]; abel]
    have hsupp_Δ_pair : frobeniusBilin m n Δ (suppProj (Rtilde - R)) =
        frobeniusBilin m n (suppProj Δ) (suppProj (Rtilde - R)) := by
      have hA : Δ = suppProj Δ + perpProj Δ := by dsimp [suppProj]; abel
      conv_lhs => rw [hA]
      rw [map_add, LinearMap.add_apply, frobeniusBilin_symm (perpProj Δ),
        horth_proj (Rtilde - R) Δ, add_zero]
    have hGR_expand : frobeniusBilin m n GR (Rtilde - R) =
        frobeniusBilin m n (U * Vᵀ) (suppProj (Rtilde - R)) + nuclearNorm (perpProj Rtilde) := by
      dsimp only [GR]
      rw [map_add, LinearMap.add_apply, hW_pair, hsplit_pair (U * Vᵀ) (Rtilde - R),
        horth_UV_perp (Rtilde - R), add_zero]
    have hstep1 : open scoped Matrix.Norms.Frobenius in
        ‖Rtilde - R₀‖ ^ 2 + ‖Rtilde - R‖ ^ 2 - ‖R - R₀‖ ^ 2 ≤
          2 * frobeniusBilin m n (suppProj Δ) (suppProj (Rtilde - R)) -
            lam * frobeniusBilin m n (U * Vᵀ) (suppProj (Rtilde - R)) := by
      rw [hpol, hsplit_pair Δ (Rtilde - R), hperp_sub, hsupp_Δ_pair]
      have hlam_mono : lam * frobeniusBilin m n GR (Rtilde - R) ≤
          lam * frobeniusBilin m n G (Rtilde - R) :=
        mul_le_mul_of_nonneg_left hmono hlam_nn
      rw [hGR_expand] at hlam_mono
      linarith
    have hnorm_supp_sub : open scoped Matrix.Norms.Frobenius in
        ‖suppProj (Rtilde - R)‖ ≤ ‖Rtilde - R‖ := by
      open scoped Matrix.Norms.Frobenius in
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hpyth : ‖Rtilde - R‖ ^ 2 =
          ‖suppProj (Rtilde - R)‖ ^ 2 + ‖perpProj (Rtilde - R)‖ ^ 2 := by
        have hdec : Rtilde - R = suppProj (Rtilde - R) + perpProj (Rtilde - R) := by
          dsimp [suppProj]; abel
        conv_lhs => rw [hdec]
        rw [norm_add_sq_real, Matrix.frobenius_real_inner_eq_sum_mul]
        change _ + 2 * frobeniusBilin m n (suppProj (Rtilde - R)) (perpProj (Rtilde - R)) + _ = _
        rw [horth_proj]; ring
      linarith [sq_nonneg ‖perpProj (Rtilde - R)‖]
    have hΔ_le : open scoped Matrix.Norms.L2Operator in ‖Δ‖ ≤ lam / 2 := by
      open scoped Matrix.Norms.L2Operator in
      linarith
    have hnorm_supp_Δ : open scoped Matrix.Norms.Frobenius in
        2 * ‖suppProj Δ‖ ≤ Real.sqrt 2 * lam * Real.sqrt (R.rank : ℝ) := by
      open scoped Matrix.Norms.Frobenius in
      have hsq1 : ‖suppProj Δ‖ ^ 2 ≤ 2 * (R.rank : ℝ) * (lam / 2) ^ 2 := by
        rw [← frobeniusBilin_self_eq_norm_sq]
        simpa only [suppProj, perpProj, Q_U, Q_V, Fintype.card_fin] using
          frobeniusBilin_self_orth_proj_le hU hV hΔ_le
      have hsq2 : (2 * ‖suppProj Δ‖) ^ 2 ≤
          (Real.sqrt 2 * lam * Real.sqrt (R.rank : ℝ)) ^ 2 := by
        calc (2 * ‖suppProj Δ‖) ^ 2 = 4 * ‖suppProj Δ‖ ^ 2 := by ring
          _ ≤ 4 * (2 * (R.rank : ℝ) * (lam / 2) ^ 2) := by linarith
          _ = 2 * (R.rank : ℝ) * lam ^ 2 := by ring
          _ = (Real.sqrt 2 * lam * Real.sqrt (R.rank : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg _)]
              ring
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq2
    have hnorm_UV : open scoped Matrix.Norms.Frobenius in
        ‖U * Vᵀ‖ = Real.sqrt (R.rank : ℝ) := by
      open scoped Matrix.Norms.Frobenius in
      have hsq : ‖U * Vᵀ‖ ^ 2 = (R.rank : ℝ) := by
        rw [← frobeniusBilin_self_eq_norm_sq, frobeniusBilin_eq_trace_transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose]
        calc (V * Uᵀ * (U * Vᵀ)).trace
            = (V * (Uᵀ * U) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
          _ = (Vᵀ * V).trace := by rw [hU, Matrix.mul_one, Matrix.trace_mul_comm]
          _ = (R.rank : ℝ) := by rw [hV, Matrix.trace_one, Fintype.card_fin]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hcs1 : open scoped Matrix.Norms.Frobenius in
        frobeniusBilin m n (suppProj Δ) (suppProj (Rtilde - R)) ≤
          ‖suppProj Δ‖ * ‖suppProj (Rtilde - R)‖ := by
      open scoped Matrix.Norms.Frobenius in
      have h := real_inner_le_norm (suppProj Δ) (suppProj (Rtilde - R))
      rwa [Matrix.frobenius_real_inner_eq_sum_mul, ← frobeniusBilin_apply] at h
    have hcs2 : open scoped Matrix.Norms.Frobenius in
        -frobeniusBilin m n (U * Vᵀ) (suppProj (Rtilde - R)) ≤
          ‖U * Vᵀ‖ * ‖suppProj (Rtilde - R)‖ := by
      open scoped Matrix.Norms.Frobenius in
      have h := real_inner_le_norm (-(U * Vᵀ)) (suppProj (Rtilde - R))
      rwa [inner_neg_left, Matrix.frobenius_real_inner_eq_sum_mul, ← frobeniusBilin_apply,
        norm_neg] at h
    open scoped Matrix.Norms.Frobenius in
    have hstep2 : 2 * frobeniusBilin m n (suppProj Δ) (suppProj (Rtilde - R)) -
        lam * frobeniusBilin m n (U * Vᵀ) (suppProj (Rtilde - R)) ≤
          (1 + Real.sqrt 2) * lam * Real.sqrt (R.rank : ℝ) * ‖Rtilde - R‖ := by
      calc 2 * frobeniusBilin m n (suppProj Δ) (suppProj (Rtilde - R)) -
            lam * frobeniusBilin m n (U * Vᵀ) (suppProj (Rtilde - R))
          = 2 * frobeniusBilin m n (suppProj Δ) (suppProj (Rtilde - R)) +
              lam * (-frobeniusBilin m n (U * Vᵀ) (suppProj (Rtilde - R))) := by ring
        _ ≤ 2 * (‖suppProj Δ‖ * ‖suppProj (Rtilde - R)‖) +
              lam * (‖U * Vᵀ‖ * ‖suppProj (Rtilde - R)‖) :=
            add_le_add (mul_le_mul_of_nonneg_left hcs1 zero_le_two)
              (mul_le_mul_of_nonneg_left hcs2 hlam_nn)
        _ = (2 * ‖suppProj Δ‖ + lam * ‖U * Vᵀ‖) * ‖suppProj (Rtilde - R)‖ := by ring
        _ ≤ (Real.sqrt 2 * lam * Real.sqrt (R.rank : ℝ) + lam * Real.sqrt (R.rank : ℝ)) *
              ‖suppProj (Rtilde - R)‖ := by
            gcongr
            rw [hnorm_UV]
        _ = (1 + Real.sqrt 2) * lam * Real.sqrt (R.rank : ℝ) * ‖suppProj (Rtilde - R)‖ := by ring
        _ ≤ (1 + Real.sqrt 2) * lam * Real.sqrt (R.rank : ℝ) * ‖Rtilde - R‖ :=
            mul_le_mul_of_nonneg_left hnorm_supp_sub (by positivity)
    open scoped Matrix.Norms.Frobenius in
    have hamgm : (1 + Real.sqrt 2) * lam * Real.sqrt (R.rank : ℝ) * ‖Rtilde - R‖ ≤
        (1 + Real.sqrt 2) ^ 2 / 4 * lam ^ 2 * (R.rank : ℝ) + ‖Rtilde - R‖ ^ 2 := by
      have hsq : ((1 + Real.sqrt 2) * lam * Real.sqrt (R.rank : ℝ)) ^ 2 / 4 =
          (1 + Real.sqrt 2) ^ 2 / 4 * lam ^ 2 * (R.rank : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
      nlinarith [sq_nonneg ((1 + Real.sqrt 2) * lam * Real.sqrt (R.rank : ℝ) / 2 - ‖Rtilde - R‖)]
    linarith

/-- Infimum formulation of `Matrix.nuclearPenalizedLS_oracle_inequality` over all comparison
matrices `R : Matrix m n ℝ`. -/
theorem nuclearPenalizedLS_oracle_inequality_sInf
    {lam : ℝ} {Y R₀ Rtilde : Matrix m n ℝ}
    (hmin : ∀ R : Matrix m n ℝ,
      nuclearPenalizedLSObj lam Y Rtilde ≤ nuclearPenalizedLSObj lam Y R)
    (hlam : open scoped Matrix.Norms.L2Operator in 2 * ‖Y - R₀‖ ≤ lam) :
    open scoped Matrix.Norms.Frobenius in
    ‖Rtilde - R₀‖ ^ 2 ≤
      sInf {t : ℝ | ∃ R : Matrix m n ℝ,
        t = ‖R - R₀‖ ^ 2 + (1 + Real.sqrt 2) ^ 2 / 4 * lam ^ 2 * (R.rank : ℝ)} := by
  open scoped Matrix.Norms.Frobenius in
  refine le_csInf ⟨‖(0 : Matrix m n ℝ) - R₀‖ ^ 2 +
      (1 + Real.sqrt 2) ^ 2 / 4 * lam ^ 2 * ((0 : Matrix m n ℝ).rank : ℝ), 0, rfl⟩ ?_
  rintro _ ⟨R, rfl⟩
  exact nuclearPenalizedLS_oracle_inequality hmin hlam R

/-- Rank-constrained oracle bound: specializing `Matrix.nuclearPenalizedLS_oracle_inequality` to
`R = R₀` when `R₀.rank ≤ K` yields
`‖Rtilde - R₀‖_F ^ 2 ≤ ((1 + √2) ^ 2 / 4) * lam ^ 2 * K`. -/
theorem nuclearPenalizedLS_rank_bound
    {lam : ℝ} {Y R₀ Rtilde : Matrix m n ℝ} {K : ℕ}
    (hmin : ∀ R : Matrix m n ℝ,
      nuclearPenalizedLSObj lam Y Rtilde ≤ nuclearPenalizedLSObj lam Y R)
    (hlam : open scoped Matrix.Norms.L2Operator in 2 * ‖Y - R₀‖ ≤ lam)
    (hrank : R₀.rank ≤ K) :
    open scoped Matrix.Norms.Frobenius in
    ‖Rtilde - R₀‖ ^ 2 ≤ (1 + Real.sqrt 2) ^ 2 / 4 * lam ^ 2 * (K : ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  have hor := nuclearPenalizedLS_oracle_inequality hmin hlam R₀
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hor
  have hcast : (R₀.rank : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hrank
  exact hor.trans (mul_le_mul_of_nonneg_left hcast (by positivity))

/-- Unconditional simplified rank-constrained oracle bound: when `R₀.rank ≤ K`,
`‖Rtilde - R₀‖_F ^ 2 ≤ 3 * lam ^ 2 * K / 2`. -/
theorem nuclearPenalizedLS_rank_bound_le
    {lam : ℝ} {Y R₀ Rtilde : Matrix m n ℝ} {K : ℕ}
    (hmin : ∀ R : Matrix m n ℝ,
      nuclearPenalizedLSObj lam Y Rtilde ≤ nuclearPenalizedLSObj lam Y R)
    (hlam : open scoped Matrix.Norms.L2Operator in 2 * ‖Y - R₀‖ ≤ lam)
    (hrank : R₀.rank ≤ K) :
    open scoped Matrix.Norms.Frobenius in
    ‖Rtilde - R₀‖ ^ 2 ≤ 3 * lam ^ 2 * (K : ℝ) / 2 := by
  have hconst : (1 + Real.sqrt 2) ^ 2 / 4 < 3 / 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hor := nuclearPenalizedLS_rank_bound hmin hlam hrank
  have hmul : (1 + Real.sqrt 2) ^ 2 / 4 * (lam ^ 2 * (K : ℝ)) ≤
      3 / 2 * (lam ^ 2 * (K : ℝ)) :=
    mul_le_mul_of_nonneg_right hconst.le (by positivity)
  linarith

/-- Strict simplified rank-constrained oracle bound: when `R₀.rank ≤ K`, `0 < lam`, and `0 < K`,
`‖Rtilde - R₀‖_F ^ 2 < 3 * lam ^ 2 * K / 2`. -/
theorem nuclearPenalizedLS_rank_bound_lt
    {lam : ℝ} {Y R₀ Rtilde : Matrix m n ℝ} {K : ℕ}
    (hmin : ∀ R : Matrix m n ℝ,
      nuclearPenalizedLSObj lam Y Rtilde ≤ nuclearPenalizedLSObj lam Y R)
    (hlam : open scoped Matrix.Norms.L2Operator in 2 * ‖Y - R₀‖ ≤ lam)
    (hrank : R₀.rank ≤ K) (hlam_pos : 0 < lam) (hK_pos : 0 < K) :
    open scoped Matrix.Norms.Frobenius in
    ‖Rtilde - R₀‖ ^ 2 < 3 * lam ^ 2 * (K : ℝ) / 2 := by
  have hconst : (1 + Real.sqrt 2) ^ 2 / 4 < 3 / 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hor := nuclearPenalizedLS_rank_bound hmin hlam hrank
  have hpos : 0 < lam ^ 2 * (K : ℝ) := by positivity
  have hmul : (1 + Real.sqrt 2) ^ 2 / 4 * (lam ^ 2 * (K : ℝ)) <
      3 / 2 * (lam ^ 2 * (K : ℝ)) :=
    mul_lt_mul_of_pos_right hconst hpos
  linarith

end OracleInequality

end Papers.arxiv_2402_10032
