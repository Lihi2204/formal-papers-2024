/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import Papers.arxiv_2401_12138.ConservativeOptimality

import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Regularized Conservative GP-OpInf-P Optimality and Consistency Bounds

Formalization of regularized `GP-OpInf-P` KKT conditions, Lyapunov optimality equivalence, unique
solvability, and consistency error bounds in Section 3.2 (`\label{ss:GPOPINF_conservative}`,
lines 569–610) of Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang, *Gradient
Preserving Operator Inference: Data-Driven Reduced-Order Models for Equations with Gradient
Structure* (`arXiv:2401.12138`, `manuscript_R1.tex`). Unregularized
KKT equivalence lives in `Papers.«arxiv-2401.12138».ConservativeOptimality`; adaptive spectral
regularization `\eqref{eq:epsilon}` and skew-symmetrization live in
`Papers.«arxiv-2401.12138».ConservativeRegularization`; Section 3.2 witnesses live in
`Papers.«arxiv-2401.12138».ConservativeOptWitnesses`.

## Main declarations

- **Regularized `GP-OpInf-P` & consistency (`RegularizedConservativeOpInf`)**:
  `Papers.«arxiv-2401.12138».regConservativeLagrangian`,
  `Papers.«arxiv-2401.12138».regConservativeLagrangian_def`,
  `Papers.«arxiv-2401.12138».hasGradientAt_regConservativeLagrangian`,
  `Papers.«arxiv-2401.12138».hasGradientAt_regConservativeLagrangian_zero_iff`,
  `Papers.«arxiv-2401.12138».IsRegConservativeKKT`,
  `Papers.«arxiv-2401.12138».isRegConservativeKKT_def`,
  `Papers.«arxiv-2401.12138».isRegConservativeKKT_iff`,
  `Papers.«arxiv-2401.12138».isRegConservativeKKT_iff_hasGradientAt`,
  `Papers.«arxiv-2401.12138».exists_isRegConservativeKKT_iff_lyapunov`,
  `Papers.«arxiv-2401.12138».regObj_skew_pythagorean`,
  `Papers.«arxiv-2401.12138».isRegSkewMinimizer_iff_lyapunov`,
  `Papers.«arxiv-2401.12138».posDef_gram_add_smul`,
  `Papers.«arxiv-2401.12138».existsUnique_regSkew_lyapunov`,
  `Papers.«arxiv-2401.12138».existsUnique_regSkewMinimizer_of_pos`,
  `Papers.«arxiv-2401.12138».reg_lyapunov_consistency_eq`,
  `Papers.«arxiv-2401.12138».reg_lyapunov_consistency_eq_lyapunovSolve`,
  `Papers.«arxiv-2401.12138».reg_lyapunov_consistency_norm_le`,
  `Papers.«arxiv-2401.12138».reg_lyapunov_consistency_norm_le_of_eigenvalues₀`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{ss:GPOPINF_conservative}`
  (L569–610), strictly before `\end{document}`:
  - L579–595 (`\eqref{eq:opt}`, L588–589, `\eqref{eq:case1-op4}`):
    `Papers.«arxiv-2401.12138».regConservativeLagrangian`,
    `Papers.«arxiv-2401.12138».IsRegConservativeKKT`,
    `Papers.«arxiv-2401.12138».isRegSkewMinimizer_iff_lyapunov`,
    `Papers.«arxiv-2401.12138».existsUnique_regSkewMinimizer_of_pos`,
    `Papers.«arxiv-2401.12138».reg_lyapunov_consistency_norm_le`.

## Formalization notes

Notes for `\eqref{eq:epsilon}` and `\eqref{eq:case1-op-r2}` are documented in
`Papers.«arxiv-2401.12138».ConservativeRegularization` and
`Papers.«arxiv-2401.12138».ConservativeOptWitnesses`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2401_12138

section LocalFrobeniusHelpers

private lemma frobenius_real_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

private lemma frobenius_real_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]

private lemma frobenius_inner_transpose_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n m ℝ) (B : Matrix m n ℝ) : ⟪Aᵀ, B⟫_ℝ = ⟪A, Bᵀ⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.trace_mul_comm]

private lemma frobenius_inner_mul_right {r s : Type*} [Fintype r] [Fintype s]
    (A : Matrix r s ℝ) (H : Matrix r r ℝ) (Fr : Matrix r s ℝ) :
    ⟪A, H * Fr⟫_ℝ = ⟪A * Frᵀ, H⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (Aᵀ * H) Fr, ← Matrix.mul_assoc]

private lemma frobenius_inner_eq_zero_of_isSymm_of_skewSymm {r : Type*} [Fintype r]
    {A B : Matrix r r ℝ} (hA : Aᵀ = A) (hB : Bᵀ = -B) : ⟪A, B⟫_ℝ = 0 := by
  have h1 : ⟪A, B⟫_ℝ = -⟪A, B⟫_ℝ := by
    calc ⟪A, B⟫_ℝ = ⟪Aᵀ, B⟫_ℝ := by rw [hA]
      _ = ⟪A, Bᵀ⟫_ℝ := frobenius_inner_transpose_left A B
      _ = ⟪A, -B⟫_ℝ := by rw [hB]
      _ = -⟪A, B⟫_ℝ := inner_neg_right A B
  linarith

private lemma frobFitObj_add_expand {r s : Type*} [Fintype r] [Fintype s]
    (Ydotr Fr : Matrix r s ℝ) (Dr H : Matrix r r ℝ) :
    frobFitObj Ydotr Fr (Dr + H) =
      frobFitObj Ydotr Fr Dr - 2 * ⟪(Ydotr - Dr * Fr) * Frᵀ, H⟫_ℝ + ‖H * Fr‖ ^ 2 := by
  rw [frobFitObj_def, frobFitObj_def, Matrix.add_mul, sub_add_eq_sub_sub,
    norm_sub_sq_real, frobenius_inner_mul_right]

private lemma hasGradientAt_frobenius_inner {m n : Type*} [Fintype m] [Fintype n]
    (G X : Matrix m n ℝ) : HasGradientAt (fun Y : Matrix m n ℝ ↦ ⟪G, Y⟫_ℝ) G X := by
  rw [hasGradientAt_iff_isLittleO]
  have hzero : (fun Y : Matrix m n ℝ ↦ ⟪G, Y⟫_ℝ - ⟪G, X⟫_ℝ - ⟪G, Y - X⟫_ℝ) = 0 := by
    ext Y; rw [inner_sub_right]; simp only [Pi.zero_apply]; ring
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

private lemma hasGradientAt_frobenius_inner_add_transpose {r : Type*} [Fintype r]
    (Lambda X : Matrix r r ℝ) :
    HasGradientAt (fun D : Matrix r r ℝ ↦ ⟪Lambda, D + Dᵀ⟫_ℝ) (Lambda + Lambdaᵀ) X := by
  have heq : (fun D : Matrix r r ℝ ↦ ⟪Lambda, D + Dᵀ⟫_ℝ) =
      fun D ↦ ⟪Lambda + Lambdaᵀ, D⟫_ℝ := by
    ext D; rw [inner_add_right, inner_add_left, frobenius_inner_transpose_left Lambda D]
  rw [heq]
  exact hasGradientAt_frobenius_inner (Lambda + Lambdaᵀ) X

private lemma hasGradientAt_half_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) : HasGradientAt (fun Y : Matrix m n ℝ ↦ (1 / 2 : ℝ) * ‖Y‖ ^ 2) X X := by
  rw [hasGradientAt_iff_isLittleO]
  have hdiff : (fun Y : Matrix m n ℝ ↦ (1 / 2 : ℝ) * ‖Y‖ ^ 2 - (1 / 2 : ℝ) * ‖X‖ ^ 2 -
      ⟪X, Y - X⟫_ℝ) = fun Y ↦ (1 / 2 : ℝ) * ‖Y - X‖ ^ 2 := by
    ext Y
    have h1 : ‖Y‖ ^ 2 = ‖X + (Y - X)‖ ^ 2 := by rw [add_sub_cancel]
    rw [h1, norm_add_sq_real]; ring
  rw [hdiff]
  have hsq : (fun Y : Matrix m n ℝ ↦ (1 / 2 : ℝ) * ‖Y - X‖ ^ 2) =O[nhds X]
      fun Y ↦ ‖Y - X‖ ^ 2 :=
    Asymptotics.IsBigO.const_mul_left (Asymptotics.isBigO_refl _ _) (1 / 2 : ℝ)
  have ho : (fun Y : Matrix m n ℝ ↦ ‖Y - X‖ ^ 2) =o[nhds X] fun Y ↦ Y - X := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds X hc] with Y hY
    rw [Metric.mem_ball, dist_eq_norm] at hY
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hY.le (norm_nonneg _)
  exact hsq.trans_isLittleO ho

private lemma hasGradientAt_matrix_const_mul {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → ℝ} {f' X : Matrix m n ℝ} (c : ℝ) (hf : HasGradientAt f f' X) :
    HasGradientAt (fun Y ↦ c * f Y) (c • f') X := by
  rw [hasGradientAt_iff_isLittleO] at hf ⊢
  refine (hf.const_smul_left c).congr (fun Y ↦ ?_) (fun _ ↦ rfl)
  simp only [Pi.smul_apply, smul_eq_mul, frobenius_real_inner_smul_left]; ring

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_isLittleO] at hf hg ⊢
  refine (hf.add hg).congr (fun y ↦ ?_) (fun _ ↦ rfl)
  simp only [inner_add_left]; ring

private lemma lyapunov_lhs_sub_transpose_eq {r s : Type*} [Fintype r] [Fintype s]
    (Ydotr Fr : Matrix r s ℝ) {Dr : Matrix r r ℝ} (hDr : Drᵀ = -Dr) :
    (Ydotr - Dr * Fr) * Frᵀ - ((Ydotr - Dr * Fr) * Frᵀ)ᵀ =
      (Ydotr * Frᵀ - Fr * Ydotrᵀ) - ((Fr * Frᵀ) * Dr + Dr * (Fr * Frᵀ)) := by
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, hDr, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg,
    Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc]
  abel

private lemma zero_le_quadratic_sub_linear_imp_eq_zero {c d : ℝ}
    (h : ∀ t : ℝ, 0 ≤ -2 * t * c + t ^ 2 * d) : c = 0 := by
  by_contra hc
  have ht := h (c / (|d| + 1))
  have hpos : 0 < |d| + 1 := by positivity
  have hle : d ≤ |d| := le_abs_self d
  have hmul : c ^ 2 * d ≤ c ^ 2 * |d| := mul_le_mul_of_nonneg_left hle (sq_nonneg c)
  have hden : (|d| + 1) ^ 2 > 0 := sq_pos_of_pos hpos
  have hstep : (-2 * (c / (|d| + 1)) * c + (c / (|d| + 1)) ^ 2 * d) * (|d| + 1) ^ 2 =
      -2 * c ^ 2 * (|d| + 1) + c ^ 2 * d := by field_simp [hpos.ne']
  have hneg : -2 * c ^ 2 * (|d| + 1) + c ^ 2 * d < 0 := by
    have hcsq : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    nlinarith
  nlinarith [mul_nonneg ht hden.le]

private lemma eq_transpose_of_inner_skew_eq_zero {r : Type*} [Fintype r] {R : Matrix r r ℝ}
    (h : ⟪R, R - Rᵀ⟫_ℝ = 0) : R = Rᵀ := by
  have h2 : 2 * ⟪R, R - Rᵀ⟫_ℝ = ‖R - Rᵀ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left,
      frobenius_inner_transpose_left R (R - Rᵀ),
      show (R - Rᵀ)ᵀ = -(R - Rᵀ) by rw [Matrix.transpose_sub, Matrix.transpose_transpose]; abel,
      inner_neg_right]
    ring
  have hnorm : ‖R - Rᵀ‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

end LocalFrobeniusHelpers

/-! ### 1. Regularized Conservative GP-OpInf-P and Consistency Bounds -/

section RegularizedConservativeOpInf

variable {r s : Type*} [Fintype r] [Fintype s]

/-- Regularized conservative Lagrangian with Frobenius penalty `eps` for `GP-OpInf-P`. -/
def regConservativeLagrangian (Ydotr Fr : Matrix r s ℝ) (eps : ℝ)
    (Dr Lambda : Matrix r r ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr + (eps / 2 : ℝ) * ‖Dr‖ ^ 2 + ⟪Lambda, Dr + Drᵀ⟫_ℝ

/-- Definitional expansion of `Papers.«arxiv-2401.12138».regConservativeLagrangian`. -/
theorem regConservativeLagrangian_def (Ydotr Fr : Matrix r s ℝ) (eps : ℝ)
    (Dr Lambda : Matrix r r ℝ) :
    regConservativeLagrangian Ydotr Fr eps Dr Lambda =
      (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr + (eps / 2 : ℝ) * ‖Dr‖ ^ 2 +
        ⟪Lambda, Dr + Drᵀ⟫_ℝ := by rfl

/-- Exact Frobenius gradient of `Dr ↦ regConservativeLagrangian Ydotr Fr eps Dr Lambda`:
`-(Ẏ_r - D_r F_r) F_rᵀ + ε D_r + (Λ + Λᵀ)`. -/
theorem hasGradientAt_regConservativeLagrangian (Ydotr Fr : Matrix r s ℝ) (eps : ℝ)
    (Dr Lambda : Matrix r r ℝ) :
    HasGradientAt (fun X ↦ regConservativeLagrangian Ydotr Fr eps X Lambda)
      (-((Ydotr - Dr * Fr) * Frᵀ) + eps • Dr + (Lambda + Lambdaᵀ)) Dr := by
  have hf : HasGradientAt (fun X ↦ (1 / 2 : ℝ) * frobFitObj Ydotr Fr X)
      (-((Ydotr - Dr * Fr) * Frᵀ)) Dr := by
    have h1 : (1 / 2 : ℝ) • ((-2 : ℝ) • ((Ydotr - Dr * Fr) * Frᵀ)) =
        -((Ydotr - Dr * Fr) * Frᵀ) := by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]; ring
    simpa only [h1] using
      hasGradientAt_matrix_const_mul (1 / 2 : ℝ) (hasGradientAt_frobFitObj Ydotr Fr Dr)
  have hreg : HasGradientAt (fun X : Matrix r r ℝ ↦ (eps / 2 : ℝ) * ‖X‖ ^ 2) (eps • Dr) Dr := by
    have hfn : (fun Y : Matrix r r ℝ ↦ eps * ((1 / 2 : ℝ) * ‖Y‖ ^ 2)) =
        fun Y ↦ (eps / 2 : ℝ) * ‖Y‖ ^ 2 := funext fun Y ↦ by ring
    simpa only [hfn] using hasGradientAt_matrix_const_mul eps (hasGradientAt_half_norm_sq Dr)
  exact hasGradientAt_add (hasGradientAt_add hf hreg)
    (hasGradientAt_frobenius_inner_add_transpose Lambda Dr)

/-- Zero-gradient stationarity condition for `regConservativeLagrangian`. -/
theorem hasGradientAt_regConservativeLagrangian_zero_iff (Ydotr Fr : Matrix r s ℝ) (eps : ℝ)
    (Dr Lambda : Matrix r r ℝ) :
    HasGradientAt (fun X ↦ regConservativeLagrangian Ydotr Fr eps X Lambda) 0 Dr ↔
      (Ydotr - Dr * Fr) * Frᵀ - eps • Dr = Lambda + Lambdaᵀ := by
  have hg := hasGradientAt_regConservativeLagrangian Ydotr Fr eps Dr Lambda
  constructor
  · intro h0
    have heq := hg.unique h0
    ext i j
    have hij := congrFun (congrFun heq i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] at hij ⊢
    linarith
  · intro heq
    have h0 : -((Ydotr - Dr * Fr) * Frᵀ) + eps • Dr + (Lambda + Lambdaᵀ) = 0 := by
      rw [← heq]; abel
    rwa [← h0]

/-- KKT optimality system for regularized `GP-OpInf-P`: gradient stationarity and
skew-symmetry `D_rᵀ = -D_r`. -/
def IsRegConservativeKKT (Ydotr Fr : Matrix r s ℝ) (eps : ℝ)
    (Dr Lambda : Matrix r r ℝ) : Prop :=
  (Ydotr - Dr * Fr) * Frᵀ - eps • Dr = Lambda + Lambdaᵀ ∧ Drᵀ = -Dr

/-- Definitional expansion of `Papers.«arxiv-2401.12138».IsRegConservativeKKT`. -/
theorem isRegConservativeKKT_def (Ydotr Fr : Matrix r s ℝ) (eps : ℝ)
    (Dr Lambda : Matrix r r ℝ) :
    IsRegConservativeKKT Ydotr Fr eps Dr Lambda ↔
      (Ydotr - Dr * Fr) * Frᵀ - eps • Dr = Lambda + Lambdaᵀ ∧ Drᵀ = -Dr := Iff.rfl

@[simp, grind =] theorem isRegConservativeKKT_iff {Ydotr Fr : Matrix r s ℝ} {eps : ℝ}
    {Dr Lambda : Matrix r r ℝ} :
    IsRegConservativeKKT Ydotr Fr eps Dr Lambda ↔
      (Ydotr - Dr * Fr) * Frᵀ - eps • Dr = Lambda + Lambdaᵀ ∧ Drᵀ = -Dr := Iff.rfl

/-- `IsRegConservativeKKT` is equivalent to stationarity of `regConservativeLagrangian` plus
skew-symmetry of `Dr`. -/
theorem isRegConservativeKKT_iff_hasGradientAt {Ydotr Fr : Matrix r s ℝ} {eps : ℝ}
    {Dr Lambda : Matrix r r ℝ} :
    IsRegConservativeKKT Ydotr Fr eps Dr Lambda ↔
      HasGradientAt (fun X ↦ regConservativeLagrangian Ydotr Fr eps X Lambda) 0 Dr ∧
        Drᵀ = -Dr := by
  rw [isRegConservativeKKT_iff, hasGradientAt_regConservativeLagrangian_zero_iff]

private lemma isSymm_reg_residual_iff_lyapunov [DecidableEq r] (Ydotr Fr : Matrix r s ℝ)
    (eps : ℝ) {Dr : Matrix r r ℝ} (hDr : Drᵀ = -Dr) :
    ((Ydotr - Dr * Fr) * Frᵀ - eps • Dr).IsSymm ↔
      (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * Dr + Dr * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) =
        Ydotr * Frᵀ - Fr * Ydotrᵀ := by
  have h1 : ((Ydotr - Dr * Fr) * Frᵀ - eps • Dr) - ((Ydotr - Dr * Fr) * Frᵀ - eps • Dr)ᵀ =
      (Ydotr * Frᵀ - Fr * Ydotrᵀ) -
        ((Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * Dr +
          Dr * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ))) := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hDr, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    have hbase := lyapunov_lhs_sub_transpose_eq Ydotr Fr hDr
    calc (Ydotr - Dr * Fr) * Frᵀ - eps • Dr - (((Ydotr - Dr * Fr) * Frᵀ)ᵀ - eps • -Dr)
        = ((Ydotr - Dr * Fr) * Frᵀ - ((Ydotr - Dr * Fr) * Frᵀ)ᵀ) - (2 : ℝ) • (eps • Dr) := by
          rw [smul_neg, sub_neg_eq_add, two_smul]; abel
      _ = (Ydotr * Frᵀ - Fr * Ydotrᵀ) - ((Fr * Frᵀ) * Dr + Dr * (Fr * Frᵀ)) -
            (eps • Dr + eps • Dr) := by rw [hbase, two_smul]
      _ = (Ydotr * Frᵀ - Fr * Ydotrᵀ) -
            (Fr * Frᵀ * Dr + eps • Dr + (Dr * (Fr * Frᵀ) + eps • Dr)) := by abel
  rw [Matrix.IsSymm, ← sub_eq_zero,
    show ((Ydotr - Dr * Fr) * Frᵀ - eps • Dr)ᵀ - ((Ydotr - Dr * Fr) * Frᵀ - eps • Dr) =
      -(((Ydotr - Dr * Fr) * Frᵀ - eps • Dr) - ((Ydotr - Dr * Fr) * Frᵀ - eps • Dr)ᵀ) by abel,
    neg_eq_zero, h1, sub_eq_zero, eq_comm]

/-- Existence of a KKT multiplier `Λ` for `IsRegConservativeKKT` is equivalent to skew-symmetry of
`Dr` plus the perturbed Lyapunov equation
`(Fr * Frᵀ + eps • 1) * Dr + Dr * (Fr * Frᵀ + eps • 1) = Ydotr * Frᵀ - Fr * Ydotrᵀ`. -/
theorem exists_isRegConservativeKKT_iff_lyapunov [DecidableEq r] (Ydotr Fr : Matrix r s ℝ)
    (eps : ℝ) (Dr : Matrix r r ℝ) :
    (∃ Lambda : Matrix r r ℝ, IsRegConservativeKKT Ydotr Fr eps Dr Lambda) ↔
      Drᵀ = -Dr ∧
        (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * Dr + Dr * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) =
          Ydotr * Frᵀ - Fr * Ydotrᵀ := by
  constructor
  · rintro ⟨Lambda, hkkt⟩
    rw [isRegConservativeKKT_iff] at hkkt
    refine ⟨hkkt.2, (isSymm_reg_residual_iff_lyapunov Ydotr Fr eps hkkt.2).mp ?_⟩
    rw [Matrix.IsSymm, hkkt.1, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  · rintro ⟨hDr, hlyap⟩
    have hsym := (isSymm_reg_residual_iff_lyapunov Ydotr Fr eps hDr).mpr hlyap
    refine ⟨(1 / 2 : ℝ) • ((Ydotr - Dr * Fr) * Frᵀ - eps • Dr), ?_, hDr⟩
    rw [Matrix.transpose_smul, hsym.eq, ← two_smul ℝ _, smul_smul]; norm_num

private lemma regObj_add_expand (Ydotr Fr : Matrix r s ℝ) (eps : ℝ) (Dr H : Matrix r r ℝ) :
    (1 / 2 : ℝ) * frobFitObj Ydotr Fr (Dr + H) + (eps / 2 : ℝ) * ‖Dr + H‖ ^ 2 =
      ((1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr + (eps / 2 : ℝ) * ‖Dr‖ ^ 2) -
        ⟪(Ydotr - Dr * Fr) * Frᵀ - eps • Dr, H⟫_ℝ +
        ((1 / 2 : ℝ) * ‖H * Fr‖ ^ 2 + (eps / 2 : ℝ) * ‖H‖ ^ 2) := by
  have hnorm : ‖Dr + H‖ ^ 2 = ‖Dr‖ ^ 2 + 2 * ⟪Dr, H⟫_ℝ + ‖H‖ ^ 2 := norm_add_sq_real Dr H
  rw [frobFitObj_add_expand, hnorm, inner_sub_left, frobenius_real_inner_smul_left]; ring

/-- **Pythagorean optimality identity for the Frobenius-regularized conservative objective**. -/
theorem regObj_skew_pythagorean [DecidableEq r] {Ydotr Fr : Matrix r s ℝ} {eps : ℝ}
    {Dr X : Matrix r r ℝ} (hDr : Drᵀ = -Dr)
    (hlyap :
      (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * Dr + Dr * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) =
        Ydotr * Frᵀ - Fr * Ydotrᵀ)
    (hX : Xᵀ = -X) :
    (1 / 2 : ℝ) * frobFitObj Ydotr Fr X + (eps / 2 : ℝ) * ‖X‖ ^ 2 =
      ((1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr + (eps / 2 : ℝ) * ‖Dr‖ ^ 2) +
        ((1 / 2 : ℝ) * ‖(X - Dr) * Fr‖ ^ 2 + (eps / 2 : ℝ) * ‖X - Dr‖ ^ 2) := by
  have hsym := (isSymm_reg_residual_iff_lyapunov Ydotr Fr eps hDr).mpr hlyap
  have hHskew : (X - Dr)ᵀ = -(X - Dr) := by rw [Matrix.transpose_sub, hX, hDr]; abel
  have horth : ⟪(Ydotr - Dr * Fr) * Frᵀ - eps • Dr, X - Dr⟫_ℝ = 0 :=
    frobenius_inner_eq_zero_of_isSymm_of_skewSymm hsym.eq hHskew
  calc (1 / 2 : ℝ) * frobFitObj Ydotr Fr X + (eps / 2 : ℝ) * ‖X‖ ^ 2
      = (1 / 2 : ℝ) * frobFitObj Ydotr Fr (Dr + (X - Dr)) +
          (eps / 2 : ℝ) * ‖Dr + (X - Dr)‖ ^ 2 := by rw [add_sub_cancel]
    _ = _ := by rw [regObj_add_expand, horth, sub_zero]

/-- **Variational optimality equivalence for regularized `GP-OpInf-P`**: for `0 ≤ eps`,
skew-symmetric `Dr` minimizes `(1/2) ‖Ẏ_r - X F_r‖_F² + (eps / 2) ‖X‖_F²` over skew-symmetric
matrices iff it solves the perturbed Lyapunov equation. -/
theorem isRegSkewMinimizer_iff_lyapunov [DecidableEq r] (Ydotr Fr : Matrix r s ℝ) {eps : ℝ}
    (heps : 0 ≤ eps) (Dr : Matrix r r ℝ) :
    IsRegSkewMinimizer Ydotr Fr eps Dr ↔
      Drᵀ = -Dr ∧
        (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * Dr + Dr * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) =
          Ydotr * Frᵀ - Fr * Ydotrᵀ := by
  rw [isRegSkewMinimizer_iff]
  constructor
  · rintro ⟨hDr, hmin⟩
    refine ⟨hDr, (isSymm_reg_residual_iff_lyapunov Ydotr Fr eps hDr).mp ?_⟩
    let R : Matrix r r ℝ := (Ydotr - Dr * Fr) * Frᵀ - eps • Dr
    let H : Matrix r r ℝ := R - Rᵀ
    have hHskew : Hᵀ = -H := by
      simp only [H, Matrix.transpose_sub, Matrix.transpose_transpose]; abel
    have hquad : ∀ t : ℝ, 0 ≤ -2 * t * ⟪R, H⟫_ℝ + t ^ 2 * (‖H * Fr‖ ^ 2 + eps * ‖H‖ ^ 2) :=
      fun t ↦ by
        have hskew_t : (Dr + t • H)ᵀ = -(Dr + t • H) := by
          rw [Matrix.transpose_add, Matrix.transpose_smul, hDr, hHskew, smul_neg]; abel
        have hle := hmin (Dr + t • H) hskew_t
        have hexp := regObj_add_expand Ydotr Fr eps Dr (t • H)
        rw [Matrix.smul_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, frobenius_real_inner_smul_right] at hexp
        linarith
    exact (eq_transpose_of_inner_skew_eq_zero (zero_le_quadratic_sub_linear_imp_eq_zero hquad)).symm
  · rintro ⟨hDr, hlyap⟩
    refine ⟨hDr, fun X hX ↦ ?_⟩
    rw [regObj_skew_pythagorean hDr hlyap hX]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖(X - Dr) * Fr‖ ^ 2 + (eps / 2 : ℝ) * ‖X - Dr‖ ^ 2 := by
      positivity
    linarith

private lemma posSemidef_add_posDef {r : Type*} {A B : Matrix r r ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  refine ⟨hA.1.add hB.1, fun x hx ↦ ?_⟩
  have h1 : 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj := hA.2 x
  have h2 : 0 < x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * B i j * xj := hB.2 hx
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A + B) i j * xj) =
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) +
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * B i j * xj) := by
    simp only [Finsupp.sum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  linarith

end RegularizedConservativeOpInf

section GramPosDef

/-- For `0 < eps`, `Fr * Frᵀ + eps • 1` is strictly positive definite (`PosDef`). -/
theorem posDef_gram_add_smul {r s : Type*} [Finite r] [Fintype s] [DecidableEq r]
    (Fr : Matrix r s ℝ) {eps : ℝ} (heps : 0 < eps) :
    (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)).PosDef := by
  have hgram : (Fr * Frᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self Frᵀ
  exact posSemidef_add_posDef hgram (Matrix.PosDef.one.smul heps)

end GramPosDef

section RegularizedConservativeOpInf

variable {r s : Type*} [Fintype r] [Fintype s]

/-- Existence and uniqueness of the skew-symmetric solution to the regularized Lyapunov equation
when `0 < eps`, realized explicitly by `Matrix.lyapunovSolve`. -/
theorem existsUnique_regSkew_lyapunov [DecidableEq r] (Ydotr Fr : Matrix r s ℝ) {eps : ℝ}
    (heps : 0 < eps) :
    ∃! Dr : Matrix r r ℝ, Drᵀ = -Dr ∧
      (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * Dr + Dr * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) =
        Ydotr * Frᵀ - Fr * Ydotrᵀ := by
  have hS := posDef_gram_add_smul Fr heps
  have hC : (Ydotr * Frᵀ - Fr * Ydotrᵀ)ᵀ = -(Ydotr * Frᵀ - Fr * Ydotrᵀ) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]; abel
  refine ⟨Matrix.lyapunovSolve (Fr * Frᵀ + eps • 1) (Ydotr * Frᵀ - Fr * Ydotrᵀ),
    ⟨hS.transpose_lyapunovSolve_eq_neg_of_skew hC, hS.mul_lyapunovSolve_add _⟩,
    fun X ⟨_, hX⟩ ↦ (hS.lyapunovSolve_eq_of_eq hX).symm⟩

/-- Existence and uniqueness of the global minimizer `IsRegSkewMinimizer Ydotr Fr eps` when
`0 < eps`, realized explicitly by `Matrix.lyapunovSolve`. -/
theorem existsUnique_regSkewMinimizer_of_pos (Ydotr Fr : Matrix r s ℝ) {eps : ℝ}
    (heps : 0 < eps) :
    ∃! Dr : Matrix r r ℝ, IsRegSkewMinimizer Ydotr Fr eps Dr := by
  classical
  obtain ⟨D0, hD0, huniq⟩ := existsUnique_regSkew_lyapunov Ydotr Fr heps
  refine ⟨D0, (isRegSkewMinimizer_iff_lyapunov Ydotr Fr heps.le D0).mpr hD0, fun X hX ↦ ?_⟩
  exact huniq X ((isRegSkewMinimizer_iff_lyapunov Ydotr Fr heps.le X).mp hX)

/-- Exact consistency equation between an unregularized Lyapunov solution `D₀` and a regularized
solution `D_ε`: `(F_r F_rᵀ + ε I)(D₀ - D_ε) + (D₀ - D_ε)(F_r F_rᵀ + ε I) = 2 ε D₀`. -/
theorem reg_lyapunov_consistency_eq [DecidableEq r] {Fr : Matrix r s ℝ} {C D₀ D_eps : Matrix r r ℝ}
    (eps : ℝ) (h0 : (Fr * Frᵀ) * D₀ + D₀ * (Fr * Frᵀ) = C)
    (heps : (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * D_eps +
      D_eps * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) = C) :
    (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * (D₀ - D_eps) +
      (D₀ - D_eps) * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) = (2 * eps) • D₀ := by
  have hadd : (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * D₀ +
      D₀ * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) = C + (2 * eps) • D₀ := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, ← h0, two_mul, add_smul]; abel
  rw [Matrix.mul_sub, Matrix.sub_mul]
  calc (Fr * Frᵀ + eps • 1) * D₀ - (Fr * Frᵀ + eps • 1) * D_eps +
        (D₀ * (Fr * Frᵀ + eps • 1) - D_eps * (Fr * Frᵀ + eps • 1))
      = ((Fr * Frᵀ + eps • 1) * D₀ + D₀ * (Fr * Frᵀ + eps • 1)) -
          ((Fr * Frᵀ + eps • 1) * D_eps + D_eps * (Fr * Frᵀ + eps • 1)) := by abel
    _ = (C + (2 * eps) • D₀) - C := by rw [hadd, heps]
    _ = (2 * eps) • D₀ := add_sub_cancel_left C _

/-- Explicit `lyapunovSolve` representation of the consistency error `D₀ - D_ε` for `0 < ε`. -/
theorem reg_lyapunov_consistency_eq_lyapunovSolve [DecidableEq r] {Fr : Matrix r s ℝ}
    {C D₀ D_eps : Matrix r r ℝ} {eps : ℝ} (heps_pos : 0 < eps)
    (h0 : (Fr * Frᵀ) * D₀ + D₀ * (Fr * Frᵀ) = C)
    (heps : (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * D_eps +
      D_eps * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) = C) :
    D₀ - D_eps = (2 * eps) • Matrix.lyapunovSolve (Fr * Frᵀ + eps • 1) D₀ := by
  have hS := posDef_gram_add_smul Fr heps_pos
  have h1 : Matrix.lyapunovSolve (Fr * Frᵀ + eps • 1) ((2 * eps) • D₀) = D₀ - D_eps :=
    hS.lyapunovSolve_eq_of_eq (reg_lyapunov_consistency_eq eps h0 heps)
  have hlin : (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) *
        ((2 * eps) • Matrix.lyapunovSolve (Fr * Frᵀ + eps • 1) D₀) +
      ((2 * eps) • Matrix.lyapunovSolve (Fr * Frᵀ + eps • 1) D₀) *
        (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) = (2 * eps) • D₀ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hS.mul_lyapunovSolve_add D₀]
  exact h1.symm.trans (hS.lyapunovSolve_eq_of_eq hlin)

private lemma frobenius_inner_gram_left_nonneg (Fr : Matrix r s ℝ) (E : Matrix r r ℝ) :
    0 ≤ ⟪E, (Fr * Frᵀ) * E⟫_ℝ := by
  have heq : ⟪E, (Fr * Frᵀ) * E⟫_ℝ = ‖Frᵀ * E‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [heq]; exact sq_nonneg _

private lemma frobenius_inner_gram_right_nonneg (Fr : Matrix r s ℝ) (E : Matrix r r ℝ) :
    0 ≤ ⟪E, E * (Fr * Frᵀ)⟫_ℝ := by
  have heq : ⟪E, E * (Fr * Frᵀ)⟫_ℝ = ‖E * Fr‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [heq]; exact sq_nonneg _

/-- Energy-type consistency bound for `GP-OpInf-P`: for `0 < ε`, `‖D₀ - D_ε‖_F ≤ ‖D₀‖_F`. -/
theorem reg_lyapunov_consistency_norm_le [DecidableEq r] {Fr : Matrix r s ℝ}
    {C D₀ D_eps : Matrix r r ℝ} {eps : ℝ} (heps_pos : 0 < eps)
    (h0 : (Fr * Frᵀ) * D₀ + D₀ * (Fr * Frᵀ) = C)
    (heps : (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * D_eps +
      D_eps * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) = C) :
    ‖D₀ - D_eps‖ ≤ ‖D₀‖ := by
  set E : Matrix r r ℝ := D₀ - D_eps
  have hinner : ⟪E, (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * E +
      E * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ))⟫_ℝ = ⟪E, (2 * eps) • D₀⟫_ℝ := by
    rw [reg_lyapunov_consistency_eq eps h0 heps]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, inner_add_right, inner_add_right, inner_add_right,
    frobenius_real_inner_smul_right, frobenius_real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hinner
  have hgl := frobenius_inner_gram_left_nonneg Fr E
  have hgr := frobenius_inner_gram_right_nonneg Fr E
  have hcs : ⟪E, D₀⟫_ℝ ≤ ‖E‖ * ‖D₀‖ := real_inner_le_norm E D₀
  have hsq : (2 * eps) * ‖E‖ ^ 2 ≤ (2 * eps) * (‖E‖ * ‖D₀‖) :=
    (show (2 * eps) * ‖E‖ ^ 2 ≤ (2 * eps) * ⟪E, D₀⟫_ℝ by linarith).trans
      (mul_le_mul_of_nonneg_left hcs (by positivity))
  by_cases hE0 : ‖E‖ = 0
  · rw [hE0]; exact norm_nonneg _
  · have hEpos : 0 < ‖E‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hE0)
    have h1 : ‖E‖ ^ 2 ≤ ‖E‖ * ‖D₀‖ := le_of_mul_le_mul_left hsq (by positivity)
    rw [sq] at h1; exact le_of_mul_le_mul_left h1 hEpos

private lemma frobenius_inner_hermitian_ge_eigenvalues₀ [DecidableEq r] [Nonempty r]
    {M : Matrix r r ℝ} (hM : M.IsHermitian) (E : Matrix r r ℝ) :
    hM.eigenvalues₀ ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * ‖E‖ ^ 2 ≤
      ⟪E, M * E⟫_ℝ := by
  have hsumE : ‖E‖ ^ 2 = ∑ j : r, ‖(WithLp.toLp 2 (E.col j) : EuclideanSpace ℝ r)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]; simp [Matrix.col_apply, sq]
  have hinnerE : ⟪E, M * E⟫_ℝ =
      ∑ j : r, ⟪(WithLp.toLp 2 (E.col j) : EuclideanSpace ℝ r),
        M.toEuclideanLin (WithLp.toLp 2 (E.col j))⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, mul_comm]
  rw [hsumE, hinnerE, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ hM.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin _

/-- Spectral consistency bound for `GP-OpInf-P`: for `0 ≤ ε`,
`(λ_min(F_r F_rᵀ) + ε) * ‖D₀ - D_ε‖_F ≤ ε * ‖D₀‖_F`. -/
theorem reg_lyapunov_consistency_norm_le_of_eigenvalues₀ [DecidableEq r] [Nonempty r]
    {Fr : Matrix r s ℝ} {C D₀ D_eps : Matrix r r ℝ} {eps : ℝ} (heps_nn : 0 ≤ eps)
    (h0 : (Fr * Frᵀ) * D₀ + D₀ * (Fr * Frᵀ) = C)
    (heps : (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * D_eps +
      D_eps * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) = C) :
    let hgram : (Fr * Frᵀ).IsHermitian := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        (Matrix.posSemidef_conjTranspose_mul_self Frᵀ).isHermitian
    let lamMin : ℝ :=
      hgram.eigenvalues₀ ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (lamMin + eps) * ‖D₀ - D_eps‖ ≤ eps * ‖D₀‖ := by
  intro hgram lamMin
  set E : Matrix r r ℝ := D₀ - D_eps
  have hcol_lb : lamMin * ‖E‖ ^ 2 ≤ ⟪E, (Fr * Frᵀ) * E⟫_ℝ :=
    frobenius_inner_hermitian_ge_eigenvalues₀ hgram E
  have hrow_lb : lamMin * ‖E‖ ^ 2 ≤ ⟪E, E * (Fr * Frᵀ)⟫_ℝ := by
    have hnormT : ‖Eᵀ‖ = ‖E‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, frobenius_inner_transpose_left, Matrix.transpose_transpose]
    have hswap : ⟪E, E * (Fr * Frᵀ)⟫_ℝ = ⟪Eᵀ, (Fr * Frᵀ) * Eᵀ⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, Matrix.trace_mul_comm Eᵀ (E * (Fr * Frᵀ)),
        Matrix.mul_assoc]
    rw [hswap, ← hnormT]
    exact frobenius_inner_hermitian_ge_eigenvalues₀ hgram Eᵀ
  have hinner : ⟪E, (Fr * Frᵀ + eps • (1 : Matrix r r ℝ)) * E +
      E * (Fr * Frᵀ + eps • (1 : Matrix r r ℝ))⟫_ℝ = ⟪E, (2 * eps) • D₀⟫_ℝ := by
    rw [reg_lyapunov_consistency_eq eps h0 heps]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, inner_add_right, inner_add_right, inner_add_right,
    frobenius_real_inner_smul_right, frobenius_real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hinner
  have hcs : ⟪E, D₀⟫_ℝ ≤ ‖E‖ * ‖D₀‖ := real_inner_le_norm E D₀
  have hbound : 2 * (lamMin + eps) * ‖E‖ ^ 2 ≤ 2 * (eps * ‖D₀‖ * ‖E‖) := by
    have h1 : 2 * (lamMin + eps) * ‖E‖ ^ 2 ≤ (2 * eps) * ⟪E, D₀⟫_ℝ := by linarith
    have h2 : (2 * eps) * ⟪E, D₀⟫_ℝ ≤ (2 * eps) * (‖E‖ * ‖D₀‖) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    linarith
  by_cases hE0 : ‖E‖ = 0
  · rw [hE0, mul_zero]; positivity
  · have hEpos : 0 < ‖E‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hE0)
    have h1 : (lamMin + eps) * ‖E‖ * ‖E‖ ≤ eps * ‖D₀‖ * ‖E‖ := by
      have hsq : ‖E‖ ^ 2 = ‖E‖ * ‖E‖ := sq ‖E‖
      nlinarith
    exact le_of_mul_le_mul_right h1 hEpos

end RegularizedConservativeOpInf

end Papers.arxiv_2401_12138
