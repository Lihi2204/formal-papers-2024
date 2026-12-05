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

public import Papers.arxiv_2401_12138.GPOpInfFramework

/-!
# Unregularized Conservative GP-OpInf KKT Optimality and Variational Equivalence

Formalization of the unregularized conservative *GP-OpInf* KKT conditions and Lyapunov optimality
equivalence in Section 3.2 (`\label{ss:GPOPINF_conservative}`, lines 538–560,
`\eqref{eq:case1-op1}`–`\eqref{eq:case1-op3}`) of Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
Kramer, and Zhu Wang, *Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
for Equations with Gradient Structure* (`arXiv:2401.12138`,
`manuscript_R1.tex`). Regularized `GP-OpInf-P`, spectral
regularization, and skew-symmetrization live in
`Papers.«arxiv-2401.12138».GPOpInfOptimization` and
`Papers.«arxiv-2401.12138».ConservativeOptWitnesses`.

## Main declarations

- **Unregularized conservative KKT & Lyapunov optimality (`ConservativeKKTAndLyapunov`)**:
  `Papers.«arxiv-2401.12138».conservativeLagrangian`,
  `Papers.«arxiv-2401.12138».conservativeLagrangian_def`,
  `Papers.«arxiv-2401.12138».hasGradientAt_conservativeLagrangian`,
  `Papers.«arxiv-2401.12138».hasGradientAt_conservativeLagrangian_zero_iff`,
  `Papers.«arxiv-2401.12138».IsConservativeKKT`,
  `Papers.«arxiv-2401.12138».isConservativeKKT_def`,
  `Papers.«arxiv-2401.12138».isConservativeKKT_iff`,
  `Papers.«arxiv-2401.12138».isConservativeKKT_iff_hasGradientAt`,
  `Papers.«arxiv-2401.12138».lyapunov_of_isConservativeKKT`,
  `Papers.«arxiv-2401.12138».exists_isConservativeKKT_iff_lyapunov`,
  `Papers.«arxiv-2401.12138».frobFitObj_skew_pythagorean`,
  `Papers.«arxiv-2401.12138».isSkewSymmMinimizer_iff_lyapunov`.

## Source correspondence

- `manuscript_R1.tex`, Section `\label{ss:GPOPINF_conservative}`
  (L538–560), strictly before `\end{document}`:
  - L542–554 (`\eqref{eq:case1-op1}`–`\eqref{eq:case1-op3}`):
    `Papers.«arxiv-2401.12138».conservativeLagrangian`,
    `Papers.«arxiv-2401.12138».IsConservativeKKT`,
    `Papers.«arxiv-2401.12138».exists_isConservativeKKT_iff_lyapunov`,
    `Papers.«arxiv-2401.12138».isSkewSymmMinimizer_iff_lyapunov`.

## Formalization notes

Notes for `\eqref{eq:epsilon}` and `\eqref{eq:case1-op-r2}` are documented in
`Papers.«arxiv-2401.12138».GPOpInfOptimization` and
`Papers.«arxiv-2401.12138».ConservativeOptWitnesses`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2401_12138

section FrobeniusHelpers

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

private lemma isSymm_residual_iff_lyapunov {r s : Type*} [Fintype r] [Fintype s]
    (Ydotr Fr : Matrix r s ℝ) {Dr : Matrix r r ℝ} (hDr : Drᵀ = -Dr) :
    ((Ydotr - Dr * Fr) * Frᵀ).IsSymm ↔
      (Fr * Frᵀ) * Dr + Dr * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ := by
  rw [Matrix.IsSymm, ← sub_eq_zero,
    show ((Ydotr - Dr * Fr) * Frᵀ)ᵀ - (Ydotr - Dr * Fr) * Frᵀ =
      -(((Ydotr - Dr * Fr) * Frᵀ) - ((Ydotr - Dr * Fr) * Frᵀ)ᵀ) by abel,
    neg_eq_zero, lyapunov_lhs_sub_transpose_eq Ydotr Fr hDr, sub_eq_zero, eq_comm]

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

end FrobeniusHelpers

/-! ### Unregularized Conservative KKT Conditions and Variational Equivalence -/

section ConservativeKKTAndLyapunov

variable {r s : Type*} [Fintype r] [Fintype s]

/-- Lagrangian `L(D_r, Λ) = (1/2) ‖Ẏ_r - D_r F_r‖_F^2 + tr(Λᵀ (D_r + D_rᵀ))` for conservative
skew-symmetric operator inference. -/
def conservativeLagrangian (Ydotr Fr : Matrix r s ℝ) (Dr Lambda : Matrix r r ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr + ⟪Lambda, Dr + Drᵀ⟫_ℝ

/-- Definitional expansion of `Papers.«arxiv-2401.12138».conservativeLagrangian`. -/
theorem conservativeLagrangian_def (Ydotr Fr : Matrix r s ℝ) (Dr Lambda : Matrix r r ℝ) :
    conservativeLagrangian Ydotr Fr Dr Lambda =
      (1 / 2 : ℝ) * frobFitObj Ydotr Fr Dr + ⟪Lambda, Dr + Drᵀ⟫_ℝ := by rfl

/-- Exact Frobenius gradient of `Dr ↦ conservativeLagrangian Ydotr Fr Dr Lambda`:
`-(Ẏ_r - D_r F_r) F_rᵀ + (Λ + Λᵀ)`. -/
theorem hasGradientAt_conservativeLagrangian (Ydotr Fr : Matrix r s ℝ) (Dr Lambda : Matrix r r ℝ) :
    HasGradientAt (fun X ↦ conservativeLagrangian Ydotr Fr X Lambda)
      (-((Ydotr - Dr * Fr) * Frᵀ) + (Lambda + Lambdaᵀ)) Dr := by
  have hf : HasGradientAt (fun X ↦ (1 / 2 : ℝ) * frobFitObj Ydotr Fr X)
      (-((Ydotr - Dr * Fr) * Frᵀ)) Dr := by
    have h1 : (1 / 2 : ℝ) • ((-2 : ℝ) • ((Ydotr - Dr * Fr) * Frᵀ)) =
        -((Ydotr - Dr * Fr) * Frᵀ) := by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]; ring
    simpa only [h1] using
      hasGradientAt_matrix_const_mul (1 / 2 : ℝ) (hasGradientAt_frobFitObj Ydotr Fr Dr)
  exact hasGradientAt_add hf (hasGradientAt_frobenius_inner_add_transpose Lambda Dr)

/-- Zero-gradient stationarity condition `(Ẏ_r - D_r F_r) F_rᵀ = Λ + Λᵀ` for
`conservativeLagrangian`. -/
theorem hasGradientAt_conservativeLagrangian_zero_iff (Ydotr Fr : Matrix r s ℝ)
    (Dr Lambda : Matrix r r ℝ) :
    HasGradientAt (fun X ↦ conservativeLagrangian Ydotr Fr X Lambda) 0 Dr ↔
      (Ydotr - Dr * Fr) * Frᵀ = Lambda + Lambdaᵀ := by
  have hg := hasGradientAt_conservativeLagrangian Ydotr Fr Dr Lambda
  constructor
  · intro h0
    have heq := hg.unique h0
    ext i j
    have hij := congrFun (congrFun heq i) j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
    linarith
  · intro heq
    have h0 : -((Ydotr - Dr * Fr) * Frᵀ) + (Lambda + Lambdaᵀ) = 0 := by rw [heq, neg_add_cancel]
    rwa [← h0]

/-- KKT optimality system for conservative operator inference: residual-multiplier stationarity
`(Ẏ_r - D_r F_r) F_rᵀ = Λ + Λᵀ` and skew-symmetry `D_rᵀ = -D_r`. -/
def IsConservativeKKT (Ydotr Fr : Matrix r s ℝ) (Dr Lambda : Matrix r r ℝ) : Prop :=
  (Ydotr - Dr * Fr) * Frᵀ = Lambda + Lambdaᵀ ∧ Drᵀ = -Dr

/-- Definitional expansion of `Papers.«arxiv-2401.12138».IsConservativeKKT`. -/
theorem isConservativeKKT_def (Ydotr Fr : Matrix r s ℝ) (Dr Lambda : Matrix r r ℝ) :
    IsConservativeKKT Ydotr Fr Dr Lambda ↔
      (Ydotr - Dr * Fr) * Frᵀ = Lambda + Lambdaᵀ ∧ Drᵀ = -Dr := Iff.rfl

@[simp, grind =] theorem isConservativeKKT_iff {Ydotr Fr : Matrix r s ℝ}
    {Dr Lambda : Matrix r r ℝ} :
    IsConservativeKKT Ydotr Fr Dr Lambda ↔
      (Ydotr - Dr * Fr) * Frᵀ = Lambda + Lambdaᵀ ∧ Drᵀ = -Dr := Iff.rfl

/-- `IsConservativeKKT` is equivalent to stationarity of `conservativeLagrangian` plus
skew-symmetry of `Dr`. -/
theorem isConservativeKKT_iff_hasGradientAt {Ydotr Fr : Matrix r s ℝ}
    {Dr Lambda : Matrix r r ℝ} :
    IsConservativeKKT Ydotr Fr Dr Lambda ↔
      HasGradientAt (fun X ↦ conservativeLagrangian Ydotr Fr X Lambda) 0 Dr ∧ Drᵀ = -Dr := by
  rw [isConservativeKKT_iff, hasGradientAt_conservativeLagrangian_zero_iff]

/-- Eliminating `Λ` from `IsConservativeKKT` yields the continuous Lyapunov equation
`(F_r F_rᵀ) D_r + D_r (F_r F_rᵀ) = Ẏ_r F_rᵀ - F_r Ẏ_rᵀ`. -/
theorem lyapunov_of_isConservativeKKT {Ydotr Fr : Matrix r s ℝ} {Dr Lambda : Matrix r r ℝ}
    (hkkt : IsConservativeKKT Ydotr Fr Dr Lambda) :
    (Fr * Frᵀ) * Dr + Dr * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ := by
  rw [isConservativeKKT_iff] at hkkt
  refine (isSymm_residual_iff_lyapunov Ydotr Fr hkkt.2).mp ?_
  rw [Matrix.IsSymm, hkkt.1, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

/-- Existence of a KKT multiplier `Λ` for `Dr` is equivalent to skew-symmetry of `Dr` plus
the continuous Lyapunov equation `(F_r F_rᵀ) D_r + D_r (F_r F_rᵀ) = Ẏ_r F_rᵀ - F_r Ẏ_rᵀ`. -/
theorem exists_isConservativeKKT_iff_lyapunov (Ydotr Fr : Matrix r s ℝ) (Dr : Matrix r r ℝ) :
    (∃ Lambda : Matrix r r ℝ, IsConservativeKKT Ydotr Fr Dr Lambda) ↔
      Drᵀ = -Dr ∧ (Fr * Frᵀ) * Dr + Dr * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ := by
  constructor
  · rintro ⟨Lambda, hkkt⟩
    exact ⟨(isConservativeKKT_iff.mp hkkt).2, lyapunov_of_isConservativeKKT hkkt⟩
  · rintro ⟨hDr, hlyap⟩
    have hsym := (isSymm_residual_iff_lyapunov Ydotr Fr hDr).mpr hlyap
    refine ⟨(1 / 2 : ℝ) • ((Ydotr - Dr * Fr) * Frᵀ), ?_, hDr⟩
    rw [Matrix.transpose_smul, hsym.eq, ← two_smul ℝ _, smul_smul]; norm_num

/-- **Pythagorean optimality identity for `frobFitObj` over skew-symmetric matrices**. -/
theorem frobFitObj_skew_pythagorean {Ydotr Fr : Matrix r s ℝ} {Dr X : Matrix r r ℝ}
    (hDr : Drᵀ = -Dr) (hlyap : (Fr * Frᵀ) * Dr + Dr * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ)
    (hX : Xᵀ = -X) :
    frobFitObj Ydotr Fr X = frobFitObj Ydotr Fr Dr + ‖(X - Dr) * Fr‖ ^ 2 := by
  have hsym := (isSymm_residual_iff_lyapunov Ydotr Fr hDr).mpr hlyap
  have hHskew : (X - Dr)ᵀ = -(X - Dr) := by rw [Matrix.transpose_sub, hX, hDr]; abel
  have horth : ⟪(Ydotr - Dr * Fr) * Frᵀ, X - Dr⟫_ℝ = 0 :=
    frobenius_inner_eq_zero_of_isSymm_of_skewSymm hsym.eq hHskew
  calc frobFitObj Ydotr Fr X
      = frobFitObj Ydotr Fr (Dr + (X - Dr)) := by rw [add_sub_cancel]
    _ = frobFitObj Ydotr Fr Dr + ‖(X - Dr) * Fr‖ ^ 2 := by
        rw [frobFitObj_add_expand, horth, mul_zero, sub_zero]

/-- **Variational optimality equivalence for conservative *GP-OpInf***: skew-symmetric `Dr`
minimizes `frobFitObj Ydotr Fr` over skew-symmetric matrices iff it solves the continuous Lyapunov
equation `(F_r F_rᵀ) D_r + D_r (F_r F_rᵀ) = Ẏ_r F_rᵀ - F_r Ẏ_rᵀ`. -/
theorem isSkewSymmMinimizer_iff_lyapunov (Ydotr Fr : Matrix r s ℝ) (Dr : Matrix r r ℝ) :
    IsSkewSymmMinimizer Ydotr Fr Dr ↔
      Drᵀ = -Dr ∧ (Fr * Frᵀ) * Dr + Dr * (Fr * Frᵀ) = Ydotr * Frᵀ - Fr * Ydotrᵀ := by
  rw [isSkewSymmMinimizer_iff_frobFitObj]
  constructor
  · rintro ⟨hDr, hmin⟩
    refine ⟨hDr, (isSymm_residual_iff_lyapunov Ydotr Fr hDr).mp ?_⟩
    let R : Matrix r r ℝ := (Ydotr - Dr * Fr) * Frᵀ
    let H : Matrix r r ℝ := R - Rᵀ
    have hHskew : Hᵀ = -H := by
      simp only [H, Matrix.transpose_sub, Matrix.transpose_transpose]; abel
    have hquad : ∀ t : ℝ, 0 ≤ -2 * t * ⟪R, H⟫_ℝ + t ^ 2 * ‖H * Fr‖ ^ 2 := fun t ↦ by
      have hskew_t : (Dr + t • H)ᵀ = -(Dr + t • H) := by
        rw [Matrix.transpose_add, Matrix.transpose_smul, hDr, hHskew, smul_neg]; abel
      have hle := hmin (Dr + t • H) hskew_t
      have hexp := frobFitObj_add_expand Ydotr Fr Dr (t • H)
      rw [Matrix.smul_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        frobenius_real_inner_smul_right] at hexp
      linarith
    exact (eq_transpose_of_inner_skew_eq_zero (zero_le_quadratic_sub_linear_imp_eq_zero hquad)).symm
  · rintro ⟨hDr, hlyap⟩
    refine ⟨hDr, fun X hX ↦ ?_⟩
    rw [frobFitObj_skew_pythagorean hDr hlyap hX]
    exact le_add_of_nonneg_right (sq_nonneg _)

end ConservativeKKTAndLyapunov

end Papers.arxiv_2401_12138
