module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenli Wang, Duo Liu, Gangrong Qu, "Greedy
   randomized block Kaczmarz method for matrix equation AXB=C and its applications in color
   image restoration", arXiv:2408.05444v2, https://arxiv.org/abs/2408.05444. Original paper
   copyright (c) 2024-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05444.MatrixPreliminaries

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Single-Step Block Kaczmarz Descent, Trajectory Expectations, and Lemma 2.2

This module formalizes the single-step algebraic invariants, Fejér error contraction, finite-horizon
expectation calculus, and ME-RBK convergence theorem (Lemma 2.2) of `arXiv:2408.05444v2`:
- Single-step orthogonal-complement invariant `X' - A⁺ A X' B B⁺ = X - A⁺ A X B B⁺` and subspace
  preservation `vec(X) ∈ R(B ⊗ Aᵀ) → vec(X') ∈ R(B ⊗ Aᵀ)`.
- Single-step Fejér inequality (eqs. (3.5)–(3.7)):
  `‖X' - X_sol‖_F² ≤ ‖X - X_sol‖_F² - ((2 α - α² ‖B‖₂²) / ‖A_{i,:}‖₂²) * ‖R_{i,:}‖₂²`.
- Monotonicity, non-negativity, constant evaluation, and the one-step tower property for
  `kaczmarzExpectation` along `kaczmarzTrajPMF`.
- **Lemma 2.2** (Xing et al., eq. (2.3)): expected exponential convergence of the ME-RBK method.

## Main declarations

* `Papers.«arxiv-2408.05444».rowBlockStep_sub_pinv_invariant`,
  `Papers.«arxiv-2408.05444».vec_mem_range_kronecker_transpose_iff`,
  `Papers.«arxiv-2408.05444».rowBlockStep_vec_mem_range_kronecker`,
  `Papers.«arxiv-2408.05444».norm_rowBlockStep_sub_sq_le`: single-step invariants and Fejér
  contraction (eq. (3.7)).
* `Papers.«arxiv-2408.05444».kaczmarzExpectation_succ_tower`,
  `Papers.«arxiv-2408.05444».lemma_2_2_merbk_convergence`: tower property and Lemma 2.2 (eq. (2.3)).

## Source correspondence

Corresponds to `Greedy_randomized_block_Kaczmarz.tex`,
Section 2 (Lemma 2.2, eq. (2.3)) and Section 3 (eqs. (3.4)–(3.7)).
-/

public section

namespace Papers.arxiv_2408_05444

open scoped Matrix Matrix.Norms.Frobenius Kronecker InnerProductSpace

noncomputable section

section SingleStepInvariants

private lemma ofLp_toEuclideanLin {r s : Type*} [Fintype s] [DecidableEq s]
    (M : Matrix r s ℝ) (x : EuclideanSpace ℝ s) :
    (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := rfl

private lemma toEuclideanLin_apply {r s : Type*} [Fintype s] [DecidableEq s]
    (M : Matrix r s ℝ) (x : EuclideanSpace ℝ s) (i : r) :
    (M.toEuclideanLin x) i = (M *ᵥ x.ofLp) i := rfl

private lemma frobenius_norm_sq_eq_sum_sq {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) :
    ‖M‖ ^ 2 = ∑ i : r, ∑ j : s, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

variable {m p q n : Type*}

private lemma pinv_mul_self_mul_vecMulVec_row [Fintype m] [Fintype p]
    (A : Matrix m p ℝ) (i : m) (v : n → ℝ) :
    A.pinv * A * Matrix.vecMulVec (A i) v = Matrix.vecMulVec (A i) v := by
  have hherm : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa using (Matrix.isHermitian_pinv_mul A).eq
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hrow : ∑ c : p, (A.pinv * A) a c * A i c = A i a := by
    have hmul : (A * A.pinv * A) i a = A i a := by rw [Matrix.mul_pinv_mul_self]
    rw [Matrix.mul_assoc] at hmul
    have hmul' : ∑ c : p, A i c * (A.pinv * A) c a = A i a := by
      simpa [Matrix.mul_apply] using hmul
    rw [← hmul']
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : (A.pinv * A) a c = (A.pinv * A) c a := by
      simpa [Matrix.transpose_apply] using (congrFun (congrFun hherm a) c).symm
    rw [hc, mul_comm]
  calc
    ∑ c : p, (A.pinv * A) a c * (A i c * v b)
        = (∑ c : p, (A.pinv * A) a c * A i c) * v b := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
    _ = A i a * v b := by rw [hrow]

/-- Single-step orthogonal-complement invariant (eq. (3.1) single step):
`(rowBlockStep A B C α i X) - A⁺ A (rowBlockStep A B C α i X) B B⁺ = X - A⁺ A X B B⁺`. -/
theorem rowBlockStep_sub_pinv_invariant [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ)
    (α : ℝ) (i : m) (X : Matrix p q ℝ) :
    rowBlockStep A B C α i X - A.pinv * A * rowBlockStep A B C α i X * B * B.pinv =
      X - A.pinv * A * X * B * B.pinv := by
  rw [rowBlockStep_def]
  set Δ := (α / rowNormSq A i) • (Matrix.vecMulVec (A i) ((C - A * X * B) i) * Bᵀ)
  have hΔ : A.pinv * A * Δ * B * B.pinv = Δ := by
    simp only [Δ, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      A.pinv * A * (Matrix.vecMulVec (A i) ((C - A * X * B) i) * Bᵀ) * B * B.pinv
          = (A.pinv * A * Matrix.vecMulVec (A i) ((C - A * X * B) i)) * (Bᵀ * B * B.pinv) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.vecMulVec (A i) ((C - A * X * B) i) * Bᵀ := by
            rw [pinv_mul_self_mul_vecMulVec_row]
            have hB : Bᵀ * B * B.pinv = Bᵀ := by
              have hherm : (B * B.pinv)ᵀ = B * B.pinv := by
                simpa using (Matrix.isHermitian_mul_pinv B).eq
              calc
                Bᵀ * B * B.pinv = Bᵀ * (B * B.pinv) := by simp only [Matrix.mul_assoc]
                _ = Bᵀ * (B * B.pinv)ᵀ := by rw [hherm]
                _ = (B * B.pinv * B)ᵀ := by rw [← Matrix.transpose_mul]
                _ = Bᵀ := by rw [Matrix.mul_pinv_mul_self]
            rw [hB]
  have hlin : A.pinv * A * (X + Δ) * B * B.pinv =
      A.pinv * A * X * B * B.pinv + A.pinv * A * Δ * B * B.pinv := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  rw [hlin, hΔ]
  abel

/-- Range characterization: `X.vec ∈ range (B ⊗ₖ Aᵀ).toEuclideanLin` iff
`A⁺ A X B B⁺ = X` (Section 4, lines 895–919). -/
theorem vec_mem_range_kronecker_transpose_iff [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (X : Matrix p q ℝ) :
    WithLp.toLp 2 X.vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin ↔
      A.pinv * A * X * B * B.pinv = X := by
  constructor
  · rintro ⟨w, hw⟩
    let Z : Matrix m n ℝ := Matrix.of fun i j ↦ w.ofLp (j, i)
    have hZvec : Z.vec = w.ofLp := rfl
    have hX : X = Aᵀ * Z * Bᵀ := by
      apply Matrix.vec_inj.mp
      have hw' : (B ⊗ₖ Aᵀ) *ᵥ Z.vec = X.vec := by
        rw [hZvec]
        have h1 := congrArg WithLp.ofLp hw
        simpa [ofLp_toEuclideanLin] using h1
      rw [← hw']
      simpa [Matrix.transpose_transpose] using Matrix.kronecker_mulVec_vec (R := ℝ) Aᵀ Z B
    have hA : A.pinv * A * Aᵀ = Aᵀ := by
      have hherm : (A.pinv * A)ᵀ = A.pinv * A := by
        simpa using (Matrix.isHermitian_pinv_mul A).eq
      calc
        A.pinv * A * Aᵀ = (A.pinv * A)ᵀ * Aᵀ := by rw [hherm]
        _ = (A * (A.pinv * A))ᵀ := by rw [← Matrix.transpose_mul]
        _ = (A * A.pinv * A)ᵀ := by simp only [Matrix.mul_assoc]
        _ = Aᵀ := by rw [Matrix.mul_pinv_mul_self]
    have hB : Bᵀ * B * B.pinv = Bᵀ := by
      have hherm : (B * B.pinv)ᵀ = B * B.pinv := by
        simpa using (Matrix.isHermitian_mul_pinv B).eq
      calc
        Bᵀ * B * B.pinv = Bᵀ * (B * B.pinv) := by simp only [Matrix.mul_assoc]
        _ = Bᵀ * (B * B.pinv)ᵀ := by rw [hherm]
        _ = (B * B.pinv * B)ᵀ := by rw [← Matrix.transpose_mul]
        _ = Bᵀ := by rw [Matrix.mul_pinv_mul_self]
    rw [hX]
    calc
      A.pinv * A * (Aᵀ * Z * Bᵀ) * B * B.pinv
          = (A.pinv * A * Aᵀ) * Z * (Bᵀ * B * B.pinv) := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * Z * Bᵀ := by rw [hA, hB]
  · intro hproj
    have hA : A.pinv * A = Aᵀ * A.pinvᵀ := by
      have hherm : (A.pinv * A)ᵀ = A.pinv * A := by
        simpa using (Matrix.isHermitian_pinv_mul A).eq
      calc
        A.pinv * A = (A.pinv * A)ᵀ := hherm.symm
        _ = Aᵀ * A.pinvᵀ := Matrix.transpose_mul _ _
    have hB : B * B.pinv = B.pinvᵀ * Bᵀ := by
      have hherm : (B * B.pinv)ᵀ = B * B.pinv := by
        simpa using (Matrix.isHermitian_mul_pinv B).eq
      calc
        B * B.pinv = (B * B.pinv)ᵀ := hherm.symm
        _ = B.pinvᵀ * Bᵀ := Matrix.transpose_mul _ _
    let Z : Matrix m n ℝ := A.pinvᵀ * X * B.pinvᵀ
    refine ⟨WithLp.toLp 2 Z.vec, ?_⟩
    ext ji
    rw [ofLp_toEuclideanLin]
    have hvec : (B ⊗ₖ Aᵀ) *ᵥ Z.vec = (Aᵀ * Z * Bᵀ).vec := by
      simpa [Matrix.transpose_transpose] using Matrix.kronecker_mulVec_vec (R := ℝ) Aᵀ Z B
    rw [hvec]
    congr 1
    calc
      Aᵀ * Z * Bᵀ = (Aᵀ * A.pinvᵀ) * X * (B.pinvᵀ * Bᵀ) := by
            simp only [Z, Matrix.mul_assoc]
      _ = A.pinv * A * X * B * B.pinv := by
            rw [← hA, ← hB]
            simp only [Matrix.mul_assoc]
      _ = X := hproj

/-- `leastNormSol A B C` satisfies `(leastNormSol A B C).vec ∈ range (B ⊗ₖ Aᵀ).toEuclideanLin`
(eq. on line 901). -/
theorem leastNormSol_vec_mem_range_kronecker [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) :
    WithLp.toLp 2 (leastNormSol A B C).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin :=
  (vec_mem_range_kronecker_transpose_iff A B _).mpr (pinv_mul_self_mul_leastNormSol_mul A B C)

/-- Column-and-row range hypothesis from Lemma 2.2 implies
`X.vec ∈ range (B ⊗ₖ Aᵀ).toEuclideanLin`. -/
theorem vec_mem_range_kronecker_of_col_row_range [Fintype m] [Finite p] [Finite q] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (X : Matrix p q ℝ)
    (hcol : ∀ j : q, WithLp.toLp 2 (fun r : p ↦ X r j) ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hrow : ∀ r : p, WithLp.toLp 2 (X r) ∈ LinearMap.range B.toEuclideanLin) :
    WithLp.toLp 2 X.vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
  classical
  cases nonempty_fintype p
  cases nonempty_fintype q
  rw [vec_mem_range_kronecker_transpose_iff]
  have hAX : A.pinv * A * X = X := by
    ext r j
    obtain ⟨u, hu⟩ := hcol j
    have hu' : Aᵀ *ᵥ u.ofLp = fun r' ↦ X r' j := by
      have h1 := congrArg WithLp.ofLp hu
      simpa [ofLp_toEuclideanLin] using h1
    have hA : A.pinv * A * Aᵀ = Aᵀ := by
      have hherm : (A.pinv * A)ᵀ = A.pinv * A := by
        simpa using (Matrix.isHermitian_pinv_mul A).eq
      calc
        A.pinv * A * Aᵀ = (A.pinv * A)ᵀ * Aᵀ := by rw [hherm]
        _ = (A * (A.pinv * A))ᵀ := by rw [← Matrix.transpose_mul]
        _ = (A * A.pinv * A)ᵀ := by simp only [Matrix.mul_assoc]
        _ = Aᵀ := by rw [Matrix.mul_pinv_mul_self]
    have h1 := congrFun (congrArg (Matrix.mulVec (A.pinv * A)) hu') r
    rw [Matrix.mulVec_mulVec, hA, hu'] at h1
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1.symm
  have hXB : X * B * B.pinv = X := by
    ext r j
    obtain ⟨v, hv⟩ := hrow r
    have hv' : B *ᵥ v.ofLp = X r := by
      have h1 := congrArg WithLp.ofLp hv
      simpa [ofLp_toEuclideanLin] using h1
    have hB : B * B.pinv * B = B := Matrix.mul_pinv_mul_self B
    have h1 := congrFun (congrArg (Matrix.mulVec (B * B.pinv)) hv') j
    rw [Matrix.mulVec_mulVec, hB, hv'] at h1
    have hherm : (B * B.pinv)ᵀ = B * B.pinv := by
      simpa using (Matrix.isHermitian_mul_pinv B).eq
    have h1' : ∑ y : q, (B * B.pinv) j y * X r y = X r j := by
      simpa [Matrix.mulVec, dotProduct] using h1.symm
    calc
      (X * B * B.pinv) r j
          = ∑ x : n, (∑ y : q, X r y * B y x) * B.pinv x j := by simp [Matrix.mul_apply]
      _ = ∑ y : q, X r y * ∑ x : n, B y x * B.pinv x j := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ y : q, (B * B.pinv) j y * X r y := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hy : (B * B.pinv) y j = (B * B.pinv) j y := by
              simpa [Matrix.transpose_apply] using (congrFun (congrFun hherm y) j).symm
            rw [← Matrix.mul_apply, hy, mul_comm]
      _ = X r j := h1'
  calc
    A.pinv * A * X * B * B.pinv = (A.pinv * A * X) * B * B.pinv := rfl
    _ = X * B * B.pinv := by rw [hAX]
    _ = X := hXB

/-- Preservation of `range (B ⊗ₖ Aᵀ).toEuclideanLin` under `rowBlockStep` (line 919). -/
theorem rowBlockStep_vec_mem_range_kronecker [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ) (α : ℝ) (i : m)
    {X : Matrix p q ℝ}
    (hX : WithLp.toLp 2 X.vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin) :
    WithLp.toLp 2 (rowBlockStep A B C α i X).vec ∈
      LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
  rw [vec_mem_range_kronecker_transpose_iff] at hX ⊢
  have hinv := rowBlockStep_sub_pinv_invariant A B C α i X
  rw [hX, sub_self, sub_eq_zero] at hinv
  exact hinv.symm

private lemma norm_rowBlockStep_diff_sq_le [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (R : Matrix m n ℝ) (α : ℝ) {i : m} (hAi : A i ≠ 0) :
    ‖(α / rowNormSq A i) • (Matrix.vecMulVec (A i) (R i) * Bᵀ)‖ ^ 2 ≤
      (α ^ 2 * B.spectralNorm ^ 2 / rowNormSq A i) * rowNormSq R i := by
  have hAi_pos : 0 < rowNormSq A i := (rowNormSq_pos_iff A i).mpr hAi
  have hAi_ne : rowNormSq A i ≠ 0 := ne_of_gt hAi_pos
  have houter_sq : ‖Matrix.vecMulVec (A i) (R i) * Bᵀ‖ ^ 2 =
      rowNormSq A i * ‖B.toEuclideanLin (WithLp.toLp 2 (R i))‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq, rowNormSq_def]
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
      toEuclideanLin_apply, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    have hfactor : ∀ (a : p) (d : q),
        (∑ x : n, A i a * R i x * B d x) ^ 2 = (A i a) ^ 2 * (∑ x : n, B d x * R i x) ^ 2 := by
      intro a d
      have h1 : (∑ x : n, A i a * R i x * B d x) = A i a * ∑ x : n, B d x * R i x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h1, mul_pow]
    simp_rw [hfactor]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
  have hB_bound : ‖B.toEuclideanLin (WithLp.toLp 2 (R i))‖ ^ 2 ≤
      B.spectralNorm ^ 2 * rowNormSq R i := by
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm B (WithLp.toLp 2 (R i))
    have h2 : ‖WithLp.toLp 2 (R i)‖ ^ 2 = rowNormSq R i := by
      simp [EuclideanSpace.norm_sq_eq, rowNormSq_def]
    rw [← h2]
    nlinarith [norm_nonneg (B.toEuclideanLin (WithLp.toLp 2 (R i))),
      Matrix.spectralNorm_nonneg B, norm_nonneg (WithLp.toLp 2 (R i))]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, houter_sq]
  calc
    (α / rowNormSq A i) ^ 2 * (rowNormSq A i * ‖B.toEuclideanLin (WithLp.toLp 2 (R i))‖ ^ 2)
        = (α ^ 2 / rowNormSq A i) * ‖B.toEuclideanLin (WithLp.toLp 2 (R i))‖ ^ 2 := by
          field_simp [hAi_ne]
    _ ≤ (α ^ 2 / rowNormSq A i) * (B.spectralNorm ^ 2 * rowNormSq R i) := by
          exact mul_le_mul_of_nonneg_left hB_bound
            (div_nonneg (sq_nonneg α) (le_of_lt hAi_pos))
    _ = (α ^ 2 * B.spectralNorm ^ 2 / rowNormSq A i) * rowNormSq R i := by ring

private lemma inner_rowBlockStep_diff_eq_neg_rowNormSq [Fintype p] [Fintype q] [Fintype n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ}
    {C : Matrix m n ℝ} {X_sol : Matrix p q ℝ} (hsol : A * X_sol * B = C)
    (X : Matrix p q ℝ) (i : m) :
    ⟪Matrix.vecMulVec (A i) ((C - A * X * B) i) * Bᵀ, X - X_sol⟫_ℝ =
      -rowNormSq (C - A * X * B) i := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, rowNormSq_def]
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
  have hres : ∀ b : n,
      (∑ a : p, ∑ d : q, A i a * (X - X_sol) a d * B d b) = -(C - A * X * B) i b := by
    intro b
    have hdiff : A * (X - X_sol) * B = -(C - A * X * B) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hsol]
      abel
    have hent := congrArg (fun M : Matrix m n ℝ ↦ M i b) hdiff
    conv_lhs at hent =>
      simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul, Matrix.mul_assoc]
    conv_rhs at hent =>
      simp only [Matrix.neg_apply, Matrix.sub_apply]
    simp only [Matrix.sub_apply]
    rw [Finset.sum_comm]
    exact hent
  calc
    ∑ a : p, ∑ d : q, (∑ b : n, A i a * (C - A * X * B) i b * B d b) * (X - X_sol) a d
        = ∑ a : p, ∑ b : n, (C - A * X * B) i b *
            (∑ d : q, A i a * (X - X_sol) a d * B d b) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by ring
    _ = ∑ b : n, (C - A * X * B) i b *
            (∑ a : p, ∑ d : q, A i a * (X - X_sol) a d * B d b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ b : n, (C - A * X * B) i b * (-(C - A * X * B) i b) := by
          simp_rw [hres]
    _ = -∑ b : n, ((C - A * X * B) i b) ^ 2 := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Single-step Fejér error bound (eq. (3.7))**: for any solution `X_sol` of `A * X * B = C`
and any row `i` with `A i ≠ 0`, `‖rowBlockStep A B C α i X - X_sol‖_F²` is bounded above by
`‖X - X_sol‖_F² - ((2 α - α² ‖B‖₂²) / ‖A_{i,:}‖₂²) * ‖R_{i,:}‖₂²`. -/
theorem norm_rowBlockStep_sub_sq_le [Fintype p] [Fintype q] [Fintype n] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ}
    {C : Matrix m n ℝ} {X_sol : Matrix p q ℝ} (hsol : A * X_sol * B = C)
    (α : ℝ) {i : m} (hAi : A i ≠ 0) (X : Matrix p q ℝ) :
    ‖rowBlockStep A B C α i X - X_sol‖ ^ 2 ≤
      ‖X - X_sol‖ ^ 2 -
        ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / rowNormSq A i) *
          rowNormSq (C - A * X * B) i := by
  have hAi_pos : 0 < rowNormSq A i := (rowNormSq_pos_iff A i).mpr hAi
  have hAi_ne : rowNormSq A i ≠ 0 := ne_of_gt hAi_pos
  rw [rowBlockStep_def]
  set Δ := (α / rowNormSq A i) • (Matrix.vecMulVec (A i) ((C - A * X * B) i) * Bᵀ)
  have hsplit : X + Δ - X_sol = (X - X_sol) + Δ := by abel
  rw [hsplit, norm_add_sq_real]
  have hinner : ⟪X - X_sol, Δ⟫_ℝ = -(α / rowNormSq A i) * rowNormSq (C - A * X * B) i := by
    rw [real_inner_comm]
    have hsmul : ⟪Δ, X - X_sol⟫_ℝ =
        (α / rowNormSq A i) *
          ⟪Matrix.vecMulVec (A i) ((C - A * X * B) i) * Bᵀ, X - X_sol⟫_ℝ := by
      simp only [Δ, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsmul, inner_rowBlockStep_diff_eq_neg_rowNormSq hsol]
    ring
  have hnormΔ := norm_rowBlockStep_diff_sq_le A B (C - A * X * B) α hAi
  rw [hinner]
  have halg :
      ‖X - X_sol‖ ^ 2 + 2 * (-(α / rowNormSq A i) * rowNormSq (C - A * X * B) i) +
          (α ^ 2 * B.spectralNorm ^ 2 / rowNormSq A i) * rowNormSq (C - A * X * B) i =
        ‖X - X_sol‖ ^ 2 -
          ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / rowNormSq A i) *
            rowNormSq (C - A * X * B) i := by
    field_simp [hAi_ne]
    ring
  linarith

end SingleStepInvariants

section TowerAndMERBK

variable {m p q n : Type*}

/-- Monotonicity of finite-horizon expectation `kaczmarzExpectation`. -/
theorem kaczmarzExpectation_mono [Fintype m] {k : ℕ} (μ : PMF (Fin k → m))
    {f g : (Fin k → m) → ℝ} (hfg : ∀ ω : Fin k → m, f ω ≤ g ω) :
    kaczmarzExpectation μ f ≤ kaczmarzExpectation μ g := by
  rw [kaczmarzExpectation_def, kaczmarzExpectation_def]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hfg ω) ENNReal.toReal_nonneg

/-- Non-negativity of `kaczmarzExpectation` for non-negative integrands. -/
theorem kaczmarzExpectation_nonneg [Fintype m] {k : ℕ} (μ : PMF (Fin k → m))
    {f : (Fin k → m) → ℝ} (hf : ∀ ω : Fin k → m, 0 ≤ f ω) :
    0 ≤ kaczmarzExpectation μ f := by
  rw [kaczmarzExpectation_def]
  exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf ω)

/-- Expectation of a constant `c` equals `c`. -/
theorem kaczmarzExpectation_const [Fintype m] {k : ℕ} (μ : PMF (Fin k → m)) (c : ℝ) :
    kaczmarzExpectation μ (fun _ ↦ c) = c := by
  rw [kaczmarzExpectation_def, ← Finset.sum_mul]
  have hsum : ∑ ω : Fin k → m, (μ ω).toReal = 1 := by
    have h1 := PMF.tsum_coe μ
    rw [tsum_fintype] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_sum (fun ω _ ↦ PMF.apply_ne_top μ ω), ENNReal.toReal_one] at h2
    exact h2
  rw [hsum, one_mul]

/-- Base case `k = 0` for `kaczmarzExpectation` along `kaczmarzTrajPMF`. -/
theorem kaczmarzExpectation_zero [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ)
    (α : ℝ) (X₀ : Matrix p q ℝ) (stepPMF : Matrix p q ℝ → PMF m)
    (g : (Fin 0 → m) → ℝ) :
    kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ stepPMF 0) g = g Fin.elim0 := by
  rw [kaczmarzExpectation_def]
  simp only [kaczmarzTrajPMF_zero]
  rw [Finset.sum_eq_single Fin.elim0]
  · simp
  · intro ω _ hne
    exact absurd (Subsingleton.elim ω Fin.elim0) hne
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Tower property** of finite-horizon expectations along `kaczmarzTrajPMF`:
`E_{k+1}[g] = E_k[ ω ↦ ∑ i, stepPMF(X_k(ω))(i) * g(Fin.snoc ω i) ]`. -/
theorem kaczmarzExpectation_succ_tower [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix q n ℝ) (C : Matrix m n ℝ)
    (α : ℝ) (X₀ : Matrix p q ℝ) (stepPMF : Matrix p q ℝ → PMF m) (k : ℕ)
    (g : (Fin (k + 1) → m) → ℝ) :
    kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ stepPMF (k + 1)) g =
      kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ stepPMF k) fun ω ↦
        ∑ i : m, (stepPMF (kaczmarzTrajApply A B C α X₀ ω) i).toReal * g (Fin.snoc ω i) := by
  rw [kaczmarzExpectation_def, kaczmarzExpectation_def]
  simp only [kaczmarzTrajPMF_succ]
  have hprob : ∀ η : Fin (k + 1) → m,
      ((kaczmarzTrajPMF A B C α X₀ stepPMF k).bind
        (fun ω ↦ (stepPMF (kaczmarzTrajApply A B C α X₀ ω)).map fun i ↦ Fin.snoc ω i) η).toReal =
      (kaczmarzTrajPMF A B C α X₀ stepPMF k (Fin.init η)).toReal *
        (stepPMF (kaczmarzTrajApply A B C α X₀ (Fin.init η)) (η (Fin.last k))).toReal := by
    intro η
    rw [PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_eq_single (Fin.init η)]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (η (Fin.last k))]
      · split_ifs with h
        · exact ENNReal.toReal_mul
        · exact absurd (Fin.snoc_init_self η).symm h
      · intro i _ hi
        have hne : η ≠ Fin.snoc (Fin.init η) i := by
          intro heq
          apply hi
          have hlast := congrFun heq (Fin.last k)
          simpa using hlast.symm
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro ω _ hω
      have hzero : ((stepPMF (kaczmarzTrajApply A B C α X₀ ω)).map fun i ↦ Fin.snoc ω i) η = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : η ≠ Fin.snoc ω i := by
          intro heq
          apply hω
          have hinit := congrArg Fin.init heq
          simpa using hinit.symm
        simp [hne]
      simp [hzero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hprob]
  let e : (Fin (k + 1) → m) ≃ (Fin k → m) × m :=
    { toFun := fun η ↦ (Fin.init η, η (Fin.last k))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := Fin.snoc_init_self
      right_inv := fun p ↦ by ext <;> simp }
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, Fin.init_snoc, Fin.snoc_last]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Helper lemma: any non-negative sequence bounded at `k + 1` by `ρ ^ (k + 1) * C` with
`0 ≤ ρ < 1` converges to `0`. -/
theorem tendsto_zero_of_nonneg_le_pow_mul {f : ℕ → ℝ} {ρ C : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf0 : ∀ k : ℕ, 0 ≤ f k) (hf_le : ∀ k : ℕ, f (k + 1) ≤ ρ ^ (k + 1) * C) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ρ ^ k * C) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const C
  have hlim_succ : Filter.Tendsto (fun k : ℕ ↦ f (k + 1)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim.comp (Filter.tendsto_add_atTop_nat 1))
      (fun k ↦ hf0 (k + 1)) hf_le
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hlim_succ

/-- **Lemma 2.2** (Xing et al., eq. (2.3), lines 381–395): when `A * X * B = C` is consistent,
`A` has nonzero rows, `B ≠ 0`, `0 < α < 2 / ‖B‖₂²`, and `X₀` has columns in `R(Aᵀ)` and rows in
`R(B)`, the ME-RBK expected squared Frobenius error satisfies
`E[‖X^k - X_*‖_F²] ≤ ρ^k ‖X⁰ - X_*‖_F²`
with `ρ = 1 - ((2 α - α² ‖B‖₂²) / ‖A‖_F²) * σ_min²(A) σ_min²(B) < 1`, and hence
`lim_{k → ∞} E[‖X^k - X_*‖_F²] = 0`. -/
theorem lemma_2_2_merbk_convergence [Fintype m] [Fintype p] [Fintype q] [Fintype n]
    [Nonempty m] [DecidableEq m] [DecidableEq p] [DecidableEq n]
    {A : Matrix m p ℝ} {B : Matrix q n ℝ} {C : Matrix m n ℝ}
    (hcons : IsConsistent A B C) (hA_rows : ∀ i : m, A i ≠ 0) (hB : B ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hαB : α < 2 / B.spectralNorm ^ 2)
    {X₀ : Matrix p q ℝ}
    (hX₀_col : ∀ j : q, WithLp.toLp 2 (fun r : p ↦ X₀ r j) ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hX₀_row : ∀ r : p, WithLp.toLp 2 (X₀ r) ∈ LinearMap.range B.toEuclideanLin)
    (k : ℕ) :
    let X_star := leastNormSol A B C
    let ρ := 1 - ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
      A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2
    kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ (fun _ ↦ merbkStepPMF A) k)
        (fun ω ↦ ‖kaczmarzTrajApply A B C α X₀ ω - X_star‖ ^ 2) ≤
      ρ ^ k * ‖X₀ - X_star‖ ^ 2 ∧
    ρ < 1 ∧
    Filter.Tendsto
      (fun j : ℕ ↦
        kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ (fun _ ↦ merbkStepPMF A) j)
          (fun ω ↦ ‖kaczmarzTrajApply A B C α X₀ ω - X_star‖ ^ 2))
      Filter.atTop (nhds 0) := by
  intro X_star ρ
  have hA : A ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := ‹Nonempty m›
    apply hA_rows i₀
    rw [h0]
    rfl
  have hA_sq_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA)
  have hB_spec_pos : 0 < B.spectralNorm :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg B)
      (Ne.symm ((Matrix.spectralNorm_eq_zero_iff B).not.mpr hB))
  have hB_spec_sq_pos : 0 < B.spectralNorm ^ 2 := sq_pos_of_pos hB_spec_pos
  have hstep_pos : 0 < 2 * α - α ^ 2 * B.spectralNorm ^ 2 := by
    have hlt : α * B.spectralNorm ^ 2 < 2 := (lt_div_iff₀ hB_spec_sq_pos).mp hαB
    nlinarith
  have hsol : A * X_star * B = C := leastNormSol_mul_eq_of_isConsistent hcons
  have hX₀_mem :
      WithLp.toLp 2 X₀.vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin :=
    vec_mem_range_kronecker_of_col_row_range A B X₀ hX₀_col hX₀_row
  have htraj_mem : ∀ {l : ℕ} (ω : Fin l → m),
      WithLp.toLp 2 (kaczmarzTrajApply A B C α X₀ ω).vec ∈
        LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
    intro l
    induction l with
    | zero =>
      intro ω
      rw [kaczmarzTrajApply_zero]
      exact hX₀_mem
    | succ l ih =>
      intro ω
      rw [← Fin.snoc_init_self ω, kaczmarzTrajApply_snoc]
      exact rowBlockStep_vec_mem_range_kronecker A B C α _ (ih (Fin.init ω))
  have htraj_range : ∀ {l : ℕ} (ω : Fin l → m),
      WithLp.toLp 2 (kaczmarzTrajApply A B C α X₀ ω - X_star).vec ∈
        LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
    intro l ω
    rw [Matrix.vec_sub, WithLp.toLp_sub]
    exact Submodule.sub_mem _ (htraj_mem ω) (leastNormSol_vec_mem_range_kronecker A B C)
  have hone_step : ∀ (X : Matrix p q ℝ),
      WithLp.toLp 2 (X - X_star).vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin →
      ∑ i : m, (merbkStepPMF A i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2 ≤
        ρ * ‖X - X_star‖ ^ 2 := by
    intro X hX
    have hterm : ∀ i : m,
        (merbkStepPMF A i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2 ≤
          (rowNormSq A i / ‖A‖ ^ 2) * ‖X - X_star‖ ^ 2 -
            ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
              rowNormSq (C - A * X * B) i := by
      intro i
      rw [merbkStepPMF_toReal hA i]
      have hAi_pos : 0 < rowNormSq A i := (rowNormSq_pos_iff A i).mpr (hA_rows i)
      have hAi_ne : rowNormSq A i ≠ 0 := ne_of_gt hAi_pos
      have hp_nonneg : 0 ≤ rowNormSq A i / ‖A‖ ^ 2 :=
        div_nonneg (rowNormSq_nonneg A i) (le_of_lt hA_sq_pos)
      have hfejer := norm_rowBlockStep_sub_sq_le hsol α (hA_rows i) X
      calc
        (rowNormSq A i / ‖A‖ ^ 2) * ‖rowBlockStep A B C α i X - X_star‖ ^ 2
            ≤ (rowNormSq A i / ‖A‖ ^ 2) *
                (‖X - X_star‖ ^ 2 -
                  ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / rowNormSq A i) *
                    rowNormSq (C - A * X * B) i) :=
              mul_le_mul_of_nonneg_left hfejer hp_nonneg
        _ = (rowNormSq A i / ‖A‖ ^ 2) * ‖X - X_star‖ ^ 2 -
              ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
                rowNormSq (C - A * X * B) i := by
              field_simp [hAi_ne, ne_of_gt hA_sq_pos]
    have hsum_le :
        ∑ i : m, (merbkStepPMF A i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2 ≤
          ‖X - X_star‖ ^ 2 -
            ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) * ‖C - A * X * B‖ ^ 2 := by
      calc
        ∑ i : m, (merbkStepPMF A i).toReal * ‖rowBlockStep A B C α i X - X_star‖ ^ 2
            ≤ ∑ i : m, ((rowNormSq A i / ‖A‖ ^ 2) * ‖X - X_star‖ ^ 2 -
                ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
                  rowNormSq (C - A * X * B) i) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : m, rowNormSq A i / ‖A‖ ^ 2) * ‖X - X_star‖ ^ 2 -
              ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
                ∑ i : m, rowNormSq (C - A * X * B) i := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = ‖X - X_star‖ ^ 2 -
              ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) * ‖C - A * X * B‖ ^ 2 := by
              rw [← Finset.sum_div, sum_rowNormSq_eq_frobenius_norm_sq,
                div_self (ne_of_gt hA_sq_pos), one_mul, sum_rowNormSq_eq_frobenius_norm_sq]
    have hres_eq : C - A * X * B = -(A * (X - X_star) * B) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hsol]
      abel
    have hres_norm_sq : ‖C - A * X * B‖ ^ 2 = ‖A * (X - X_star) * B‖ ^ 2 := by
      rw [hres_eq, norm_neg]
    obtain ⟨hker_lb, _⟩ := norm_mul_mul_sq_ge_of_mem_range_kronecker hA hB hX
    have hcoeff_nonneg : 0 ≤ (2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2 :=
      div_nonneg (le_of_lt hstep_pos) (le_of_lt hA_sq_pos)
    have hfinal :
        ‖X - X_star‖ ^ 2 -
            ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) * ‖C - A * X * B‖ ^ 2 ≤
          ρ * ‖X - X_star‖ ^ 2 := by
      rw [hres_norm_sq]
      have hmul := mul_le_mul_of_nonneg_left hker_lb hcoeff_nonneg
      dsimp only [ρ]
      nlinarith
    exact hsum_le.trans hfinal
  have hρ_nonneg : 0 ≤ ρ := by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp (hA_rows i₀)
    obtain ⟨c₀, hc₀_row⟩ := Function.ne_iff.mp hB
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc₀_row
    let D : Matrix p q ℝ := Matrix.vecMulVec (A i₀) (Bᵀ j₀)
    have hD_mem : WithLp.toLp 2 D.vec ∈ LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
      rw [vec_mem_range_kronecker_transpose_iff]
      calc
        A.pinv * A * D * B * B.pinv
            = (A.pinv * A * D) * (B * B.pinv) := by simp only [Matrix.mul_assoc]
        _ = D * (B * B.pinv) := by rw [pinv_mul_self_mul_vecMulVec_row]
        _ = D := by
              ext r c
              simp only [D, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
              have hherm : (B * B.pinv)ᵀ = B * B.pinv := by
                simpa using (Matrix.isHermitian_mul_pinv B).eq
              have hBcol : ∑ x : q, B x j₀ * (B * B.pinv) x c = B c j₀ := by
                have hmul'' : ∑ x : q, (B * B.pinv) c x * B x j₀ = B c j₀ := by
                  have h' : (B * B.pinv * B) c j₀ = B c j₀ := by rw [Matrix.mul_pinv_mul_self]
                  simpa [Matrix.mul_apply] using h'
                rw [← hmul'']
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                have hx : (B * B.pinv) x c = (B * B.pinv) c x := by
                  simpa [Matrix.transpose_apply] using (congrFun (congrFun hherm x) c).symm
                rw [hx, mul_comm]
              calc
                ∑ x : q, A i₀ r * B x j₀ * (B * B.pinv) x c
                    = A i₀ r * ∑ x : q, B x j₀ * (B * B.pinv) x c := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun x _ ↦ by ring
                _ = A i₀ r * B c j₀ := by rw [hBcol]
    have hD_ne : D ≠ 0 := by
      intro h0
      have hent := congrArg (fun M : Matrix p q ℝ ↦ M r₀ c₀) h0
      simp only [D, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.zero_apply,
        mul_eq_zero] at hent
      rcases hent with h1' | h2'
      · exact hr₀ h1'
      · exact hj₀ h2'
    have hD_sq_pos : 0 < ‖D‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hD_ne)
    have hX_mem : WithLp.toLp 2 ((X_star + D) - X_star).vec ∈
        LinearMap.range (B ⊗ₖ Aᵀ).toEuclideanLin := by
      have hsub : (X_star + D) - X_star = D := by abel
      rw [hsub]
      exact hD_mem
    have hone := hone_step (X_star + D) hX_mem
    have hsub : (X_star + D) - X_star = D := by abel
    rw [hsub] at hone
    have h0_le : 0 ≤ ∑ i : m, (merbkStepPMF A i).toReal *
        ‖rowBlockStep A B C α i (X_star + D) - X_star‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    nlinarith
  have hbound : ∀ j : ℕ,
      kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ (fun _ ↦ merbkStepPMF A) j)
          (fun ω ↦ ‖kaczmarzTrajApply A B C α X₀ ω - X_star‖ ^ 2) ≤
        ρ ^ j * ‖X₀ - X_star‖ ^ 2 := by
    intro j
    induction j with
    | zero =>
      rw [kaczmarzExpectation_zero, kaczmarzTrajApply_zero, pow_zero, one_mul]
    | succ j ih =>
      rw [kaczmarzExpectation_succ_tower]
      have hstep_exp :
          kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ (fun _ ↦ merbkStepPMF A) j)
            (fun ω ↦ ∑ i : m, (merbkStepPMF A i).toReal *
              ‖kaczmarzTrajApply A B C α X₀ (Fin.snoc ω i) - X_star‖ ^ 2) ≤
          kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ (fun _ ↦ merbkStepPMF A) j)
            (fun ω ↦ ρ * ‖kaczmarzTrajApply A B C α X₀ ω - X_star‖ ^ 2) := by
        refine kaczmarzExpectation_mono _ fun ω ↦ ?_
        simp only [kaczmarzTrajApply_snoc]
        exact hone_step (kaczmarzTrajApply A B C α X₀ ω) (htraj_range ω)
      have hpull :
          kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ (fun _ ↦ merbkStepPMF A) j)
            (fun ω ↦ ρ * ‖kaczmarzTrajApply A B C α X₀ ω - X_star‖ ^ 2) =
          ρ * kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ (fun _ ↦ merbkStepPMF A) j)
            (fun ω ↦ ‖kaczmarzTrajApply A B C α X₀ ω - X_star‖ ^ 2) := by
        rw [kaczmarzExpectation_def, kaczmarzExpectation_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ by ring
      rw [hpull] at hstep_exp
      calc
        kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ (fun _ ↦ merbkStepPMF A) j)
            (fun ω ↦ ∑ i : m, (merbkStepPMF A i).toReal *
              ‖kaczmarzTrajApply A B C α X₀ (Fin.snoc ω i) - X_star‖ ^ 2)
            ≤ ρ * kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ (fun _ ↦ merbkStepPMF A) j)
                (fun ω ↦ ‖kaczmarzTrajApply A B C α X₀ ω - X_star‖ ^ 2) := hstep_exp
        _ ≤ ρ * (ρ ^ j * ‖X₀ - X_star‖ ^ 2) := mul_le_mul_of_nonneg_left ih hρ_nonneg
        _ = ρ ^ (j + 1) * ‖X₀ - X_star‖ ^ 2 := by ring
  have hρ_lt_one : ρ < 1 := by
    have hsA : 0 < A.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hA
    have hsB : 0 < B.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hB
    have hterm_pos :
        0 < ((2 * α - α ^ 2 * B.spectralNorm ^ 2) / ‖A‖ ^ 2) *
          A.minPosSingularValue ^ 2 * B.minPosSingularValue ^ 2 :=
      mul_pos (mul_pos (div_pos hstep_pos hA_sq_pos) (sq_pos_of_pos hsA)) (sq_pos_of_pos hsB)
    dsimp only [ρ]
    linarith
  have htendsto :
      Filter.Tendsto
        (fun j : ℕ ↦
          kaczmarzExpectation (kaczmarzTrajPMF A B C α X₀ (fun _ ↦ merbkStepPMF A) j)
            (fun ω ↦ ‖kaczmarzTrajApply A B C α X₀ ω - X_star‖ ^ 2))
        Filter.atTop (nhds 0) :=
    tendsto_zero_of_nonneg_le_pow_mul hρ_nonneg hρ_lt_one
      (fun j ↦ kaczmarzExpectation_nonneg _ fun _ ↦ sq_nonneg _)
      (fun j ↦ hbound (j + 1))
  exact ⟨hbound k, hρ_lt_one, htendsto⟩

end TowerAndMERBK

end

end Papers.arxiv_2408_05444
