module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchang Hao, Yanshuai Cao, Lili Mou,
   "Ginger: An Efficient Curvature Approximation with Linear Complexity for General Neural
   Networks", arXiv:2402.03295 (v1), https://arxiv.org/abs/2402.03295. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Quasi-Natural Gradient and Low-Rank Diagonal Decomposition

Formalization of Section 2.2 (Quasi-Natural Gradient and Observation 1) of arXiv:2402.03295v1
("Ginger: An Efficient Curvature Approximation with Linear Complexity for General Neural
Networks") under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2402.03295».qngBeta`, `Papers.«arxiv-2402.03295».qngFactor`: the rank-1 update
  coefficient $\beta_t$ and factor matrix $K_t = \sqrt{\alpha} I + \beta_t q_t q_t^\top$, with
  nonnegativity, strict positivity for nonzero directions, symmetry (`IsHermitian`), positive
  definiteness (`PosDef`), invertibility (`IsUnit`), and `qngFactor_mul_transpose`.
* `Papers.«arxiv-2402.03295».qngExactFactor`: the recursive exact QNG factor $A_{t+1}$ starting
  from $A_1 = I$, proved invertible for all $t$, with Gram matrix $G_t = A_{t+1} A_{t+1}^\top$
  recovering the exponential moving average recursion $G_0 = I$ and
  $G_{t+1} = \alpha G_t + (1 - \alpha) d_t d_t^\top$.
* `Papers.«arxiv-2402.03295».qngTruncatedProduct`, `Papers.«arxiv-2402.03295».qngTruncatedQuery`,
  `Papers.«arxiv-2402.03295».qngTruncatedFactor`: the truncated product of QNG factors and the
  coupled sliding-window recursion.
* `Papers.«arxiv-2402.03295».observation_qng`: formalization of Observation 1 (`obs:qng`), showing
  that for $k = \min(\tau, t)$ factors the truncated Gram matrix decomposes as
  $A A^\top = \alpha^{\min(\tau, t)} I + Q Q^\top$ for some
  $Q \in \mathbb{R}^{d \times 2 \min(\tau, t)}$.
* `Papers.«arxiv-2402.03295».nonvacuity_fin2_qng`: concrete non-degenerate witness on `Fin 2`
  with $\alpha = 1/2$ and $\tau = 1$.

## Source correspondence

* Section 2.2, `sections/2-approach.tex` (lines 58–88):
  - Exact QNG recursion (lines 59–68): `qngBeta`, `qngFactor`, `qngFactor_mul_transpose`,
    `qngExactFactor`, `qngExactFactor_isUnit`, `qngExactFactor_mul_transpose_zero`,
    `qngExactFactor_mul_transpose_succ`. Here `qngExactFactor α d t` is 0-indexed and corresponds
    to $A_{t+1}$ in the paper, so $G_t = A_{t+1} A_{t+1}^\top$ starts at $G_0 = I$. For $q = 0$,
    `qngBeta α 0` is set to $0$ so $K = \sqrt{\alpha} I$ and $K K^\top = \alpha I$ holds without
    division by zero.
  - Truncated QNG and Observation 1 (`obs:qng`): `qngTruncatedProduct`, `qngTruncatedQuery`,
    `qngTruncatedFactor`, `qngTruncatedProduct_mul_transpose_sub_isHermitian`,
    `qngTruncatedProduct_mul_transpose_sub_posSemidef`,
    `qngTruncatedProduct_sub_smul_one_rank_le`, `qngTruncatedProduct_mul_transpose_sub_rank_le`,
    `observation_qng`, and `observation_qng_coupled`.
-/

@[expose] public section

namespace Papers.arxiv_2402_03295

open Matrix

private lemma rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right ⟨x, rfl⟩)
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

private lemma rank_smul_le {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (c • A).rank ≤ A.rank := by
  have hle : LinearMap.range (c • A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rintro y ⟨x, rfl⟩
    exact ⟨c • x, by simp⟩
  exact Submodule.finrank_mono hle

private lemma dotProduct_self_pos_of_ne_zero {d : ℕ} {q : Fin d → ℝ} (hq : q ≠ 0) :
    0 < q ⬝ᵥ q := by
  have hnn : 0 ≤ q ⬝ᵥ q := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hne : q ⬝ᵥ q ≠ 0 := fun h ↦ hq (dotProduct_self_eq_zero.mp h)
  exact lt_of_le_of_ne hnn hne.symm

/-- Scalar rank-1 update coefficient `β` for a direction vector `q` and decay rate `α`.
Set to `0` at `q = 0` so the rank-1 perturbation vanishes cleanly. -/
noncomputable def qngBeta {d : ℕ} (α : ℝ) (q : Fin d → ℝ) : ℝ :=
  let _ := Classical.propDecidable (q = 0)
  if q = 0 then 0 else (Real.sqrt (α + (1 - α) * (q ⬝ᵥ q)) - Real.sqrt α) / (q ⬝ᵥ q)

/-- Definitional unfolding of `qngBeta`. -/
theorem qngBeta_def {d : ℕ} (α : ℝ) (q : Fin d → ℝ) :
    qngBeta α q =
      let _ := Classical.propDecidable (q = 0)
      if q = 0 then 0
      else (Real.sqrt (α + (1 - α) * (q ⬝ᵥ q)) - Real.sqrt α) / (q ⬝ᵥ q) :=
  rfl

/-- At `q = 0`, `qngBeta α 0 = 0`. -/
@[simp]
theorem qngBeta_zero {d : ℕ} (α : ℝ) : qngBeta α (0 : Fin d → ℝ) = 0 := by
  simp [qngBeta]

/-- Formula for `qngBeta α q` when `q ≠ 0`. -/
theorem qngBeta_of_ne_zero {d : ℕ} (α : ℝ) {q : Fin d → ℝ} (hq : q ≠ 0) :
    qngBeta α q = (Real.sqrt (α + (1 - α) * (q ⬝ᵥ q)) - Real.sqrt α) / (q ⬝ᵥ q) := by
  simp [qngBeta, hq]

/-- For `α ≤ 1`, the rank-1 coefficient `qngBeta α q` is nonnegative. -/
theorem qngBeta_nonneg {d : ℕ} {α : ℝ} (hα₁ : α ≤ 1) (q : Fin d → ℝ) :
    0 ≤ qngBeta α q := by
  classical
  by_cases hq : q = 0
  · subst hq; simp
  · rw [qngBeta_of_ne_zero α hq]
    have hqq : 0 < q ⬝ᵥ q := dotProduct_self_pos_of_ne_zero hq
    have hle : α ≤ α + (1 - α) * (q ⬝ᵥ q) := by
      linarith [mul_nonneg (sub_nonneg.mpr hα₁) hqq.le]
    exact div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hle)) hqq.le

/-- For `0 < α < 1` and `q ≠ 0`, `qngBeta α q` is strictly positive. -/
theorem qngBeta_pos {d : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {q : Fin d → ℝ}
    (hq : q ≠ 0) : 0 < qngBeta α q := by
  rw [qngBeta_of_ne_zero α hq]
  have hqq : 0 < q ⬝ᵥ q := dotProduct_self_pos_of_ne_zero hq
  have hlt : α < α + (1 - α) * (q ⬝ᵥ q) := by
    linarith [mul_pos (sub_pos.mpr hα₁) hqq]
  exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hα₀.le hlt)) hqq

/-- The rank-1 QNG factor matrix `K = √α I + β q qᵀ`. -/
noncomputable def qngFactor {d : ℕ} (α : ℝ) (q : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.sqrt α • (1 : Matrix (Fin d) (Fin d) ℝ) + qngBeta α q • Matrix.vecMulVec q q

/-- Definitional unfolding of `qngFactor`. -/
theorem qngFactor_def {d : ℕ} (α : ℝ) (q : Fin d → ℝ) :
    qngFactor α q =
      Real.sqrt α • (1 : Matrix (Fin d) (Fin d) ℝ) + qngBeta α q • Matrix.vecMulVec q q :=
  rfl

/-- At `q = 0`, `qngFactor α 0` reduces to `√α • 1`. -/
@[simp]
theorem qngFactor_zero {d : ℕ} (α : ℝ) :
    qngFactor α (0 : Fin d → ℝ) = Real.sqrt α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simp [qngFactor]

/-- Every QNG factor matrix `qngFactor α q` is real symmetric (`IsHermitian`). -/
theorem qngFactor_isHermitian {d : ℕ} (α : ℝ) (q : Fin d → ℝ) :
    (qngFactor α q).IsHermitian := by
  rw [qngFactor_def]
  refine Matrix.IsHermitian.add ?_ ?_
  · rw [IsHermitian]; ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
  · rw [IsHermitian]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Transpose of `qngFactor α q` equals itself. -/
@[simp]
theorem qngFactor_transpose {d : ℕ} (α : ℝ) (q : Fin d → ℝ) :
    (qngFactor α q)ᵀ = qngFactor α q :=
  (qngFactor_isHermitian α q).eq

/-- For `0 < α < 1`, `qngFactor α q` is positive definite. -/
theorem qngFactor_posDef {d : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (q : Fin d → ℝ) :
    (qngFactor α q).PosDef := by
  have h1 : (Real.sqrt α • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (Real.sqrt_pos.mpr hα₀)
  have h2 : (qngBeta α q • Matrix.vecMulVec q q).PosSemidef := by
    have hvv : (Matrix.vecMulVec q q).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star q
    exact hvv.smul (qngBeta_nonneg hα₁.le q)
  exact h1.add_posSemidef h2

/-- For `0 < α < 1`, `qngFactor α q` is invertible (`IsUnit`). -/
theorem qngFactor_isUnit {d : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (q : Fin d → ℝ) :
    IsUnit (qngFactor α q) :=
  (qngFactor_posDef hα₀ hα₁ q).isUnit

/-- Fundamental rank-1 outer-product identity: for `0 < α < 1`,
`K * Kᵀ = α • 1 + (1 - α) • vecMulVec q q`. -/
theorem qngFactor_mul_transpose {d : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (q : Fin d → ℝ) :
    qngFactor α q * (qngFactor α q)ᵀ =
      α • (1 : Matrix (Fin d) (Fin d) ℝ) + (1 - α) • Matrix.vecMulVec q q := by
  rw [qngFactor_transpose, qngFactor]
  have hmul :
      (Real.sqrt α • (1 : Matrix (Fin d) (Fin d) ℝ) + qngBeta α q • Matrix.vecMulVec q q) *
        (Real.sqrt α • (1 : Matrix (Fin d) (Fin d) ℝ) + qngBeta α q • Matrix.vecMulVec q q) =
      (Real.sqrt α * Real.sqrt α) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 * Real.sqrt α * qngBeta α q + qngBeta α q ^ 2 * (q ⬝ᵥ q)) •
          Matrix.vecMulVec q q := by
    have hvv : Matrix.vecMulVec q q * Matrix.vecMulVec q q = (q ⬝ᵥ q) • Matrix.vecMulVec q q := by
      rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      Matrix.one_mul, Matrix.mul_one, hvv, smul_smul]
    rw [← add_smul,
      add_assoc ((Real.sqrt α * Real.sqrt α) • (1 : Matrix (Fin d) (Fin d) ℝ)), ← add_smul]
    congr 2
    ring
  rw [hmul, Real.mul_self_sqrt hα₀.le]
  classical
  by_cases hq : q = 0
  · subst hq; simp
  · rw [qngBeta_of_ne_zero α hq]
    have hqq : q ⬝ᵥ q ≠ 0 := (dotProduct_self_pos_of_ne_zero hq).ne'
    have hrad : 0 ≤ α + (1 - α) * (q ⬝ᵥ q) := by
      linarith [mul_nonneg (sub_nonneg.mpr hα₁.le) (dotProduct_self_pos_of_ne_zero hq).le]
    have hcoeff :
        2 * Real.sqrt α *
            ((Real.sqrt (α + (1 - α) * (q ⬝ᵥ q)) - Real.sqrt α) / (q ⬝ᵥ q)) +
          ((Real.sqrt (α + (1 - α) * (q ⬝ᵥ q)) - Real.sqrt α) / (q ⬝ᵥ q)) ^ 2 *
            (q ⬝ᵥ q) = 1 - α := by
      have hsq1 : Real.sqrt (α + (1 - α) * (q ⬝ᵥ q)) ^ 2 = α + (1 - α) * (q ⬝ᵥ q) :=
        Real.sq_sqrt hrad
      have hsq0 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα₀.le
      field_simp [hqq]
      nlinarith [hsq1, hsq0]
    rw [hcoeff]

/-- Recursive exact QNG square-root factor `A_{t+1}` starting from `qngExactFactor α d 0 = 1`. -/
noncomputable def qngExactFactor {dim : ℕ} (α : ℝ) (d : ℕ → Fin dim → ℝ) :
    ℕ → Matrix (Fin dim) (Fin dim) ℝ
  | 0 => 1
  | t + 1 =>
    let A := qngExactFactor α d t
    A * qngFactor α (A⁻¹ *ᵥ d t)

/-- Base step `qngExactFactor α d 0 = 1`. -/
@[simp]
theorem qngExactFactor_zero {dim : ℕ} (α : ℝ) (d : ℕ → Fin dim → ℝ) :
    qngExactFactor α d 0 = 1 :=
  rfl

/-- Recursive step `qngExactFactor α d (t + 1) = A * qngFactor α (A⁻¹ *ᵥ d t)`. -/
theorem qngExactFactor_succ {dim : ℕ} (α : ℝ) (d : ℕ → Fin dim → ℝ) (t : ℕ) :
    qngExactFactor α d (t + 1) =
      qngExactFactor α d t * qngFactor α ((qngExactFactor α d t)⁻¹ *ᵥ d t) :=
  rfl

/-- For `0 < α < 1`, the exact QNG factor `qngExactFactor α d t` is invertible for every `t`. -/
theorem qngExactFactor_isUnit {dim : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (d : ℕ → Fin dim → ℝ) (t : ℕ) : IsUnit (qngExactFactor α d t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [qngExactFactor_succ]
    exact ih.mul (qngFactor_isUnit hα₀ hα₁ _)

/-- Initial exact QNG Gram matrix `G_0 = A_1 * A_1ᵀ = 1`. -/
theorem qngExactFactor_mul_transpose_zero {dim : ℕ} (α : ℝ) (d : ℕ → Fin dim → ℝ) :
    qngExactFactor α d 0 * (qngExactFactor α d 0)ᵀ = 1 := by
  simp

/-- Exact QNG EMA recovery: for `0 < α < 1`, setting `G_t = A_{t+1} * A_{t+1}ᵀ`, we have
`G_{t+1} = α • G_t + (1 - α) • vecMulVec (d t) (d t)`. -/
theorem qngExactFactor_mul_transpose_succ {dim : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (d : ℕ → Fin dim → ℝ) (t : ℕ) :
    qngExactFactor α d (t + 1) * (qngExactFactor α d (t + 1))ᵀ =
      α • (qngExactFactor α d t * (qngExactFactor α d t)ᵀ) +
        (1 - α) • Matrix.vecMulVec (d t) (d t) := by
  set A := qngExactFactor α d t
  set q := A⁻¹ *ᵥ d t
  have hAunit : IsUnit A := qngExactFactor_isUnit hα₀ hα₁ d t
  have hAinv : A * A⁻¹ = 1 := by
    let _ := hAunit.invertible
    exact Matrix.mul_nonsing_inv A (isUnit_iff_isUnit_det A |>.mp hAunit)
  have hAq : A *ᵥ q = d t := by
    simp [q, Matrix.mulVec_mulVec, hAinv]
  have hconj : A * Matrix.vecMulVec q q * Aᵀ = Matrix.vecMulVec (d t) (d t) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, hAq]
  calc
    qngExactFactor α d (t + 1) * (qngExactFactor α d (t + 1))ᵀ
      = (A * qngFactor α q) * (A * qngFactor α q)ᵀ := rfl
    _ = A * (qngFactor α q * (qngFactor α q)ᵀ) * Aᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = A * (α • (1 : Matrix (Fin dim) (Fin dim) ℝ) + (1 - α) • Matrix.vecMulVec q q) * Aᵀ := by
          rw [qngFactor_mul_transpose hα₀ hα₁ q]
    _ = α • (A * Aᵀ) + (1 - α) • (A * Matrix.vecMulVec q q * Aᵀ) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one]
    _ = α • (A * Aᵀ) + (1 - α) • Matrix.vecMulVec (d t) (d t) := by
          rw [hconj]

/-- Truncated product of `k` rank-1 QNG factors `K_0 * K_1 * ⋯ * K_{k-1}`. -/
noncomputable def qngTruncatedProduct {d : ℕ} (α : ℝ) (k : ℕ) (q : Fin k → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (List.ofFn (fun j : Fin k ↦ qngFactor α (q j))).prod

/-- Definitional unfolding of `qngTruncatedProduct`. -/
theorem qngTruncatedProduct_def {d : ℕ} (α : ℝ) (k : ℕ) (q : Fin k → Fin d → ℝ) :
    qngTruncatedProduct α k q = (List.ofFn (fun j : Fin k ↦ qngFactor α (q j))).prod :=
  rfl

/-- Empty truncated product equals the identity matrix. -/
@[simp]
theorem qngTruncatedProduct_zero {d : ℕ} (α : ℝ) (q : Fin 0 → Fin d → ℝ) :
    qngTruncatedProduct α 0 q = 1 := by
  simp [qngTruncatedProduct]

/-- Right-splitting recurrence for `qngTruncatedProduct`. -/
theorem qngTruncatedProduct_succ {d : ℕ} (α : ℝ) (k : ℕ) (q : Fin (k + 1) → Fin d → ℝ) :
    qngTruncatedProduct α (k + 1) q =
      qngTruncatedProduct α k (q ∘ Fin.castSucc) * qngFactor α (q (Fin.last k)) := by
  rw [qngTruncatedProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton]
  rfl

/-- For `0 < α < 1`, every truncated QNG product is invertible (`IsUnit`). -/
theorem qngTruncatedProduct_isUnit {d : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (k : ℕ) (q : Fin k → Fin d → ℝ) : IsUnit (qngTruncatedProduct α k q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qngTruncatedProduct_succ]
    exact (ih _).mul (qngFactor_isUnit hα₀ hα₁ _)

/-- The exact QNG factor `qngExactFactor α d t` equals `qngTruncatedProduct` applied to its
history of whitened directions `(A_j)⁻¹ *ᵥ d j`. -/
theorem qngExactFactor_eq_qngTruncatedProduct {dim : ℕ} (α : ℝ) (d : ℕ → Fin dim → ℝ) (t : ℕ) :
    qngExactFactor α d t =
      qngTruncatedProduct α t (fun j : Fin t ↦ (qngExactFactor α d j.val)⁻¹ *ᵥ d j.val) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [qngExactFactor_succ, qngTruncatedProduct_succ]
    simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- Symmetry (`IsHermitian`) of `A * Aᵀ - α ^ k • 1` for `A = qngTruncatedProduct α k q`. -/
theorem qngTruncatedProduct_mul_transpose_sub_isHermitian {d : ℕ} (α : ℝ) (k : ℕ)
    (q : Fin k → Fin d → ℝ) :
    (qngTruncatedProduct α k q * (qngTruncatedProduct α k q)ᵀ -
      α ^ k • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  refine Matrix.IsHermitian.sub ?_ ?_
  · rw [IsHermitian]; ext i j; simp [Matrix.mul_apply, mul_comm]
  · rw [IsHermitian]; ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Positive semidefiniteness of `A * Aᵀ - α ^ k • 1` for `A = qngTruncatedProduct α k q` and
`0 < α < 1`. -/
theorem qngTruncatedProduct_mul_transpose_sub_posSemidef {d : ℕ} {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (k : ℕ) (q : Fin k → Fin d → ℝ) :
    (qngTruncatedProduct α k q * (qngTruncatedProduct α k q)ᵀ -
      α ^ k • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  induction k with
  | zero =>
    simp [Matrix.PosSemidef.zero]
  | succ k ih =>
    set A := qngTruncatedProduct α k (q ∘ Fin.castSucc)
    set K := qngFactor α (q (Fin.last k))
    have hM : (A * Aᵀ - α ^ k • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := ih (q ∘ Fin.castSucc)
    have hK : K * Kᵀ = α • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (1 - α) • Matrix.vecMulVec (q (Fin.last k)) (q (Fin.last k)) :=
      qngFactor_mul_transpose hα₀ hα₁ (q (Fin.last k))
    have hdecomp :
        qngTruncatedProduct α (k + 1) q * (qngTruncatedProduct α (k + 1) q)ᵀ -
          α ^ (k + 1) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        α • (A * Aᵀ - α ^ k • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          (1 - α) • Matrix.vecMulVec (A *ᵥ q (Fin.last k)) (A *ᵥ q (Fin.last k)) := by
      have hA : qngTruncatedProduct α (k + 1) q = A * K := qngTruncatedProduct_succ α k q
      have hconj : A * Matrix.vecMulVec (q (Fin.last k)) (q (Fin.last k)) * Aᵀ =
          Matrix.vecMulVec (A *ᵥ q (Fin.last k)) (A *ᵥ q (Fin.last k)) := by
        rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
      rw [hA, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K Kᵀ Aᵀ, hK]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]
      rw [← Matrix.mul_assoc A (Matrix.vecMulVec (q (Fin.last k)) (q (Fin.last k))) Aᵀ, hconj]
      rw [pow_succ', mul_smul, smul_sub, smul_smul]
      abel_nf
    rw [hdecomp]
    refine (hM.smul hα₀.le).add ?_
    have hvv : (Matrix.vecMulVec (A *ᵥ q (Fin.last k)) (A *ᵥ q (Fin.last k))).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (A *ᵥ q (Fin.last k))
    exact hvv.smul (sub_nonneg.mpr hα₁.le)

/-- Rank bound `(A - (√α) ^ k • 1).rank ≤ k` for `A = qngTruncatedProduct α k q`. -/
theorem qngTruncatedProduct_sub_smul_one_rank_le {d : ℕ} (α : ℝ) (k : ℕ)
    (q : Fin k → Fin d → ℝ) :
    (qngTruncatedProduct α k q - (Real.sqrt α) ^ k • (1 : Matrix (Fin d) (Fin d) ℝ)).rank ≤ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    set A := qngTruncatedProduct α k (q ∘ Fin.castSucc)
    set qk := q (Fin.last k)
    set K := qngFactor α qk
    have hA : qngTruncatedProduct α (k + 1) q = A * K := qngTruncatedProduct_succ α k q
    have hsplit :
        A * K - (Real.sqrt α) ^ (k + 1) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        (A - (Real.sqrt α) ^ k • (1 : Matrix (Fin d) (Fin d) ℝ)) * K +
          ((Real.sqrt α) ^ k * qngBeta α qk) • Matrix.vecMulVec qk qk := by
      dsimp only [K]
      rw [qngFactor, pow_succ']
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
        Matrix.one_mul, Matrix.mul_one, smul_smul]
      rw [mul_comm (qngBeta α qk) (Real.sqrt α ^ k)]
      abel
    rw [hA, hsplit]
    refine (rank_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (Matrix.rank_mul_le_left _ _).trans (ih (q ∘ Fin.castSucc))
    · exact (rank_smul_le _ _).trans (Matrix.rank_vecMulVec_le qk qk)

/-- Rank bound `(A * Aᵀ - α ^ k • 1).rank ≤ 2 * k` for `0 < α` and
`A = qngTruncatedProduct α k q`. -/
theorem qngTruncatedProduct_mul_transpose_sub_rank_le {d : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (k : ℕ) (q : Fin k → Fin d → ℝ) :
    (qngTruncatedProduct α k q * (qngTruncatedProduct α k q)ᵀ -
      α ^ k • (1 : Matrix (Fin d) (Fin d) ℝ)).rank ≤ 2 * k := by
  set A := qngTruncatedProduct α k q
  set E := A - (Real.sqrt α) ^ k • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hE_rank : E.rank ≤ k := qngTruncatedProduct_sub_smul_one_rank_le α k q
  have hpow : ((Real.sqrt α) ^ k) * ((Real.sqrt α) ^ k) = α ^ k := by
    rw [← mul_pow, Real.mul_self_sqrt hα₀.le]
  have hfactor :
      A * Aᵀ - α ^ k • (1 : Matrix (Fin d) (Fin d) ℝ) =
        E * Aᵀ + (Real.sqrt α) ^ k • Eᵀ := by
    have hA_eq : A = (Real.sqrt α) ^ k • (1 : Matrix (Fin d) (Fin d) ℝ) + E := by
      simp [E]
    calc
      A * Aᵀ - α ^ k • (1 : Matrix (Fin d) (Fin d) ℝ)
        = ((Real.sqrt α) ^ k • (1 : Matrix (Fin d) (Fin d) ℝ) + E) * Aᵀ -
            α ^ k • (1 : Matrix (Fin d) (Fin d) ℝ) := by rw [← hA_eq]
      _ = (Real.sqrt α) ^ k • Aᵀ + E * Aᵀ - α ^ k • (1 : Matrix (Fin d) (Fin d) ℝ) := by
            simp [Matrix.add_mul]
      _ = (Real.sqrt α) ^ k • ((Real.sqrt α) ^ k • (1 : Matrix (Fin d) (Fin d) ℝ) + Eᵀ) +
            E * Aᵀ - α ^ k • (1 : Matrix (Fin d) (Fin d) ℝ) := by
            have hAT : Aᵀ = (Real.sqrt α) ^ k • (1 : Matrix (Fin d) (Fin d) ℝ) + Eᵀ := by
              rw [hA_eq, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
            rw [← hAT]
      _ = E * Aᵀ + (Real.sqrt α) ^ k • Eᵀ := by
            simp only [smul_add, smul_smul, hpow]
            abel
  rw [hfactor]
  refine (rank_add_le _ _).trans ?_
  have h1 : (E * Aᵀ).rank ≤ k := (Matrix.rank_mul_le_left _ _).trans hE_rank
  have h2 : ((Real.sqrt α) ^ k • Eᵀ).rank ≤ k :=
    (rank_smul_le _ _).trans (by simpa [Matrix.rank_transpose] using hE_rank)
  omega

/-- Every real positive semidefinite matrix `B` of rank at most `m` factors as `B = Q * Qᵀ`
for some `Q : Matrix (Fin d) (Fin m) ℝ`, obtained from the spectral decomposition of `B`. -/
theorem posSemidef_eq_mul_transpose_of_rank_le {d m : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosSemidef) (hrank : B.rank ≤ m) :
    ∃ Q : Matrix (Fin d) (Fin m) ℝ, B = Q * Qᵀ := by
  classical
  let hH := hB.isHermitian
  let lam : Fin d → ℝ := hH.eigenvalues
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let S : Finset (Fin d) := Finset.univ.filter (fun i ↦ lam i ≠ 0)
  have hS_card : S.card = B.rank := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hSm : S.card ≤ m := hS_card.trans_le hrank
  let e : S ≃ Fin S.card := S.equivFin
  let Q : Matrix (Fin d) (Fin m) ℝ := Matrix.of fun a (j : Fin m) ↦
    if hj : j.val < S.card then
      Real.sqrt (lam (e.symm ⟨j.val, hj⟩).1) * U a (e.symm ⟨j.val, hj⟩).1
    else 0
  refine ⟨Q, ?_⟩
  have hspec : B = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, lam, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hs
  ext a b
  have hQab : (Q * Qᵀ) a b = ∑ i : Fin d, lam i * U a i * U b i := by
    rw [Matrix.mul_apply]
    have hterm :
        (∑ j : Fin m, Q a j * (Qᵀ) j b) =
          ∑ k : Fin S.card,
            lam (e.symm k).1 * U a (e.symm k).1 * U b (e.symm k).1 := by
      refine (Finset.sum_of_injOn (Fin.castLE hSm) ?_ ?_ ?_ ?_).symm
      · intro x _ y _ hxy
        exact Fin.castLE_injective hSm hxy
      · intro x _
        exact Finset.mem_univ _
      · intro j _ hjnot
        have hnotlt : ¬ j.val < S.card := by
          intro hlt
          apply hjnot
          refine ⟨⟨j.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          ext; rfl
        simp [Q, hnotlt]
      · intro k _
        have hlam_nn : 0 ≤ lam (e.symm k).1 := hB.eigenvalues_nonneg _
        have hsqrt : Real.sqrt (lam (e.symm k).1) * Real.sqrt (lam (e.symm k).1) =
            lam (e.symm k).1 := Real.mul_self_sqrt hlam_nn
        simp only [Q, Matrix.transpose_apply, Matrix.of_apply, Fin.val_castLE]
        split_ifs with hk'
        · simp only [Fin.eta]
          calc
            lam (e.symm k).1 * U a (e.symm k).1 * U b (e.symm k).1
              = (Real.sqrt (lam (e.symm k).1) * Real.sqrt (lam (e.symm k).1)) *
                  U a (e.symm k).1 * U b (e.symm k).1 := by rw [hsqrt]
            _ = Real.sqrt (lam (e.symm k).1) * U a (e.symm k).1 *
                  (Real.sqrt (lam (e.symm k).1) * U b (e.symm k).1) := by ring
        · exact absurd k.isLt hk'
    rw [hterm]
    have hSsum :
        (∑ k : Fin S.card, lam (e.symm k).1 * U a (e.symm k).1 * U b (e.symm k).1) =
          ∑ i ∈ S, lam i * U a i * U b i :=
      (Equiv.sum_comp e.symm (fun i : S ↦ lam i.1 * U a i.1 * U b i.1)).trans
        (Finset.sum_coe_sort S (fun i ↦ lam i * U a i * U b i))
    rw [hSsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
    have hlam0 : lam i = 0 := by
      simpa [S] using hiS
    simp [hlam0]
  rw [hQab, hspec, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Truncated QNG Gram decomposition: for `0 < α < 1`, any truncated QNG product of `k = min τ t`
factors yields a Gram matrix of the form `α ^ (min τ t) • 1 + Q * Qᵀ` for some
`Q : Matrix (Fin d) (Fin (2 * min τ t)) ℝ`. -/
theorem observation_qng {d : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (τ t : ℕ) (q : Fin (min τ t) → Fin d → ℝ) :
    ∃ Q : Matrix (Fin d) (Fin (2 * min τ t)) ℝ,
      qngTruncatedProduct α (min τ t) q * (qngTruncatedProduct α (min τ t) q)ᵀ =
        α ^ (min τ t) • (1 : Matrix (Fin d) (Fin d) ℝ) + Q * Qᵀ := by
  have hB_psd :
      (qngTruncatedProduct α (min τ t) q * (qngTruncatedProduct α (min τ t) q)ᵀ -
        α ^ (min τ t) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    qngTruncatedProduct_mul_transpose_sub_posSemidef hα₀ hα₁ (min τ t) q
  have hB_rank :
      (qngTruncatedProduct α (min τ t) q * (qngTruncatedProduct α (min τ t) q)ᵀ -
        α ^ (min τ t) • (1 : Matrix (Fin d) (Fin d) ℝ)).rank ≤ 2 * min τ t :=
    qngTruncatedProduct_mul_transpose_sub_rank_le hα₀ (min τ t) q
  obtain ⟨Q, hQ⟩ := posSemidef_eq_mul_transpose_of_rank_le hB_psd hB_rank
  refine ⟨Q, ?_⟩
  rw [← hQ]
  abel

/-- Coupled sliding-window query vectors `q̂_t = (Â_t)⁻¹ *ᵥ g t` for truncated QNG with window
`τ` and stochastic gradient stream `g`. -/
noncomputable def qngTruncatedQuery {d : ℕ} (α : ℝ) (τ : ℕ) (g : ℕ → Fin d → ℝ) :
    ℕ → Fin d → ℝ
  | t =>
    let k := min τ t
    let A := qngTruncatedProduct α k fun j : Fin k ↦
      have : t - k + j.val < t := by omega
      qngTruncatedQuery α τ g (t - k + j.val)
    A⁻¹ *ᵥ g t

/-- Coupled truncated QNG factor `Â_t` maintaining the last `min τ t` rank-1 factors. -/
noncomputable def qngTruncatedFactor {d : ℕ} (α : ℝ) (τ : ℕ) (g : ℕ → Fin d → ℝ) (t : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  qngTruncatedProduct α (min τ t) fun j : Fin (min τ t) ↦
    qngTruncatedQuery α τ g (t - min τ t + j.val)

/-- Definitional unfolding of `qngTruncatedFactor`. -/
theorem qngTruncatedFactor_def {d : ℕ} (α : ℝ) (τ : ℕ) (g : ℕ → Fin d → ℝ) (t : ℕ) :
    qngTruncatedFactor α τ g t =
      qngTruncatedProduct α (min τ t) fun j : Fin (min τ t) ↦
        qngTruncatedQuery α τ g (t - min τ t + j.val) :=
  rfl

/-- Definitional unfolding of `qngTruncatedQuery` in terms of `qngTruncatedFactor`. -/
theorem qngTruncatedQuery_def {d : ℕ} (α : ℝ) (τ : ℕ) (g : ℕ → Fin d → ℝ) (t : ℕ) :
    qngTruncatedQuery α τ g t =
      (qngTruncatedFactor α τ g t)⁻¹ *ᵥ g t := by
  rw [qngTruncatedQuery]; rfl

/-- For `0 < α < 1`, the coupled truncated QNG factor `qngTruncatedFactor α τ g t` is invertible. -/
theorem qngTruncatedFactor_isUnit {d : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (τ : ℕ) (g : ℕ → Fin d → ℝ) (t : ℕ) :
    IsUnit (qngTruncatedFactor α τ g t) :=
  qngTruncatedProduct_isUnit hα₀ hα₁ (min τ t) _

/-- Truncated QNG Gram decomposition instantiated on the coupled sliding-window factor
`qngTruncatedFactor α τ g t`. -/
theorem observation_qng_coupled {d : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (τ : ℕ) (g : ℕ → Fin d → ℝ) (t : ℕ) :
    ∃ Q : Matrix (Fin d) (Fin (2 * min τ t)) ℝ,
      qngTruncatedFactor α τ g t * (qngTruncatedFactor α τ g t)ᵀ =
        α ^ (min τ t) • (1 : Matrix (Fin d) (Fin d) ℝ) + Q * Qᵀ :=
  observation_qng hα₀ hα₁ τ t _

/-- Non-vacuity check on `Fin 2` with `α = 1/2` and `τ = 1`, verifying strict positivity of `β`,
positive definiteness of the factor, invertibility of the exact recursion at `t = 2`, and a
nonzero rank-2 perturbation `Q` in the truncated QNG Gram decomposition. -/
theorem nonvacuity_fin2_qng :
    let α : ℝ := 1 / 2
    let τ : ℕ := 1
    let t : ℕ := 2
    let v : Fin 2 → ℝ := ![1, 1]
    let d : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![1, 0] else ![0, 1]
    let q : Fin (min τ t) → Fin 2 → ℝ := fun _ ↦ v
    0 < qngBeta α v ∧
      (qngFactor α v).PosDef ∧
      IsUnit (qngExactFactor α d t) ∧
      ∃ Q : Matrix (Fin 2) (Fin (2 * min τ t)) ℝ,
        qngTruncatedProduct α (min τ t) q * (qngTruncatedProduct α (min τ t) q)ᵀ =
          α ^ (min τ t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Q * Qᵀ ∧ Q ≠ 0 := by
  intro α τ t v d q
  have hα₀ : 0 < α := by norm_num [α]
  have hα₁ : α < 1 := by norm_num [α]
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 : v 0 = 0 := congrFun h 0
    simp [v] at h0
  have hbeta_pos : 0 < qngBeta α v := qngBeta_pos hα₀ hα₁ hv_ne
  obtain ⟨Q, hQ⟩ := observation_qng hα₀ hα₁ τ t q
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have h1 : qngTruncatedProduct α (min τ t) q = qngFactor α v := by
      change qngTruncatedProduct α 1 (fun _ ↦ v) = qngFactor α v
      rw [qngTruncatedProduct_succ]
      simp [qngTruncatedProduct_zero]
    have h2 : qngFactor α v * (qngFactor α v)ᵀ =
        α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 - α) • Matrix.vecMulVec v v :=
      qngFactor_mul_transpose hα₀ hα₁ v
    rw [h1, h2, hQ0, Matrix.zero_mul, add_zero] at hQ
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hQ
    simp [α, τ, t, v] at hentry
  exact ⟨hbeta_pos, qngFactor_posDef hα₀ hα₁ v, qngExactFactor_isUnit hα₀ hα₁ d t, Q, hQ, hQ_ne⟩

end Papers.arxiv_2402_03295
