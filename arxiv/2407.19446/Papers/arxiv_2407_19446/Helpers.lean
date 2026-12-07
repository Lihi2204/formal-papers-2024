module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianming Wang, Ke Wei, "Leave-One-Out
   Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions",
   arXiv:2407.19446 (v2), https://arxiv.org/abs/2407.19446v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import Papers.arxiv_2407_19446.Basic

/-!
# Appendix A.1 Deterministic Helper Lemmas (`arXiv:2407.19446v2`)

Deterministic linear-algebraic and mask bounds from Appendix A.1 of Wang & Wei
(`arXiv:2407.19446v2`): sparse matrix Schur spectral-norm bound,
row and Frobenius bounds for $\mathcal{H}_\Omega(AB^{\mathsf{T}})C$,
Frobenius inner-product bound, and sparsity-mask Frobenius outer-product
bound.

## Main declarations

* `sparse_spectralNorm_le`.
* `rowCenteredDiag`, `rowCenteredDiag_transpose_mul_eq`, `row_centeredObs_outer_le_masked`,
  `row_centeredObs_outer_le`, `frobenius_centeredObs_outer_le`.
* `inner_centeredObs_outer_le`.
* `frobenius_mask_outer_sq_le`, `row_mask_col_sq_le`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2407.19446v2`):
* Appendix A.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### Appendix A.1 Deterministic Helper Lemmas -/

section DeterministicHelpers

/-- Sparse matrix spectral-norm bound: if $S \in \mathbb{R}^{n \times n}$
has at most $s$ nonzero entries per row and column ($0 \le s$), then
$\lVert S\rVert_2 \le s \lVert S\rVert_\infty$. -/
theorem sparse_spectralNorm_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hS : IsRowColSparse S s) :
    Matrix.spectralNorm S ≤ s * maxAbsNorm S := by
  rw [isRowColSparse_iff] at hS
  have hrow (i : Fin n) : Matrix.rowL1Norm S i ≤ s * maxAbsNorm S := by
    rw [Matrix.rowL1Norm_def]
    calc ∑ j : Fin n, ‖S i j‖
        = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ S i j ≠ 0), |S i j| := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : S i j = 0
          · simp [hj]
          · simp [hj, Real.norm_eq_abs]
      _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ S i j ≠ 0), maxAbsNorm S :=
          Finset.sum_le_sum fun j _ ↦ abs_apply_le_maxAbsNorm S i j
      _ = ((Finset.univ.filter fun j : Fin n ↦ S i j ≠ 0).card : ℝ) * maxAbsNorm S := by
          simp
      _ ≤ s * maxAbsNorm S := mul_le_mul_of_nonneg_right (hS.1 i) (maxAbsNorm_nonneg S)
  have hcol (j : Fin n) : Matrix.colL1Norm S j ≤ s * maxAbsNorm S := by
    rw [Matrix.colL1Norm_def]
    calc ∑ i : Fin n, ‖S i j‖
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ S i j ≠ 0), |S i j| := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : S i j = 0
          · simp [hi]
          · simp [hi, Real.norm_eq_abs]
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ S i j ≠ 0), maxAbsNorm S :=
          Finset.sum_le_sum fun i _ ↦ abs_apply_le_maxAbsNorm S i j
      _ = ((Finset.univ.filter fun i : Fin n ↦ S i j ≠ 0).card : ℝ) * maxAbsNorm S := by
          simp
      _ ≤ s * maxAbsNorm S := mul_le_mul_of_nonneg_right (hS.2 j) (maxAbsNorm_nonneg S)
  rw [Matrix.spectralNorm_eq_l2OpNorm]
  exact Matrix.l2_opNorm_le_of_rowL1_of_colL1 S (mul_nonneg hs (maxAbsNorm_nonneg S)) hrow hcol

/-- Diagonal centered observation weights on row `m`, masked by `mask : Fin n → Bool`. -/
noncomputable def rowCenteredDiag {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (mask : Fin n → Bool) (m : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k ↦ if mask k then 1 - (if Ω m k then (1 : ℝ) else 0) / p else 0

theorem rowCenteredDiag_def {n : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (mask : Fin n → Bool) (m : Fin n) :
    rowCenteredDiag Ω p mask m =
      Matrix.diagonal fun k ↦ if mask k then 1 - (if Ω m k then (1 : ℝ) else 0) / p else 0 := by
  rfl

lemma rowCenteredDiag_transpose_mul_eq {n r : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (mask : Fin n → Bool) (m : Fin n) (B C : Matrix (Fin n) (Fin r) ℝ) :
    Bᵀ * rowCenteredDiag Ω p mask m * C =
      ∑ k : Fin n,
        (if mask k then 1 - (if Ω m k then (1 : ℝ) else 0) / p else 0) •
          Matrix.vecMulVec (B k) (C k) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [rowCenteredDiag_def, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Masked row bound for `\label{lem:bound1}` covering both `i = 0`/`rowLOO j (j ≠ m)`
(`mask = fun _ ↦ true`) and `colLOO k0` (`mask = fun k ↦ k != k0`). -/
theorem row_centeredObs_outer_le_masked {n r : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (mask : Fin n → Bool) (m : Fin n) (A B C : Matrix (Fin n) (Fin r) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ k, M m k =
      (if mask k then 1 - (if Ω m k then (1 : ℝ) else 0) / p else 0) * (A * Bᵀ) m k) :
    (M * C).rowL2Norm m ≤
      A.rowL2Norm m * Matrix.spectralNorm (Bᵀ * rowCenteredDiag Ω p mask m * C) := by
  have heq : (M * C) m = (A * (Bᵀ * rowCenteredDiag Ω p mask m * C)) m := by
    ext j
    have hrhs : (A * (Bᵀ * rowCenteredDiag Ω p mask m * C)) m j =
        ∑ l : Fin r, A m l * ∑ k : Fin n, B k l *
          ((if mask k then 1 - (if Ω m k then (1 : ℝ) else 0) / p else 0) * C k j) := by
      rw [Matrix.mul_assoc Bᵀ _ C, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ congrArg (A m l * ·) ?_
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, rowCenteredDiag_def, Matrix.diagonal_mul]
    rw [hrhs, Matrix.mul_apply]
    have hlhs :
        ∑ k : Fin n, M m k * C k j =
          ∑ k : Fin n, ∑ l : Fin r, A m l *
            (B k l * ((if mask k then 1 - (if Ω m k then (1 : ℝ) else 0) / p else 0) * C k j)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hM k, Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hlhs, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.mul_sum]
  have hrow : (M * C).rowL2Norm m = (A * (Bᵀ * rowCenteredDiag Ω p mask m * C)).rowL2Norm m := by
    rw [Matrix.rowL2Norm_def, Matrix.rowL2Norm_def, heq]
  rw [hrow]
  exact rowL2Norm_mul_le A (Bᵀ * rowCenteredDiag Ω p mask m * C) m

/-- Row bound for $\mathcal{H}_\Omega(AB^{\mathsf{T}})C$. -/
theorem row_centeredObs_outer_le {n r : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (m : Fin n) (A B C : Matrix (Fin n) (Fin r) ℝ) :
    (centeredObsOp Ω p (A * Bᵀ) * C).rowL2Norm m ≤
      A.rowL2Norm m * Matrix.spectralNorm (Bᵀ * rowCenteredDiag Ω p (fun _ ↦ true) m * C) :=
  row_centeredObs_outer_le_masked Ω p (fun _ ↦ true) m A B C (centeredObsOp Ω p (A * Bᵀ))
    fun k ↦ by simp

/-- Frobenius bound of `\label{lem:bound1}`. -/
theorem frobenius_centeredObs_outer_le {n r : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (A B C : Matrix (Fin n) (Fin r) ℝ) {Rmax : ℝ} (hRnonneg : 0 ≤ Rmax)
    (hR : ∀ m : Fin n, Matrix.spectralNorm (Bᵀ * rowCenteredDiag Ω p (fun _ ↦ true) m * C) ≤ Rmax) :
    frobNorm (centeredObsOp Ω p (A * Bᵀ) * C) ≤ frobNorm A * Rmax := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (frobNorm_nonneg A) hRnonneg)).mp ?_
  rw [mul_pow, frobNorm_sq_eq_sum_rowL2Norm_sq, frobNorm_sq_eq_sum_rowL2Norm_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hm := (row_centeredObs_outer_le Ω p m A B C).trans
    (mul_le_mul_of_nonneg_left (hR m) (A.rowL2Norm_nonneg m))
  exact (pow_le_pow_left₀ (rowL2Norm_nonneg _ _) hm 2).trans_eq (mul_pow _ _ 2)

/-- Deterministic inner-product bound:
$|\langle \mathcal{H}_\Omega(AC^{\mathsf{T}}), BD^{\mathsf{T}}\rangle| \le
\lVert \mathcal{H}_\Omega(\mathbf{1}\mathbf{1}^{\mathsf{T}})\rVert_2
\lVert A\rVert_{2,\infty}\lVert B\rVert_{\mathrm{F}}\lVert C\rVert_{\mathrm{F}}
\lVert D\rVert_{2,\infty}$. -/
theorem inner_centeredObs_outer_le {n r : ℕ} (Ω : Fin n → Fin n → Bool) (p : ℝ)
    (A B C D : Matrix (Fin n) (Fin r) ℝ) :
    |∑ i : Fin n, ∑ j : Fin n, centeredObsOp Ω p (A * Cᵀ) i j * (B * Dᵀ) i j| ≤
      Matrix.spectralNorm (centeredObsOp Ω p (Matrix.of fun _ _ ↦ (1 : ℝ))) *
        (A.maxRowEuclideanNorm * frobNorm B) * (frobNorm C * D.maxRowEuclideanNorm) := by
  let H : Matrix (Fin n) (Fin n) ℝ := centeredObsOp Ω p (Matrix.of fun _ _ ↦ (1 : ℝ))
  let x : Fin r → Fin r → EuclideanSpace ℝ (Fin n) :=
    fun k l ↦ WithLp.toLp 2 (fun i ↦ A i k * B i l)
  let y : Fin r → Fin r → EuclideanSpace ℝ (Fin n) :=
    fun k l ↦ WithLp.toLp 2 (fun j ↦ C j k * D j l)
  have hsum :
      ∑ i : Fin n, ∑ j : Fin n, centeredObsOp Ω p (A * Cᵀ) i j * (B * Dᵀ) i j =
        ∑ k : Fin r, ∑ l : Fin r, ⟪x k l, H.toEuclideanLin (y k l)⟫_ℝ := by
    have hinner (k l : Fin r) :
        ⟪x k l, H.toEuclideanLin (y k l)⟫_ℝ =
          ∑ i : Fin n, ∑ j : Fin n, (A i k * B i l) * (H i j * (C j k * D j l)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (∑ j : Fin n, H i j * (C j k * D j l)) * (A i k * B i l) = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hinner]
    calc ∑ i : Fin n, ∑ j : Fin n, centeredObsOp Ω p (A * Cᵀ) i j * (B * Dᵀ) i j
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin r, ∑ l : Fin r,
            (A i k * B i l) * (H i j * (C j k * D j l)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hH : centeredObsOp Ω p (A * Cᵀ) i j = H i j * ∑ k : Fin r, A i k * C j k := by
            simp [centeredObsOp_apply, H, Matrix.mul_apply]
          have hBD : (B * Dᵀ) i j = ∑ l : Fin r, B i l * D j l := by
            simp [Matrix.mul_apply]
          rw [hH, hBD, mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ i : Fin n, ∑ k : Fin r, ∑ j : Fin n, ∑ l : Fin r,
            (A i k * B i l) * (H i j * (C j k * D j l)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin r, ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin r,
            (A i k * B i l) * (H i j * (C j k * D j l)) := Finset.sum_comm
      _ = ∑ k : Fin r, ∑ i : Fin n, ∑ l : Fin r, ∑ j : Fin n,
            (A i k * B i l) * (H i j * (C j k * D j l)) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin r, ∑ l : Fin r, ∑ i : Fin n, ∑ j : Fin n,
            (A i k * B i l) * (H i j * (C j k * D j l)) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  rw [hsum]
  have htri :
      |∑ k : Fin r, ∑ l : Fin r, ⟪x k l, H.toEuclideanLin (y k l)⟫_ℝ| ≤
        Matrix.spectralNorm H * ∑ k : Fin r, ∑ l : Fin r, ‖x k l‖ * ‖y k l‖ := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    have hcs : |⟪x k l, H.toEuclideanLin (y k l)⟫_ℝ| ≤ ‖x k l‖ * ‖H.toEuclideanLin (y k l)‖ :=
      abs_real_inner_le_norm _ _
    have hop := Matrix.norm_toEuclideanLin_le_spectralNorm H (y k l)
    exact hcs.trans ((mul_le_mul_of_nonneg_left hop (norm_nonneg _)).trans_eq (by ring))
  have hxsq :
      ∑ k : Fin r, ∑ l : Fin r, ‖x k l‖ ^ 2 ≤ A.maxRowEuclideanNorm ^ 2 * frobNorm B ^ 2 := by
    calc ∑ k : Fin r, ∑ l : Fin r, ‖x k l‖ ^ 2
        = ∑ k : Fin r, ∑ l : Fin r, ∑ i : Fin n, (A i k ^ 2 * B i l ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [x, Real.norm_eq_abs, sq_abs]; ring
      _ = ∑ i : Fin n, A.rowL2Norm i ^ 2 * B.rowL2Norm i ^ 2 := by
          have hswap : ∑ k : Fin r, ∑ i : Fin n, ∑ l : Fin r, A i k ^ 2 * B i l ^ 2 =
              ∑ i : Fin n, ∑ k : Fin r, ∑ l : Fin r, A i k ^ 2 * B i l ^ 2 := Finset.sum_comm
          calc ∑ k : Fin r, ∑ l : Fin r, ∑ i : Fin n, A i k ^ 2 * B i l ^ 2
              = ∑ k : Fin r, ∑ i : Fin n, ∑ l : Fin r, A i k ^ 2 * B i l ^ 2 :=
                Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
            _ = ∑ i : Fin n, ∑ k : Fin r, ∑ l : Fin r, A i k ^ 2 * B i l ^ 2 := hswap
            _ = ∑ i : Fin n, (∑ k : Fin r, A i k ^ 2) * (∑ l : Fin r, B i l ^ 2) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            _ = ∑ i : Fin n, A.rowL2Norm i ^ 2 * B.rowL2Norm i ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ by rw [A.rowL2Norm_sq, B.rowL2Norm_sq]
      _ ≤ ∑ i : Fin n, A.maxRowEuclideanNorm ^ 2 * B.rowL2Norm i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (A.rowL2Norm_nonneg _) (A.rowL2Norm_le_maxRowEuclideanNorm i) 2)
            (sq_nonneg _)
      _ = A.maxRowEuclideanNorm ^ 2 * frobNorm B ^ 2 := by
          rw [← Finset.mul_sum, frobNorm_sq_eq_sum_rowL2Norm_sq]
  have hysq :
      ∑ k : Fin r, ∑ l : Fin r, ‖y k l‖ ^ 2 ≤ frobNorm C ^ 2 * D.maxRowEuclideanNorm ^ 2 := by
    calc ∑ k : Fin r, ∑ l : Fin r, ‖y k l‖ ^ 2
        = ∑ k : Fin r, ∑ l : Fin r, ∑ j : Fin n, (C j k ^ 2 * D j l ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [y, Real.norm_eq_abs, sq_abs]; ring
      _ = ∑ j : Fin n, C.rowL2Norm j ^ 2 * D.rowL2Norm j ^ 2 := by
          calc ∑ k : Fin r, ∑ l : Fin r, ∑ j : Fin n, C j k ^ 2 * D j l ^ 2
              = ∑ k : Fin r, ∑ j : Fin n, ∑ l : Fin r, C j k ^ 2 * D j l ^ 2 :=
                Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
            _ = ∑ j : Fin n, ∑ k : Fin r, ∑ l : Fin r, C j k ^ 2 * D j l ^ 2 := Finset.sum_comm
            _ = ∑ j : Fin n, (∑ k : Fin r, C j k ^ 2) * (∑ l : Fin r, D j l ^ 2) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            _ = ∑ j : Fin n, C.rowL2Norm j ^ 2 * D.rowL2Norm j ^ 2 := by
                refine Finset.sum_congr rfl fun j _ ↦ by rw [C.rowL2Norm_sq, D.rowL2Norm_sq]
      _ ≤ ∑ j : Fin n, C.rowL2Norm j ^ 2 * D.maxRowEuclideanNorm ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (D.rowL2Norm_nonneg _) (D.rowL2Norm_le_maxRowEuclideanNorm j) 2)
            (sq_nonneg _)
      _ = frobNorm C ^ 2 * D.maxRowEuclideanNorm ^ 2 := by
          rw [← Finset.sum_mul, frobNorm_sq_eq_sum_rowL2Norm_sq]
  have hprod :
      ∑ k : Fin r, ∑ l : Fin r, ‖x k l‖ * ‖y k l‖ ≤
        (A.maxRowEuclideanNorm * frobNorm B) * (frobNorm C * D.maxRowEuclideanNorm) := by
    have hcs_pairs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin r))
      (fun kl ↦ ‖x kl.1 kl.2‖) (fun kl ↦ ‖y kl.1 kl.2‖)
    simp only [Fintype.sum_prod_type] at hcs_pairs
    have hbound_nn : 0 ≤ (A.maxRowEuclideanNorm * frobNorm B) *
        (frobNorm C * D.maxRowEuclideanNorm) :=
      mul_nonneg (mul_nonneg A.maxRowEuclideanNorm_nonneg (frobNorm_nonneg B))
        (mul_nonneg (frobNorm_nonneg C) D.maxRowEuclideanNorm_nonneg)
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) hbound_nn).mp ?_
    refine hcs_pairs.trans ?_
    rw [mul_pow, mul_pow, mul_pow]
    exact mul_le_mul hxsq hysq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact htri.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod (Matrix.spectralNorm_nonneg H))

/-- Sparsity mask Frobenius outer-product bound: if `Ssupp` has at
most `s` nonzero entries in every row and every column (`0 ≤ s`), then
$\lVert \mathcal{P}_{\Omega_{S}}(AB^{\mathsf{T}})\rVert_{\mathrm{F}}^2 \le
s \min(\lVert A\rVert_{\mathrm{F}}^2\lVert B\rVert_{2,\infty}^2,
\lVert A\rVert_{2,\infty}^2\lVert B\rVert_{\mathrm{F}}^2)$. -/
theorem frobenius_mask_outer_sq_le {n r : ℕ} (Ssupp : Fin n → Fin n → Bool) {s : ℝ}
    (hs : 0 ≤ s)
    (hrow : ∀ i : Fin n, ((Finset.univ.filter fun j : Fin n ↦ Ssupp i j = true).card : ℝ) ≤ s)
    (hcol : ∀ j : Fin n, ((Finset.univ.filter fun i : Fin n ↦ Ssupp i j = true).card : ℝ) ≤ s)
    (A B : Matrix (Fin n) (Fin r) ℝ) :
    frobNorm (obsProj Ssupp (A * Bᵀ)) ^ 2 ≤
      s * min (frobNorm A ^ 2 * B.maxRowEuclideanNorm ^ 2)
        (A.maxRowEuclideanNorm ^ 2 * frobNorm B ^ 2) := by
  have hleft (M : Fin n → Fin n → Bool)
      (hm : ∀ i : Fin n, ((Finset.univ.filter fun j : Fin n ↦ M i j = true).card : ℝ) ≤ s)
      (X Y : Matrix (Fin n) (Fin r) ℝ) :
      frobNorm (obsProj M (X * Yᵀ)) ^ 2 ≤ s * (frobNorm X ^ 2 * Y.maxRowEuclideanNorm ^ 2) := by
    rw [frobNorm_sq_eq_sum_sq, frobNorm_sq_eq_sum_rowL2Norm_sq]
    calc ∑ i : Fin n, ∑ j : Fin n, (obsProj M (X * Yᵀ) i j) ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, if M i j then ((X * Yᵀ) i j) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : M i j <;> simp [hij]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, if M i j then X.rowL2Norm i ^ 2 * Y.rowL2Norm j ^ 2 else 0 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hij : M i j
          · simp only [hij, ↓reduceIte]
            rw [Matrix.mul_apply, X.rowL2Norm_sq, Y.rowL2Norm_sq]
            simpa [Matrix.transpose_apply] using
              Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r)) (fun k ↦ X i k)
                (fun k ↦ Y j k)
          · simp [hij]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            if M i j then X.rowL2Norm i ^ 2 * Y.maxRowEuclideanNorm ^ 2 else 0 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hij : M i j
          · simp only [hij, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Y.rowL2Norm_nonneg _) (Y.rowL2Norm_le_maxRowEuclideanNorm j) 2)
              (sq_nonneg _)
          · simp [hij]
      _ = ∑ i : Fin n, X.rowL2Norm i ^ 2 *
            (((Finset.univ.filter fun j : Fin n ↦ M i j = true).card : ℝ) *
              Y.maxRowEuclideanNorm ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub :
              (∑ j : Fin n, if M i j then X.rowL2Norm i ^ 2 * Y.maxRowEuclideanNorm ^ 2 else 0) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ M i j = true),
                  X.rowL2Norm i ^ 2 * Y.maxRowEuclideanNorm ^ 2 := by
            rw [Finset.sum_filter]
          rw [hsub, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin n, X.rowL2Norm i ^ 2 * (s * Y.maxRowEuclideanNorm ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)) (sq_nonneg _)
      _ = s * ((∑ i : Fin n, X.rowL2Norm i ^ 2) * Y.maxRowEuclideanNorm ^ 2) := by
          rw [← Finset.sum_mul]; ring
  rw [mul_min_of_nonneg _ _ hs]
  refine le_min_iff.mpr ⟨?_, ?_⟩
  · exact hleft Ssupp hrow A B
  · have htr : frobNorm (obsProj Ssupp (A * Bᵀ)) =
        frobNorm (obsProj (fun j i ↦ Ssupp i j) (B * Aᵀ)) := by
      rw [← frobNorm_transpose, obsProj_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr, mul_comm (A.maxRowEuclideanNorm ^ 2) (frobNorm B ^ 2)]
    exact hleft (fun j i ↦ Ssupp i j) hcol B A

/-- Single-row sparsity bound used in `lem:P_Omega_AB` applications:
$\sum_k \mathbf{1}_{(i,k)\in\Omega_S} B_{kj}^2 \le s\lVert B\rVert_{2,\infty}^2$. -/
theorem row_mask_col_sq_le {n r : ℕ} (Ssupp : Fin n → Fin n → Bool) {s : ℝ}
    (hrow : ∀ i : Fin n, ((Finset.univ.filter fun j : Fin n ↦ Ssupp i j = true).card : ℝ) ≤ s)
    (B : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) (j : Fin r) :
    (∑ k : Fin n, if Ssupp i k then B k j ^ 2 else 0) ≤ s * B.maxRowEuclideanNorm ^ 2 := by
  have h1 :
      (∑ k : Fin n, if Ssupp i k then B k j ^ 2 else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ Ssupp i k = true), B k j ^ 2 := by
    rw [Finset.sum_filter]
  rw [h1]
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ Ssupp i k = true), B k j ^ 2
      ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ Ssupp i k = true), B.maxRowEuclideanNorm ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ by
          have hk := (B.abs_entry_le_rowL2Norm k j).trans (B.rowL2Norm_le_maxRowEuclideanNorm k)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hk 2
    _ = ((Finset.univ.filter fun k : Fin n ↦ Ssupp i k = true).card : ℝ) *
          B.maxRowEuclideanNorm ^ 2 := by simp
    _ ≤ s * B.maxRowEuclideanNorm ^ 2 := mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)

end DeterministicHelpers

end Papers.arxiv_2407_19446
