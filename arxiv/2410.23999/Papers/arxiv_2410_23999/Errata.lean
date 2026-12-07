module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doulaye Dembele, "A Power Method for
   Computing Singular Value Decomposition", arXiv:2410.23999v4, https://arxiv.org/abs/2410.23999v4.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceIteration
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Source Statement Discrepancies and Sharp Repairs for `arXiv:2410.23999`

Formalized counterexamples (all over `ℝ` satisfying `n ≤ m`, positive algorithm settings `q ≥ 1`
and `η > 0`, and every standing assumption of `psvd3.tex`) and
their sharp repairs under standard Lean axioms:

1. **EVD-to-SVD formula (`psvd3.tex:272`, `eq-svd-eigen`)**:
   - `erratum_evdToSvd_singular_counterexample`: on `2 × 2` rank-one `diag(1, 0)`, no diagonal
     scaling `X * W * diagonal c` can have orthonormal columns, so `U = X W Λ^{-1/2}` fails
     orthogonality on singular matrices.
   - `erratum_evdToSvd_rectangular_shape_counterexample`: on full-rank `3 × 2` (`m > n`),
     `X * W * Λ^{-1/2}` is `3 × 2` (thin), not a square `3 × 3` orthogonal matrix.
   - `repair_evdToSvd_of_pos`, `repair_evdToSvd_orderedThinSVD_of_pos`, `repair_evdToSvd_general`:
     explicit thin SVD for `∀ j, 0 < Λ j`, and orthogonal-complement extension to a full `m × m`
     orthogonal SVD matching `X * W * Λ^{-1/2}` on positive-eigenvalue columns in general.
2. **Randomized projection step (`psvd3.tex:368`)**:
   - `erratum_qz_ne_x_counterexample`, `erratum_isOrthonormalCols_mul_transpose_ne_one_of_lt`:
     when `r < n ≤ m`, `Qᵀ * Q = 1` does not imply `Q * Qᵀ = 1` or `Q * (Qᵀ * X) = X`.
   - `repair_qz_eq_proj_and_iff_range_le`: `Q * Z = (Q * Qᵀ) * X`, Pythagorean Frobenius
     splitting `‖X‖^2 = ‖Q * Z‖^2 + ‖X - Q * Z‖^2`, and exact equivalence
     `Q * Z = X ↔ LinearMap.range X.mulVecLin ≤ LinearMap.range Q.mulVecLin`.
3. **Truncated trace error and `(X W) (X W)ᵀ` (`psvd3.tex:534–540`)**:
   - `erratum_trace_missing_sq_and_non_diag_counterexample`,
     `erratum_trace_non_optimal_subspace_counterexample`: explicit `2 × 2` integer witness with
     singular values `(10, 5)` showing the missing squares (`tr = 25 = 5^2 ≠ 5`), non-diagonal
     `48 ≠ 0` off-diagonal entry in `(X * W) * (X * W)ᵀ`, squared entries `100 ≠ 10` in
     `(X * W)ᵀ * (X * W)`, and strict inequality `4 > 1` for non-leading `W = e₁`.
   - `repair_trace_sub_proj_ge_sum_sq`, `repair_trace_sub_proj_eq_sum_sq_of_topRightSingularCols`:
     universal Mirsky–Eckart–Young lower bound and exact equality on top-`r` right singular vectors.
4. **Frobenius gradient, non-convexity, and saddle stagnation (`psvd3.tex:549–553, 640`)**:
   - `erratum_gradient_formula_counterexample`, `erratum_frobObj_nonconvex_counterexample`,
     `erratum_algorithm1_stagnation_counterexample`: wrong unconstrained gradient `-Xᵀ * X * W`
     even at a Stiefel global minimizer (`0 ≠ -4`), non-convexity of both `frobObj` and the
     Stiefel set, and global stagnation of `subspaceIter` at `W₀ = e₁` for all `q ≥ 1` and `η > 0`.
   - `repair_hasDerivAt_frobObj`, `frobObjGrad_eq_of_isOrthonormalCols`,
     `hasDerivAt_frobObj_eq_zero_of_eigcols`, `repair_subspaceIter_monotone_trace_and_q1_descent`:
     exact quartic derivative `frobObjGrad`, Stiefel Riemannian reduction
     `-(1 - W * Wᵀ) * (Xᵀ * X) * W`, monotone Rayleigh trace ascent, and `q = 1` objective descent.
5. **PCA eigenvector scaling and attribute projection (`psvd3.tex:1044–1046, 1055`)**:
   - `erratum_pca_unnormalized_and_attr_space_counterexample`: on `3 × 2` (`m > n`) with singular
     values `(2, 1)`, `u = X *ᵥ v` has squared norm `4 ≠ 1`, `Xᵀ *ᵥ (X *ᵥ v) = 4 • v ≠ v`, and
     `Xᵀ * X * V_r * Λ_r^{-1/2}` lives in `ℝ^2` (not `ℝ^3`), equals `V_r * Λ_r^{1/2}`, and lacks
     orthonormal columns.
   - `repair_pca_vector_pair`, `repair_pca_matrix_subspace`: exact `(√λ)⁻¹` normalization and
     matrix identities for `U_r := X * V_r * Λ_r^{-1/2}` and `Xᵀ * X * V_r * Λ_r^{-1/2}`.
-/

@[expose] public section

namespace Papers.arxiv_2410_23999

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma sum_fin_min_two_two (f : Fin (min 2 2) → ℝ) :
    ∑ i : Fin (min 2 2), f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have h2 : min 2 2 = 2 := by decide
  rw [Fintype.sum_equiv (finCongr h2) _ (fun j ↦ f (finCongr h2.symm j))
    (fun _ ↦ by simp), Fin.sum_univ_two]
  rfl

/-! ### 1. EVD-to-SVD Formula -/

section EVDToSVD

/-- Counterexample (`m = 2, n = 2`, singular `diag(1, 0)`): `Xᵀ * X = W * diagonal Λ * Wᵀ` holds
with orthogonal `W` and antitone nonnegative `Λ`, yet `U_formula = X * W * Λ^{-1/2}` fails
orthonormal columns, and no diagonal scaling `X * W * diagonal c` can have orthonormal columns. -/
theorem erratum_evdToSvd_singular_counterexample :
    ∃ (X W : Matrix (Fin 2) (Fin 2) ℝ) (Λ : Fin 2 → ℝ),
      X ≠ 0 ∧
      W ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ j, 0 ≤ Λ j) ∧
      Antitone Λ ∧
      Xᵀ * X = W * Matrix.diagonal Λ * Wᵀ ∧
      (let U_formula := X * W * Matrix.diagonal (fun j ↦ (Real.sqrt (Λ j))⁻¹)
       ¬ U_formula.IsOrthonormalCols ∧
       U_formula ∉ Matrix.orthogonalGroup (Fin 2) ℝ) ∧
      ∀ c : Fin 2 → ℝ, ¬ (X * W * Matrix.diagonal c).IsOrthonormalCols := by
  let Λ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal Λ
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hXne : X ≠ 0 := by
    intro h
    have h00 : X 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congrFun (congrFun h 0) 0
    simp [X, Λ] at h00
  have hW : W ∈ Matrix.orthogonalGroup (Fin 2) ℝ := OneMemClass.one_mem _
  have hΛnn : ∀ j, 0 ≤ Λ j := fun j ↦ by fin_cases j <;> simp [Λ]
  have hΛanti : Antitone Λ := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Λ]
  have hEVD : Xᵀ * X = W * Matrix.diagonal Λ * Wᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, W, Λ, Matrix.mul_apply, Fin.sum_univ_two]
  have hno : ∀ c : Fin 2 → ℝ, ¬ (X * W * Matrix.diagonal c).IsOrthonormalCols := by
    intro c hc
    rw [Matrix.isOrthonormalCols_iff] at hc
    have h11 := congrFun (congrFun hc 1) 1
    simp [X, W, Λ, Matrix.mul_apply, Fin.sum_univ_two] at h11
  refine ⟨X, W, Λ, hXne, hW, hΛnn, hΛanti, hEVD, ⟨hno _, fun hmem ↦ ?_⟩, hno⟩
  have hgram : (X * W * Matrix.diagonal (fun j ↦ (Real.sqrt (Λ j))⁻¹)).IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hmem)
  exact hno _ hgram

/-- Rectangular shape counterexample (`m = 3, n = 2`, full rank): even when `0 < Λ j` for all `j`,
`U_formula := X * W * Λ^{-1/2}` has shape `3 × 2`, not `3 × 3`, so its range has dimension `2 < 3`
and `U_formula * U_formulaᵀ ≠ 1`. -/
theorem erratum_evdToSvd_rectangular_shape_counterexample :
    ∃ (X : Matrix (Fin 3) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ) (Λ : Fin 2 → ℝ),
      W ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ j, 0 < Λ j) ∧
      Antitone Λ ∧
      Xᵀ * X = W * Matrix.diagonal Λ * Wᵀ ∧
      let U_formula := X * W * Matrix.diagonal (fun j ↦ (Real.sqrt (Λ j))⁻¹)
      U_formula.IsOrthonormalCols ∧
      U_formula * U_formulaᵀ ≠ 1 ∧
      U_formula.rank = 2 := by
  let X : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (if i.1 = 0 then 2 else 1) else 0
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Λ : Fin 2 → ℝ := fun j ↦ if j = 0 then 4 else 1
  have hW : W ∈ Matrix.orthogonalGroup (Fin 2) ℝ := OneMemClass.one_mem _
  have hΛpos : ∀ j, 0 < Λ j := fun j ↦ by fin_cases j <;> simp [Λ]
  have hΛanti : Antitone Λ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Λ]
  have hEVD : Xᵀ * X = W * Matrix.diagonal Λ * Wᵀ := by
    ext i j
    (fin_cases i <;> fin_cases j <;>
      simp [X, W, Λ, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, Function.swap])
    norm_num
  let U_formula : Matrix (Fin 3) (Fin 2) ℝ :=
    X * W * Matrix.diagonal (fun j ↦ (Real.sqrt (Λ j))⁻¹)
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hUorth : U_formula.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U_formula, X, W, Λ, hs4, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hUne : U_formula * U_formulaᵀ ≠ 1 := by
    intro h
    have h22 := congrFun (congrFun h 2) 2
    simp [U_formula, X, W, Λ, Matrix.mul_apply, Fin.sum_univ_two] at h22
  have hUrank : U_formula.rank = 2 := hUorth.rank_eq
  exact ⟨X, W, Λ, hW, hΛpos, hΛanti, hEVD, hUorth, hUne, hUrank⟩

/-- Sharp thin-SVD repair in the full-rank case (`∀ j, 0 < Λ j`): `U₁ := X * W * Λ^{-1/2}` has
orthonormal columns (`U₁ᵀ * U₁ = 1`) and recovers `X = U₁ * diagonal (fun j ↦ √(Λ j)) * Wᵀ`. -/
theorem repair_evdToSvd_of_pos {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} {Λ : Fin n → ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hΛ : ∀ j, 0 < Λ j)
    (hEVD : Xᵀ * X = W * Matrix.diagonal Λ * Wᵀ) :
    let d : Fin n → ℝ := fun j ↦ Real.sqrt (Λ j)
    let U₁ : Matrix (Fin m) (Fin n) ℝ := X * W * Matrix.diagonal (fun j ↦ (d j)⁻¹)
    U₁.IsOrthonormalCols ∧
      (∀ j, 0 < d j) ∧
      X = U₁ * Matrix.diagonal d * Wᵀ ∧
      (X * W)ᵀ * (X * W) = Matrix.diagonal Λ := by
  intro d U₁
  have hW_left : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hW
  have hW_right : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hW
  have hd_pos : ∀ j, 0 < d j := fun j ↦ Real.sqrt_pos.mpr (hΛ j)
  have hXW_gram : (X * W)ᵀ * (X * W) = Matrix.diagonal Λ := by
    calc (X * W)ᵀ * (X * W) = Wᵀ * (Xᵀ * X) * W := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Wᵀ * W) * Matrix.diagonal Λ * (Wᵀ * W) := by
          rw [hEVD]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal Λ := by rw [hW_left, Matrix.one_mul, Matrix.mul_one]
  have hU_orth : U₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    calc U₁ᵀ * U₁ = Matrix.diagonal (fun j ↦ (d j)⁻¹) * ((X * W)ᵀ * (X * W)) *
          Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
          simp only [U₁, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ (d j)⁻¹) * Matrix.diagonal Λ *
          Matrix.diagonal (fun j ↦ (d j)⁻¹) := by rw [hXW_gram]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          funext j
          have hsq : d j * d j = Λ j := Real.mul_self_sqrt (hΛ j).le
          have hne : d j ≠ 0 := (hd_pos j).ne'
          calc (d j)⁻¹ * Λ j * (d j)⁻¹ = (d j)⁻¹ * (d j * d j) * (d j)⁻¹ := by rw [hsq]
            _ = ((d j)⁻¹ * d j) * (d j * (d j)⁻¹) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, one_mul]
  have hrec : X = U₁ * Matrix.diagonal d * Wᵀ := by
    have hdiag : Matrix.diagonal (fun j ↦ (d j)⁻¹) * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext j
      exact inv_mul_cancel₀ (hd_pos j).ne'
    calc X = X * (W * Wᵀ) := by rw [hW_right, Matrix.mul_one]
      _ = X * W * (1 : Matrix (Fin n) (Fin n) ℝ) * Wᵀ := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = X * W * (Matrix.diagonal (fun j ↦ (d j)⁻¹) * Matrix.diagonal d) * Wᵀ := by rw [hdiag]
      _ = U₁ * Matrix.diagonal d * Wᵀ := by simp only [U₁, Matrix.mul_assoc]
  exact ⟨hU_orth, hd_pos, hrec, hXW_gram⟩

/-- Ordered thin SVD constructed directly from the EVD of `Xᵀ * X` when `n ≤ m`, `0 < Λ j`, and
`Antitone Λ`. -/
theorem repair_evdToSvd_orderedThinSVD_of_pos {m n : ℕ} (hnm : n ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) {W : Matrix (Fin n) (Fin n) ℝ} {Λ : Fin n → ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hΛ : ∀ j, 0 < Λ j) (hanti : Antitone Λ)
    (hEVD : Xᵀ * X = W * Matrix.diagonal Λ * Wᵀ) :
    let hmin : min m n = n := min_eq_right hnm
    let d : Fin (min m n) → ℝ := fun k ↦ Real.sqrt (Λ (Fin.cast hmin k))
    let U₁ : Matrix (Fin m) (Fin (min m n)) ℝ :=
      (X * W * Matrix.diagonal (fun j ↦ (Real.sqrt (Λ j))⁻¹)).submatrix id (Fin.cast hmin)
    let V₁ : Matrix (Fin n) (Fin (min m n)) ℝ := W.submatrix id (Fin.cast hmin)
    ({ U := U₁, s := d, V := V₁ } : Matrix.CompactSVD m n (min m n)).IsOrderedThinSVD X := by
  intro hmin d U₁ V₁
  obtain ⟨hU_orth, hd_pos, hrec, _⟩ := repair_evdToSvd_of_pos X hW hΛ hEVD
  rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
  have hU_sub : U₁ᵀ * U₁ = 1 := by
    have hU_gram : (X * W * Matrix.diagonal (fun j ↦ (Real.sqrt (Λ j))⁻¹))ᵀ *
        (X * W * Matrix.diagonal (fun j ↦ (Real.sqrt (Λ j))⁻¹)) = 1 :=
      Matrix.isOrthonormalCols_iff.mp hU_orth
    ext a b
    have hab := congrFun (congrFun hU_gram (Fin.cast hmin a)) (Fin.cast hmin b)
    simpa [U₁, Matrix.mul_apply, Matrix.one_apply, Fin.cast_inj] using hab
  have hV_sub : V₁ᵀ * V₁ = 1 := by
    have hW_left : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hW
    ext a b
    have hab := congrFun (congrFun hW_left (Fin.cast hmin a)) (Fin.cast hmin b)
    simpa [V₁, Matrix.mul_apply, Matrix.one_apply, Fin.cast_inj] using hab
  have heval : X = ({ U := U₁, s := d, V := V₁ } : Matrix.CompactSVD m n (min m n)).eval := by
    ext i j
    rw [Matrix.CompactSVD.eval_apply]
    conv_lhs => rw [hrec]
    rw [Matrix.mul_apply]
    refine Fintype.sum_equiv (finCongr hmin.symm) _ _ fun k ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    have hcast : Fin.cast hmin (finCongr hmin.symm k) = k := Fin.ext rfl
    dsimp only [U₁, V₁, d]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, hcast]
    rfl
  refine ⟨⟨hU_sub, hV_sub, fun i ↦ (hd_pos (Fin.cast hmin i)).le, heval⟩, fun a b hab ↦ ?_⟩
  exact Real.sqrt_le_sqrt (hanti (show Fin.cast hmin a ≤ Fin.cast hmin b from hab))

/-- Sharp full-SVD repair for arbitrary (possibly singular) `X` with `n ≤ m` and
`Xᵀ * X = W * diagonal Λ * Wᵀ` (`0 ≤ Λ j`): `(√(Λ j))⁻¹ • (X *ᵥ w_j)` gives the orthonormal left
singular columns for `0 < Λ j`, `X *ᵥ w_j = 0` when `Λ j = 0`, and these orthonormal columns
extend to a square orthogonal matrix `U ∈ O(m)` satisfying `X = U * Σ * Wᵀ`. -/
theorem repair_evdToSvd_general {m n : ℕ} (hnm : n ≤ m) (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} {Λ : Fin n → ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hΛ : ∀ j, 0 ≤ Λ j)
    (hEVD : Xᵀ * X = W * Matrix.diagonal Λ * Wᵀ) :
    ∃ U : Matrix (Fin m) (Fin m) ℝ,
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      (∀ j : Fin n, 0 < Λ j →
        (fun i ↦ U i (Fin.castLE hnm j)) =
          (Real.sqrt (Λ j))⁻¹ • (X *ᵥ (fun k ↦ W k j))) ∧
      (∀ j : Fin n, Λ j = 0 ↔ X *ᵥ (fun k ↦ W k j) = 0) ∧
      X = U * (Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if i.1 = j.1 then Real.sqrt (Λ j) else 0) * Wᵀ := by
  have hW_left : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hW
  have hW_right : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hW
  have hdot_W : ∀ a b : Fin n,
      dotProduct (fun k ↦ W k a) (fun k ↦ W k b) = if a = b then 1 else 0 := by
    intro a b
    have hab := congrFun (congrFun hW_left a) b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using hab
  have heig_W : ∀ j : Fin n, (Xᵀ * X) *ᵥ (fun k ↦ W k j) = Λ j • (fun k ↦ W k j) := by
    intro j
    have hWj : Wᵀ *ᵥ (fun k ↦ W k j) = Pi.single j 1 := by
      ext a
      have ha := hdot_W a j
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, eq_comm]
        using ha
    rw [hEVD, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hWj]
    ext i
    simp [Matrix.mulVec_single, mul_comm]
  have hdot_XW : ∀ a b : Fin n,
      dotProduct (X *ᵥ (fun k ↦ W k a)) (X *ᵥ (fun k ↦ W k b)) =
        if a = b then Λ a else 0 := by
    intro a b
    rw [← Matrix.vecMul_transpose X (fun k ↦ W k a), ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, heig_W b, dotProduct_smul, hdot_W a b]
    split_ifs with hab
    · subst hab; simp
    · simp
  have hzero_iff : ∀ j : Fin n, Λ j = 0 ↔ X *ᵥ (fun k ↦ W k j) = 0 := by
    intro j
    constructor
    · intro hj0
      have hsq : dotProduct (X *ᵥ (fun k ↦ W k j)) (X *ᵥ (fun k ↦ W k j)) = 0 := by
        rw [hdot_XW j j]
        simp [hj0]
      ext i
      have hnonneg : ∀ r : Fin m, 0 ≤ (X *ᵥ (fun k ↦ W k j)) r ^ 2 := fun _ ↦ sq_nonneg _
      have hsum0 : ∑ r : Fin m, (X *ᵥ (fun k ↦ W k j)) r ^ 2 = 0 := by
        simpa only [dotProduct, ← sq] using hsq
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ hnonneg r)).mp hsum0
        i (Finset.mem_univ i))
    · intro hXj0
      have hsq := hdot_XW j j
      rw [hXj0, dotProduct_zero] at hsq
      simpa using hsq.symm
  let s : Set (Fin m) := {i : Fin m | ∃ hi : i.1 < n, 0 < Λ ⟨i.1, hi⟩}
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦
    if hi : i.1 < n then
      WithLp.toLp 2 ((Real.sqrt (Λ ⟨i.1, hi⟩))⁻¹ • (X *ᵥ (fun k ↦ W k ⟨i.1, hi⟩)))
    else 0
  have hv_ortho : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rcases ha with ⟨ha_lt, ha_pos⟩
    rcases hb with ⟨hb_lt, hb_pos⟩
    simp only [Set.domRestrict_apply, v, dite_eq_left ha_lt, dite_eq_left hb_lt,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hinner :
        ∑ i : Fin m,
          ((Real.sqrt (Λ ⟨b, hb_lt⟩))⁻¹ • (X *ᵥ (fun k ↦ W k ⟨b, hb_lt⟩))) i *
            ((Real.sqrt (Λ ⟨a, ha_lt⟩))⁻¹ • (X *ᵥ (fun k ↦ W k ⟨a, ha_lt⟩))) i =
          ((Real.sqrt (Λ ⟨b, hb_lt⟩))⁻¹ * (Real.sqrt (Λ ⟨a, ha_lt⟩))⁻¹) *
            dotProduct (X *ᵥ (fun k ↦ W k ⟨b, hb_lt⟩))
              (X *ᵥ (fun k ↦ W k ⟨a, ha_lt⟩)) := by
      simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hinner, hdot_XW]
    by_cases hab : a = b
    · have hj : (⟨b, hb_lt⟩ : Fin n) = ⟨a, ha_lt⟩ := Fin.ext (by simp [hab])
      have hsub : (⟨a, ⟨ha_lt, ha_pos⟩⟩ : s) = ⟨b, ⟨hb_lt, hb_pos⟩⟩ := Subtype.ext hab
      simp only [hj, hsub, ite_true]
      have hsq : Real.sqrt (Λ ⟨a, ha_lt⟩) * Real.sqrt (Λ ⟨a, ha_lt⟩) = Λ ⟨a, ha_lt⟩ :=
        Real.mul_self_sqrt ha_pos.le
      have hne : Real.sqrt (Λ ⟨a, ha_lt⟩) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
      calc (Real.sqrt (Λ ⟨a, ha_lt⟩))⁻¹ * (Real.sqrt (Λ ⟨a, ha_lt⟩))⁻¹ * Λ ⟨a, ha_lt⟩
          = ((Real.sqrt (Λ ⟨a, ha_lt⟩))⁻¹ * Real.sqrt (Λ ⟨a, ha_lt⟩)) *
              ((Real.sqrt (Λ ⟨a, ha_lt⟩))⁻¹ * Real.sqrt (Λ ⟨a, ha_lt⟩)) := by
              nth_rw 3 [← hsq]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hne, one_mul]
    · have hj : (⟨b, hb_lt⟩ : Fin n) ≠ ⟨a, ha_lt⟩ :=
        fun heq ↦ hab (Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq).symm)
      have hsub : (⟨a, ⟨ha_lt, ha_pos⟩⟩ : s) ≠ ⟨b, ⟨hb_lt, hb_pos⟩⟩ :=
        fun heq ↦ hab (congrArg Subtype.val heq)
      simp [hj, hsub]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun row col ↦ (b col).ofLp row
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext c₁ c₂
    have hinner := b.inner_eq_ite c₁ c₂
    simpa only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, Matrix.one_apply] using hinner
  have hU_col : ∀ j : Fin n, 0 < Λ j →
      (fun i ↦ U i (Fin.castLE hnm j)) = (Real.sqrt (Λ j))⁻¹ • (X *ᵥ (fun k ↦ W k j)) := by
    intro j hj_pos
    have hmem : Fin.castLE hnm j ∈ s := ⟨j.2, by simpa using hj_pos⟩
    have hbv := hb (Fin.castLE hnm j) hmem
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦ x.ofLp i) hbv
    dsimp only [U]
    rw [Matrix.of_apply, hi]
    simp only [v, Fin.val_castLE, dite_eq_left j.2, Fin.eta, WithLp.ofLp_toLp]
  let Smat : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun (i : Fin m) (j : Fin n) ↦ if i.1 = j.1 then Real.sqrt (Λ j) else 0
  have hXW_eq : X * W = U * Smat := by
    ext i j
    have hU_mul : (U * Smat) i j = Real.sqrt (Λ j) * U i (Fin.castLE hnm j) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hnm j)]
      · simp [Smat, mul_comm]
      · intro c _ hc
        have hne : c.1 ≠ j.1 := fun heq ↦ hc (Fin.ext heq)
        simp [Smat, hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hU_mul]
    rcases (hΛ j).eq_or_lt with hj0 | hj_pos
    · have hXj : X *ᵥ (fun k ↦ W k j) = 0 := (hzero_iff j).mp hj0.symm
      have hXWij : (X * W) i j = 0 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun hXj i
      rw [hXWij, ← hj0, Real.sqrt_zero, zero_mul]
    · have hcol := congrFun (hU_col j hj_pos) i
      change U i (Fin.castLE hnm j) = (Real.sqrt (Λ j))⁻¹ * (X * W) i j at hcol
      rw [hcol, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hj_pos).ne']
  have hX_eq : X = U * Smat * Wᵀ := by
    calc X = X * (W * Wᵀ) := by rw [hW_right, Matrix.mul_one]
      _ = (X * W) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Smat * Wᵀ := by rw [hXW_eq]
  exact ⟨U, hU_orth, hU_col, hzero_iff, hX_eq⟩

end EVDToSVD

/-! ### 2. Randomized Projection Step `Q * Z = X` -/

section QZProjection

/-- Counterexample (`m = 2, n = 2`, `r = 1 < n`): for `Q = e₀` (`Qᵀ * Q = 1`), `Z := Qᵀ * X`
satisfies `Q * Z = Q * Qᵀ * X`, yet `Q * Z ≠ X` when `X = 1`. -/
theorem erratum_qz_ne_x_counterexample :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 1) ℝ),
      Q.IsOrthonormalCols ∧
      let Z := Qᵀ * X
      Q * Z = Q * Qᵀ * X ∧
      Q * Z ≠ X ∧
      (Q * Z) 1 1 = 0 ∧
      X 1 1 = 1 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hQ : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    fin_cases a; fin_cases b
    simp [Q, Matrix.mul_apply]
  refine ⟨X, Q, hQ, ?_, ?_, ?_, rfl⟩
  · simp [Matrix.mul_assoc]
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [X, Q, Matrix.mul_apply] at h11
  · simp [X, Q, Matrix.mul_apply]

/-- Whenever `r < m`, no `m × r` real matrix `Q` (in particular no column-orthonormal `Q`) can
satisfy `Q * Qᵀ = 1`. -/
theorem erratum_isOrthonormalCols_mul_transpose_ne_one_of_lt {m r : ℕ} (hrm : r < m)
    (Q : Matrix (Fin m) (Fin r) ℝ) :
    Q * Qᵀ ≠ 1 := by
  intro h
  have hrank : (Q * Qᵀ).rank ≤ r := (Matrix.rank_mul_le_left Q Qᵀ).trans Q.rank_le_width
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ).rank = m := by simp
  rw [h, h1] at hrank
  omega

/-- Sharp repair for `Z := Qᵀ * X`: for any column-orthonormal `Q`, `Q * Z = (Q * Qᵀ) * X` is the
orthogonal column-space projection of `X`, satisfies `Qᵀ * (X - Q * Z) = 0` and the Pythagorean
Frobenius identity `‖X‖^2 = ‖Q * Z‖^2 + ‖X - Q * Z‖^2`, and equals `X` if and only if
`range X.mulVecLin ≤ range Q.mulVecLin` (equivalently `‖X - Q * Qᵀ * X‖ = 0`). -/
theorem repair_qz_eq_proj_and_iff_range_le {m n r : ℕ}
    (Q : Matrix (Fin m) (Fin r) ℝ) (hQ : Q.IsOrthonormalCols)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let Z := Qᵀ * X
    Q * Z = (Q * Qᵀ) * X ∧
      Qᵀ * (X - Q * Z) = 0 ∧
      ‖X‖ ^ 2 = ‖Q * Z‖ ^ 2 + ‖X - Q * Z‖ ^ 2 ∧
      (Q * Z = X ↔ LinearMap.range X.mulVecLin ≤ LinearMap.range Q.mulVecLin) ∧
      (Q * Z = X ↔ ‖X - Q * Qᵀ * X‖ = 0) := by
  intro Z
  have hQgram : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp hQ
  have hproj : Q * Z = (Q * Qᵀ) * X := (Matrix.mul_assoc Q Qᵀ X).symm
  have horth_mat : Qᵀ * (X - Q * Z) = 0 := by
    rw [Matrix.mul_sub, show Qᵀ * (Q * Z) = (Qᵀ * Q) * Z from (Matrix.mul_assoc _ _ _).symm,
      hQgram, Matrix.one_mul]
    exact sub_self Z
  have hinner0 : ⟪Q * Z, X - Q * Z⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc,
      horth_mat, Matrix.mul_zero, Matrix.trace_zero]
  have hpyth : ‖X‖ ^ 2 = ‖Q * Z‖ ^ 2 + ‖X - Q * Z‖ ^ 2 := by
    have hsplit : X = Q * Z + (X - Q * Z) := (add_sub_cancel (Q * Z) X).symm
    conv_lhs => rw [hsplit]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ hinner0, ← sq, ← sq]
  have hrng : Q * Z = X ↔ LinearMap.range X.mulVecLin ≤ LinearMap.range Q.mulVecLin := by
    constructor
    · intro hQZ y hy
      rcases hy with ⟨v, rfl⟩
      rw [← hQZ, Matrix.mulVecLin_mul]
      exact ⟨Z.mulVecLin v, rfl⟩
    · intro hle
      have hex : ∀ j : Fin n, ∃ y : Fin r → ℝ, Q *ᵥ y = X *ᵥ (Pi.single j 1) :=
        fun j ↦ hle ⟨Pi.single j 1, rfl⟩
      let R₀ : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun a j ↦ (hex j).choose a
      have hXR : X = Q * R₀ := by
        ext i j
        have hj := congrFun (hex j).choose_spec i
        calc X i j = (X *ᵥ Pi.single j 1) i := by simp [Matrix.mulVec_single]
          _ = (Q *ᵥ (hex j).choose) i := hj.symm
          _ = (Q * R₀) i j := by simp [R₀, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      dsimp only [Z]
      calc Q * (Qᵀ * X) = Q * (Qᵀ * (Q * R₀)) := by rw [hXR]
        _ = Q * ((Qᵀ * Q) * R₀) := by simp only [Matrix.mul_assoc]
        _ = Q * R₀ := by rw [hQgram, Matrix.one_mul]
        _ = X := hXR.symm
  have hnorm0 : Q * Z = X ↔ ‖X - Q * Qᵀ * X‖ = 0 := by
    rw [hproj, norm_sub_rev, norm_eq_zero, sub_eq_zero]
  exact ⟨hproj, horth_mat, hpyth, hrng, hnorm0⟩

end QZProjection

/-! ### 3. Truncated Trace Error and `(X W) (X W)ᵀ` -/

section TruncatedTrace

/-- Integer `2 × 2` witness with strictly decreasing singular values `(10, 5)` and exact leading
right singular vector `W = e₀`:
1. `tr[X Xᵀ - X W Wᵀ Xᵀ] = 25 = 5^2 ≠ 5` (missing square on `d_{jj}`),
2. `(X * W) * (X * W)ᵀ` has `(0, 1)` entry `48 ≠ 0` (not diagonal),
3. `((X * W) * (X * W)ᵀ).trace = 100 ≠ 10` and `((X * W)ᵀ * (X * W)) 0 0 = 100 ≠ 10`
   (entries are squared singular values `d_0^2`, not `d_0`). -/
theorem erratum_trace_missing_sq_and_non_diag_counterexample :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix.CompactSVD 2 2 (min 2 2))
      (W : Matrix (Fin 2) (Fin 1) ℝ),
      D.IsOrderedThinSVD X ∧
      D.s ⟨0, by decide⟩ = 10 ∧
      D.s ⟨1, by decide⟩ = 5 ∧
      W.IsOrthonormalCols ∧
      (∀ i, W i 0 = D.V i ⟨0, by decide⟩) ∧
      (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace = 25 ∧
      (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace ≠
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min 2 2) ↦ 1 ≤ (j : ℕ)), D.s j ∧
      ((X * W) * (X * W)ᵀ) 0 1 = 48 ∧
      ¬ Matrix.IsDiag ((X * W) * (X * W)ᵀ) ∧
      ((X * W) * (X * W)ᵀ).trace = 100 ∧
      ((X * W)ᵀ * (X * W)) 0 0 = 100 ∧
      ((X * W)ᵀ * (X * W)) 0 0 ≠ D.s ⟨0, by decide⟩ := by
  let X : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 6 else -4) else (if j = 0 then 8 else 3)
  let U : Matrix (Fin 2) (Fin (min 2 2)) ℝ :=
    Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 0 then 3 / 5 else -4 / 5)
      else (if j.1 = 0 then 4 / 5 else 3 / 5)
  let s : Fin (min 2 2) → ℝ := fun j ↦ if j.1 = 0 then 10 else 5
  let V : Matrix (Fin 2) (Fin (min 2 2)) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let D : Matrix.CompactSVD 2 2 (min 2 2) := ⟨U, s, V⟩
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hU : Uᵀ * U = (1 : Matrix (Fin (min 2 2)) (Fin (min 2 2)) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hV : Vᵀ * V = (1 : Matrix (Fin (min 2 2)) (Fin (min 2 2)) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hs_nn : ∀ i, 0 ≤ s i := fun i ↦ by fin_cases i <;> simp [s]
  have hs_anti : Antitone s := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [s] ; norm_num
  have heval : X = D.eval := by
    ext i j
    rw [Matrix.CompactSVD.eval_apply, sum_fin_min_two_two]
    fin_cases i <;> fin_cases j <;> simp [D, X, U, s, V] <;> norm_num
  have hD : D.IsOrderedThinSVD X := by
    rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
    exact ⟨⟨hU, hV, hs_nn, heval⟩, hs_anti⟩
  have hW : W.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [W, Matrix.mul_apply]
  have hWV : ∀ i, W i 0 = D.V i ⟨0, by decide⟩ := fun i ↦ by
    fin_cases i <;> simp [D, V, W]
  have htr_sub : (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace = 25 := by
    simp [X, W, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hsum_nosq :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min 2 2) ↦ 1 ≤ (j : ℕ)), D.s j = 5 := by
    rw [Finset.sum_eq_single ⟨1, by decide⟩]
    · simp [D, s]
    · intro j hj hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      fin_cases j
      · simp at hj
      · exact absurd rfl hne
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩) hnot
  have h01 : ((X * W) * (X * W)ᵀ) 0 1 = 48 := by
    simp [X, W, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hnot_diag : ¬ Matrix.IsDiag ((X * W) * (X * W)ᵀ) := by
    intro hdiag
    have h0 := hdiag (by decide : (0 : Fin 2) ≠ 1)
    dsimp only at h0
    rw [h01] at h0
    norm_num at h0
  have htr_outer : ((X * W) * (X * W)ᵀ).trace = 100 := by
    simp [X, W, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hgram00 : ((X * W)ᵀ * (X * W)) 0 0 = 100 := by
    simp [X, W, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨X, D, W, hD, by simp [D, s], by simp [D, s], hW, hWV, htr_sub, ?_, h01, hnot_diag,
    htr_outer, hgram00, ?_⟩
  · rw [htr_sub, hsum_nosq]; norm_num
  · rw [hgram00]; simp [D, s]

/-- Counterexample showing that `tr[X Xᵀ - X W Wᵀ Xᵀ]` strictly exceeds `d_1^2` when `W` has
orthonormal columns (`r = 1 < n = 2`) not aligned with the top singular subspace. -/
theorem erratum_trace_non_optimal_subspace_counterexample :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix.CompactSVD 2 2 (min 2 2))
      (W : Matrix (Fin 2) (Fin 1) ℝ),
      D.IsOrderedThinSVD X ∧
      W.IsOrthonormalCols ∧
      (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace = 4 ∧
      D.s ⟨1, by decide⟩ ^ 2 = 1 ∧
      D.s ⟨1, by decide⟩ ^ 2 < (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace := by
  let s : Fin (min 2 2) → ℝ := fun j ↦ if j.1 = 0 then 2 else 1
  let I₂ : Matrix (Fin 2) (Fin (min 2 2)) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun j ↦ if j = 0 then 2 else 1
  let D : Matrix.CompactSVD 2 2 (min 2 2) := ⟨I₂, s, I₂⟩
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
  have hI₂ : I₂ᵀ * I₂ = (1 : Matrix (Fin (min 2 2)) (Fin (min 2 2)) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [I₂, Matrix.mul_apply, Fin.sum_univ_two]
  have heval : X = D.eval := by
    ext i j
    rw [Matrix.CompactSVD.eval_apply, sum_fin_min_two_two]
    fin_cases i <;> fin_cases j <;> simp [D, X, I₂, s]
  have hD : D.IsOrderedThinSVD X := by
    rw [Matrix.CompactSVD.isOrderedThinSVD_iff, Matrix.CompactSVD.isCompactSVD_iff]
    exact ⟨⟨hI₂, hI₂, fun i ↦ by fin_cases i <;> simp [D, s], heval⟩,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [D, s]⟩
  have hW : W.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [W, Matrix.mul_apply]
  have htr : (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace = 4 := by
    simp [X, W, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hs1 : D.s ⟨1, by decide⟩ ^ 2 = 1 := by simp [D, s]
  exact ⟨X, D, W, hD, hW, htr, hs1, by linarith⟩

/-- Sharp lower bound for arbitrary `W` with orthonormal columns:
`tr[X Xᵀ - X W Wᵀ Xᵀ] = ‖X - X W Wᵀ‖_F^2 = tr[X Xᵀ] - tr[(X W)ᵀ (X W)]`, and this is at least
the Eckart–Young tail sum `∑_{j ≥ r} σ_j(X)^2`. -/
theorem repair_trace_sub_proj_ge_sum_sq {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols) :
    (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace = ‖X - X * W * Wᵀ‖ ^ 2 ∧
      (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace = (X * Xᵀ).trace - ((X * W)ᵀ * (X * W)).trace ∧
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin X).singularValues j) ^ 2 ≤
          (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace := by
  have hWgram : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  have hnorm_sq : ‖X - X * W * Wᵀ‖ ^ 2 = (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace := by
    have hinner : ‖X - X * W * Wᵀ‖ ^ 2 = ((X - X * W * Wᵀ) * (X - X * W * Wᵀ)ᵀ).trace := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
    have hprod : (X - X * W * Wᵀ) * (X - X * W * Wᵀ)ᵀ = X * Xᵀ - X * W * Wᵀ * Xᵀ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
      have hmid : X * (W * (Wᵀ * (W * (Wᵀ * Xᵀ)))) = X * (W * (Wᵀ * Xᵀ)) := by
        calc X * (W * (Wᵀ * (W * (Wᵀ * Xᵀ))))
            = X * (W * ((Wᵀ * W) * (Wᵀ * Xᵀ))) := by simp only [Matrix.mul_assoc]
          _ = X * (W * (Wᵀ * Xᵀ)) := by rw [hWgram, Matrix.one_mul]
      rw [hmid]
      abel
    rw [hinner, hprod]
  have htr_diff :
      (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace = (X * Xᵀ).trace - ((X * W)ᵀ * (X * W)).trace := by
    rw [Matrix.trace_sub]
    congr 1
    calc (X * W * Wᵀ * Xᵀ).trace
        = ((X * W) * (X * W)ᵀ).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((X * W)ᵀ * (X * W)).trace := Matrix.trace_mul_comm (X * W) (X * W)ᵀ
  have hrank : (X * W * Wᵀ).rank ≤ r :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans W.rank_le_width)
  have hey := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le X hrank
  rw [hnorm_sq] at hey
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min n m := by
    rw [Fintype.card_fin, Fintype.card_fin]
  have hsum_eq :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n m) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin X).singularValues j) ^ 2 =
      ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin X).singularValues j) ^ 2 := by
    refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard.symm j)
      (fun j hj ↦ by simpa [Fin.val_cast] using hj)
      (fun _ _ _ _ h ↦ Fin.cast_injective hcard.symm h)
      (fun k hk ↦ ⟨Fin.cast hcard k, by simpa [Fin.val_cast] using hk, Fin.ext rfl⟩)
      fun _ _ ↦ rfl
  exact ⟨hnorm_sq.symm, htr_diff, hsum_eq ▸ hey⟩

/-- Sharp equality when `W` consists of the first `r` right singular vectors of an ordered thin
SVD `D` of `X`: `(X * W)ᵀ * (X * W)` is the `r × r` diagonal matrix of the first `r` squared
singular values, and `tr[X Xᵀ - X W Wᵀ Xᵀ]` equals the tail sum `∑_{j ≥ r} D.s j ^ 2`. -/
theorem repair_trace_sub_proj_eq_sum_sq_of_topRightSingularCols {m n r : ℕ} (hr : r ≤ min m n)
    (X : Matrix (Fin m) (Fin n) ℝ) {D : Matrix.CompactSVD m n (min m n)}
    (hD : D.IsOrderedThinSVD X) :
    let W : Matrix (Fin n) (Fin r) ℝ := D.V.submatrix id (Fin.castLE hr)
    W.IsOrthonormalCols ∧
      (X * W)ᵀ * (X * W) = Matrix.diagonal (fun k : Fin r ↦ D.s (Fin.castLE hr k) ^ 2) ∧
      (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ r ≤ (j : ℕ)), D.s j ^ 2 := by
  intro W
  have hVgram : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.2.1
  have hW : W.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hab := congrFun (congrFun hVgram (Fin.castLE hr a)) (Fin.castLE hr b)
    simpa [W, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.castLE_injective hr).eq_iff] using hab
  have hXW_col : ∀ (i : Fin m) (k : Fin r),
      (X * W) i k = D.s (Fin.castLE hr k) * D.U i (Fin.castLE hr k) := by
    intro i k
    have hmv := congrFun (hD.1.mulVec_col_V (Fin.castLE hr k)) i
    simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmv
  have hgram : (X * W)ᵀ * (X * W) =
      Matrix.diagonal (fun k : Fin r ↦ D.s (Fin.castLE hr k) ^ 2) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hXW_col]
    have hsum :
        ∑ i : Fin m,
          (D.s (Fin.castLE hr a) * D.U i (Fin.castLE hr a)) *
            (D.s (Fin.castLE hr b) * D.U i (Fin.castLE hr b)) =
          (D.s (Fin.castLE hr a) * D.s (Fin.castLE hr b)) *
            dotProduct (fun i ↦ D.U i (Fin.castLE hr a))
              (fun i ↦ D.U i (Fin.castLE hr b)) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum, hD.1.dotProduct_col_U (Fin.castLE hr a) (Fin.castLE hr b)]
    by_cases hab : a = b
    · subst hab
      simp [sq]
    · have hne : Fin.castLE hr a ≠ Fin.castLE hr b := fun h ↦ hab (Fin.castLE_injective hr h)
      simp [hne, hab]
  have htr_total : (X * Xᵀ).trace = ∑ j : Fin (min m n), D.s j ^ 2 := by
    rw [Matrix.trace_mul_comm, hD.1.sum_sq_eq_trace_transpose_mul_self]
  have htr_sub_eq := (repair_trace_sub_proj_ge_sum_sq X hW).2.1
  have htr_head : ((X * W)ᵀ * (X * W)).trace =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ (j : ℕ) < r), D.s j ^ 2 := by
    rw [hgram, Matrix.trace_diagonal]
    symm
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) hab))
      (fun k _ ↦ ⟨Fin.castLE hr k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
      fun _ _ ↦ rfl
  have hsplit : ∑ j : Fin (min m n), D.s j ^ 2 =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ (j : ℕ) < r), D.s j ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ r ≤ (j : ℕ)), D.s j ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (min m n) ↦ (j : ℕ) < r)]
    congr 1
    refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  refine ⟨hW, hgram, ?_⟩
  rw [htr_sub_eq, htr_total, htr_head, hsplit]
  abel

end TruncatedTrace

/-! ### 4. Frobenius Gradient, Non-Convexity, and Saddle Stagnation -/

section OptimizationAndStagnation

/-- Frobenius low-rank reconstruction objective `J(W) = (1 / 2) * ‖X - X * W * Wᵀ‖_F^2`. -/
noncomputable def frobObj {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖X - X * W * Wᵀ‖ ^ 2

/-- Definitional expansion of `frobObj`. -/
theorem frobObj_def {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    frobObj X W = (1 / 2 : ℝ) * ‖X - X * W * Wᵀ‖ ^ 2 := rfl

/-- Entrywise sum-of-squares expansion of `frobObj`. -/
@[simp, grind =]
theorem frobObj_eq_sum_sq {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    frobObj X W = (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin n, (X i j - (X * W * Wᵀ) i j) ^ 2 := by
  rw [frobObj_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq]

/-- On the Stiefel manifold `W.IsOrthonormalCols`, `frobObj X W` coincides with
`(1 / 2) * (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace`. -/
theorem frobObj_eq_half_trace_of_isOrthonormalCols {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols) :
    frobObj X W = (1 / 2 : ℝ) * (X * Xᵀ - X * W * Wᵀ * Xᵀ).trace := by
  rw [frobObj_def, (repair_trace_sub_proj_ge_sum_sq X hW).1]

/-- Exact unconstrained Euclidean gradient of `frobObj X`:
`-(2 • ((Xᵀ * X) * W)) + (Xᵀ * X) * W * (Wᵀ * W) + W * (Wᵀ * (Xᵀ * X) * W)`. -/
noncomputable def frobObjGrad {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  -((2 : ℝ) • ((Xᵀ * X) * W)) + (Xᵀ * X) * W * (Wᵀ * W) + W * (Wᵀ * (Xᵀ * X) * W)

/-- Definitional expansion of `frobObjGrad`. -/
theorem frobObjGrad_def {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin r) ℝ) :
    frobObjGrad X W =
      -((2 : ℝ) • ((Xᵀ * X) * W)) + (Xᵀ * X) * W * (Wᵀ * W) + W * (Wᵀ * (Xᵀ * X) * W) := rfl

/-- On `W.IsOrthonormalCols`, `frobObjGrad X W` simplifies to the Stiefel projected gradient
`-(1 - W * Wᵀ) * ((Xᵀ * X) * W)`. -/
theorem frobObjGrad_eq_of_isOrthonormalCols {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols) :
    frobObjGrad X W = -(1 - W * Wᵀ) * ((Xᵀ * X) * W) := by
  have hWgram : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  rw [frobObjGrad_def, hWgram, Matrix.mul_one, show (2 : ℝ) • ((Xᵀ * X) * W) =
    (Xᵀ * X) * W + (Xᵀ * X) * W by rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]]
  simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Sharp directional derivative formula: for every `X`, `W`, and perturbation `H`,
`t ↦ frobObj X (W + t • H)` has derivative `⟪frobObjGrad X W, H⟫_ℝ` at `t = 0`. -/
theorem repair_hasDerivAt_frobObj {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W H : Matrix (Fin n) (Fin r) ℝ) :
    HasDerivAt (fun t : ℝ ↦ frobObj X (W + t • H)) ⟪frobObjGrad X W, H⟫_ℝ 0 := by
  let R₀ : Matrix (Fin m) (Fin n) ℝ := X - X * W * Wᵀ
  let R₁ : Matrix (Fin m) (Fin n) ℝ := X * (W * Hᵀ + H * Wᵀ)
  let R₂ : Matrix (Fin m) (Fin n) ℝ := X * H * Hᵀ
  have hdecomp : ∀ t : ℝ, X - X * (W + t • H) * (W + t • H)ᵀ =
      R₀ - t • R₁ - (t ^ 2) • R₂ := by
    intro t
    calc X - X * (W + t • H) * (W + t • H)ᵀ
        = X - X * (W * Wᵀ + t • (W * Hᵀ + H * Wᵀ) + (t ^ 2) • (H * Hᵀ)) := by
          simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
            Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, ← sq,
            Matrix.mul_assoc]
          abel
      _ = R₀ - t • R₁ - (t ^ 2) • R₂ := by
          simp only [R₀, R₁, R₂, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
          abel
  let c₀ : ℝ := (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin n, R₀ i j ^ 2
  let c₁ : ℝ := -∑ i : Fin m, ∑ j : Fin n, R₀ i j * R₁ i j
  let c₂ : ℝ := (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin n, (R₁ i j ^ 2 - 2 * R₀ i j * R₂ i j)
  let c₃ : ℝ := ∑ i : Fin m, ∑ j : Fin n, R₁ i j * R₂ i j
  let c₄ : ℝ := (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin n, R₂ i j ^ 2
  have hpoly : (fun t : ℝ ↦ frobObj X (W + t • H)) =
      fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 := by
    funext t
    rw [frobObj_eq_sum_sq]
    have hent : ∀ i j, (X i j - (X * (W + t • H) * (W + t • H)ᵀ) i j) ^ 2 =
        R₀ i j ^ 2 + (-2 * (R₀ i j * R₁ i j)) * t +
          (R₁ i j ^ 2 - 2 * R₀ i j * R₂ i j) * t ^ 2 +
          (2 * (R₁ i j * R₂ i j)) * t ^ 3 + R₂ i j ^ 2 * t ^ 4 := by
      intro i j
      have hij := congrFun (congrFun (hdecomp t) i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij
      rw [hij]
      ring
    simp_rw [hent, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    dsimp only [c₀, c₁, c₂, c₃, c₄]
    ring
  have hc₁ : c₁ = ⟪frobObjGrad X W, H⟫_ℝ := by
    dsimp only [c₁]
    rw [← Matrix.frobenius_real_inner_eq_sum_mul R₀ R₁,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hR₀ : R₀ᵀ = (1 - W * Wᵀ) * Xᵀ := by
      simp only [R₀, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    have hprod : R₀ᵀ * R₁ =
        (Xᵀ * X) * W * Hᵀ + (Xᵀ * X) * H * Wᵀ -
          (W * Wᵀ * (Xᵀ * X) * W * Hᵀ + W * Wᵀ * (Xᵀ * X) * H * Wᵀ) := by
      rw [hR₀]
      simp only [R₁, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc]
      abel
    rw [hprod, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add]
    have hS : (Xᵀ * X)ᵀ = Xᵀ * X := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    have h1 : ((Xᵀ * X) * W * Hᵀ).trace = (Wᵀ * (Xᵀ * (X * H))).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hS, Matrix.trace_mul_comm H]
      simp only [Matrix.mul_assoc]
    have h2 : ((Xᵀ * X) * H * Wᵀ).trace = (Wᵀ * (Xᵀ * (X * H))).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h3 : (W * Wᵀ * (Xᵀ * X) * W * Hᵀ).trace =
        (Wᵀ * (Xᵀ * (X * (W * (Wᵀ * H))))).trace := by
      rw [← Matrix.trace_transpose]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm H]
      simp only [Matrix.mul_assoc]
    have h4 : (W * Wᵀ * (Xᵀ * X) * H * Wᵀ).trace =
        (Wᵀ * (W * (Wᵀ * (Xᵀ * (X * H))))).trace := by
      rw [Matrix.trace_mul_comm (W * Wᵀ * (Xᵀ * X) * H) Wᵀ]
      simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, h4]
    have hg : (frobObjGrad X W)ᵀ * H =
        (-((2 : ℝ) • (Wᵀ * (Xᵀ * (X * H))))) +
          Wᵀ * (W * (Wᵀ * (Xᵀ * (X * H)))) +
          Wᵀ * (Xᵀ * (X * (W * (Wᵀ * H)))) := by
      simp only [frobObjGrad_def, Matrix.transpose_add, Matrix.transpose_neg,
        Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hg, Matrix.trace_add, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [hpoly, ← hc₁]
  have hderiv :=
    ((((hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id' (0 : ℝ)).const_mul c₁)).add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul c₂)).add
      (((hasDerivAt_id' (0 : ℝ)).pow 3).const_mul c₃)).add
      (((hasDerivAt_id' (0 : ℝ)).pow 4).const_mul c₄)
  have hval : 0 + c₁ * 1 + c₂ * (↑(2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) +
      c₃ * (↑(3 : ℕ) * (0 : ℝ) ^ (3 - 1) * 1) +
      c₄ * (↑(4 : ℕ) * (0 : ℝ) ^ (4 - 1) * 1) = c₁ := by
    norm_num
  rw [hval] at hderiv
  convert hderiv using 1

/-- Every column-orthonormal eigenframe `(Xᵀ * X) * W = W * diagonal Λ` is an unconstrained
stationary point of `frobObj X` (`frobObjGrad X W = 0` and derivative `0` in every direction). -/
theorem hasDerivAt_frobObj_eq_zero_of_eigcols {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols) {Λ : Fin r → ℝ}
    (hEig : (Xᵀ * X) * W = W * Matrix.diagonal Λ) (H : Matrix (Fin n) (Fin r) ℝ) :
    frobObjGrad X W = 0 ∧ HasDerivAt (fun t : ℝ ↦ frobObj X (W + t • H)) 0 0 := by
  have hWgram : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  have hW3 : W * Wᵀ * W = W := by rw [Matrix.mul_assoc, hWgram, Matrix.mul_one]
  have hgrad : frobObjGrad X W = 0 := by
    rw [frobObjGrad_eq_of_isOrthonormalCols X hW, hEig, Matrix.neg_mul, neg_eq_zero,
      Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, hW3, sub_self]
  have hderiv := repair_hasDerivAt_frobObj X W H
  rw [hgrad, inner_zero_left] at hderiv
  exact ⟨hgrad, hderiv⟩

/-- Counterexample (`m = 2, n = 2, r = 1`): at the global Stiefel minimizer `W₀ = e₀` of
`X = diag(2, 1)`, the unconstrained derivative of `frobObj X` along `H = e₀` is `0`, whereas the
paper's formula `-((Xᵀ * X) * W₀)` evaluates to `⟪-((Xᵀ * X) * W₀), H⟫_ℝ = -4 ≠ 0`. -/
theorem erratum_gradient_formula_counterexample :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (W₀ H : Matrix (Fin 2) (Fin 1) ℝ),
      W₀.IsOrthonormalCols ∧
      HasDerivAt (fun t : ℝ ↦ frobObj X (W₀ + t • H)) 0 0 ∧
      ⟪-((Xᵀ * X) * W₀), H⟫_ℝ = -4 ∧
      ⟪-((Xᵀ * X) * W₀), H⟫_ℝ ≠ 0 ∧
      -((Xᵀ * X) * W₀) ≠ 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 1
  let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hW₀ : W₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [W₀, Matrix.mul_apply]
  have hEig : (Xᵀ * X) * W₀ = W₀ * Matrix.diagonal (fun _ : Fin 1 ↦ (4 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, W₀, Matrix.mul_apply] ; norm_num
  have hderiv := (hasDerivAt_frobObj_eq_zero_of_eigcols X hW₀ hEig W₀).2
  have hpaper : ⟪-((Xᵀ * X) * W₀), W₀⟫_ℝ = -4 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [X, W₀, Matrix.mul_apply]
    norm_num
  have hne : -((Xᵀ * X) * W₀) ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hpaper
    norm_num at hpaper
  exact ⟨X, W₀, W₀, hW₀, hderiv, hpaper, by linarith, hne⟩

/-- Non-convexity counterexample (`m = 2, n = 2, r = 1`): for `X = 1`, both `frobObj X` and the
Stiefel constraint set `{W | W.IsOrthonormalCols}` fail convexity
(`frobObj X ((1/2)•W₁ + (1/2)•W₂) = 1 > 1/2`). -/
theorem erratum_frobObj_nonconvex_counterexample :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (W₁ W₂ : Matrix (Fin 2) (Fin 1) ℝ),
      W₁.IsOrthonormalCols ∧
      W₂.IsOrthonormalCols ∧
      frobObj X W₁ = 1 / 2 ∧
      frobObj X W₂ = 1 / 2 ∧
      frobObj X ((1 / 2 : ℝ) • W₁ + (1 / 2 : ℝ) • W₂) = 1 ∧
      ¬ ConvexOn ℝ (Set.univ : Set (Matrix (Fin 2) (Fin 1) ℝ)) (frobObj X) ∧
      ¬ Convex ℝ {W : Matrix (Fin 2) (Fin 1) ℝ | W.IsOrthonormalCols} := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let W₂ : Matrix (Fin 2) (Fin 1) ℝ := -W₁
  have hW₁ : W₁.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [W₁, Matrix.mul_apply]
  have hW₂ : W₂.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simpa [W₂] using Matrix.isOrthonormalCols_iff.mp hW₁
  have hmid : (1 / 2 : ℝ) • W₁ + (1 / 2 : ℝ) • W₂ = 0 := by
    ext i j
    simp [W₂]
  have hJ1 : frobObj X W₁ = 1 / 2 := by
    rw [frobObj_eq_sum_sq]
    simp [X, W₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hJ2 : frobObj X W₂ = 1 / 2 := by
    rw [frobObj_eq_sum_sq]
    simp [X, W₂, W₁, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hJ0 : frobObj X ((1 / 2 : ℝ) • W₁ + (1 / 2 : ℝ) • W₂) = 1 := by
    rw [hmid, frobObj_eq_sum_sq]
    simp [X]
    norm_num
  have hnot_conv :
      ¬ ConvexOn ℝ (Set.univ : Set (Matrix (Fin 2) (Fin 1) ℝ)) (frobObj X) := by
    intro hc
    have hineq := hc.2 (Set.mem_univ W₁) (Set.mem_univ W₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [hJ0, hJ1, hJ2] at hineq
    norm_num at hineq
  have hnot_stiefel : ¬ Convex ℝ {W : Matrix (Fin 2) (Fin 1) ℝ | W.IsOrthonormalCols} := by
    intro hc
    have hmem := hc hW₁ hW₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [hmid] at hmem
    exact Matrix.not_isOrthonormalCols_zero hmem
  exact ⟨X, W₁, W₂, hW₁, hW₂, hJ1, hJ2, hJ0, hnot_conv, hnot_stiefel⟩

/-- Non-global convergence / saddle-point stagnation counterexample (`m = 2, n = 2, r = 1`): for
`X = diag(2, 1)`, ANY `η > 0`, ANY `q ≥ 1`, and `W₀ = e₁`, orthogonal subspace iteration
(`Matrix.subspaceIter G W₀`) stays fixed at `W₀` for every `t : ℕ` with
`frobObj X W^(t) = 2 > 1/2 = frobObj X W_opt`. -/
theorem erratum_algorithm1_stagnation_counterexample {η : ℝ} (hη : 0 < η) {q : ℕ} (hq : 1 ≤ q) :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (W₀ W_opt : Matrix (Fin 2) (Fin 1) ℝ),
      let G := 1 + η • (Xᵀ * X) ^ q
      G.PosDef ∧
      W₀.IsOrthonormalCols ∧
      W_opt.IsOrthonormalCols ∧
      frobObj X W_opt = 1 / 2 ∧
      ∀ t : ℕ,
        Matrix.subspaceIter G W₀ t = W₀ ∧
        frobObj X (Matrix.subspaceIter G W₀ t) = 2 ∧
        frobObj X W_opt < frobObj X (Matrix.subspaceIter G W₀ t) ∧
        ((Matrix.subspaceIter G W₀ t)ᵀ * G * Matrix.subspaceIter G W₀ t).trace = 1 + η ∧
        ((Matrix.subspaceIter G W₀ t)ᵀ * G * Matrix.subspaceIter G W₀ t).trace <
          (W_optᵀ * G * W_opt).trace := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 1
  let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
  let W_opt : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1 + η • (Xᵀ * X) ^ q
  have hG : G.PosDef := Matrix.posDef_one_add_smul_transpose_mul_self_pow X hη q
  have hW₀ : W₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [W₀, Matrix.mul_apply]
  have hWopt : W_opt.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [W_opt, Matrix.mul_apply]
  have hXtX : Xᵀ * X = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) else 1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two] ; norm_num
  have hpow : (Xᵀ * X) ^ q =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) ^ q else 1) := by
    rw [hXtX, Matrix.diagonal_pow]
    congr 1; funext i; fin_cases i <;> simp
  have hG_diag : G =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 1 + η * (4 : ℝ) ^ q else 1 + η) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, hpow]
  have hGW₀ : G * W₀ = W₀ * Matrix.diagonal (fun _ : Fin 1 ↦ 1 + η) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hG_diag, W₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hfixed := Matrix.subspaceIter_one_eq_self_of_diagonal hW₀ (fun _ ↦ by linarith) hGW₀
  have hJopt : frobObj X W_opt = 1 / 2 := by
    rw [frobObj_eq_sum_sq]
    simp [X, W_opt, Matrix.mul_apply, Fin.sum_univ_two]
  have hJW₀ : frobObj X W₀ = 2 := by
    rw [frobObj_eq_sum_sq]
    simp [X, W₀, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have htr₀ : (W₀ᵀ * G * W₀).trace = 1 + η := by
    simp [hG_diag, W₀, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have htr_opt : (W_optᵀ * G * W_opt).trace = 1 + η * (4 : ℝ) ^ q := by
    simp [hG_diag, W_opt, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hpow4 : (1 : ℝ) < (4 : ℝ) ^ q :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (Nat.pos_iff_ne_zero.mp hq)
  refine ⟨X, W₀, W_opt, hG, hW₀, hWopt, hJopt, fun t ↦ ?_⟩
  rw [hfixed t]
  refine ⟨rfl, hJW₀, by linarith, htr₀, ?_⟩
  rw [htr₀, htr_opt]
  nlinarith

/-- Sharp monotonicity repair for orthogonal subspace iteration: for any `X`, `η > 0`, `q : ℕ`,
and column-orthonormal `W₀`, every iterate `W t := Matrix.subspaceIter (1 + η • (Xᵀ * X)^q) W₀ t`
stays column-orthonormal and monotonically ascends the Rayleigh trace `tr[Wᵀ G W]`, and for
`q = 1` monotonically descends `frobObj X`. -/
theorem repair_subspaceIter_monotone_trace_and_q1_descent {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) {η : ℝ} (hη : 0 < η) (q : ℕ)
    {W₀ : Matrix (Fin n) (Fin r) ℝ} (hW₀ : W₀.IsOrthonormalCols) :
    let G := 1 + η • (Xᵀ * X) ^ q
    let W := Matrix.subspaceIter G W₀
    (∀ t : ℕ, (W t).IsOrthonormalCols) ∧
      (∀ t : ℕ, ((W t)ᵀ * G * W t).trace ≤ ((W (t + 1))ᵀ * G * W (t + 1)).trace) ∧
      (q = 1 → ∀ t : ℕ, frobObj X (W (t + 1)) ≤ frobObj X (W t)) := by
  intro G W
  have hG : G.PosDef := Matrix.posDef_one_add_smul_transpose_mul_self_pow X hη q
  have hW_orth : ∀ t : ℕ, (W t).IsOrthonormalCols :=
    Matrix.subspaceIter_isOrthonormalCols hG hW₀
  have hascent : ∀ t : ℕ, ((W t)ᵀ * G * W t).trace ≤ ((W (t + 1))ᵀ * G * W (t + 1)).trace := by
    intro t
    have hinj := (hW_orth t).mulVec_injective_of_posDef hG
    exact Matrix.trace_subspaceIter_one_le hG.posSemidef (hW_orth t) hinj
  refine ⟨hW_orth, hascent, fun hq1 t ↦ ?_⟩
  subst hq1
  have hG1 : ∀ A : Matrix (Fin n) (Fin r) ℝ, A.IsOrthonormalCols →
      (Aᵀ * G * A).trace = (r : ℝ) + η * (Aᵀ * (Xᵀ * X) * A).trace := by
    intro A hA
    have hAgram : Aᵀ * A = 1 := Matrix.isOrthonormalCols_iff.mp hA
    calc (Aᵀ * G * A).trace
        = (Aᵀ * (1 + η • (Xᵀ * X) ^ 1) * A).trace := rfl
      _ = (Aᵀ * A + η • (Aᵀ * (Xᵀ * X) * A)).trace := by
          simp only [pow_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
            Matrix.smul_mul]
      _ = (1 : Matrix (Fin r) (Fin r) ℝ).trace + η * (Aᵀ * (Xᵀ * X) * A).trace := by
          rw [hAgram, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      _ = (r : ℝ) + η * (Aᵀ * (Xᵀ * X) * A).trace := by
          simp [Matrix.trace, Matrix.diag_apply]
  have hstep := hascent t
  rw [hG1 (W t) (hW_orth t), hG1 (W (t + 1)) (hW_orth (t + 1))] at hstep
  have hgram_le : ((W t)ᵀ * (Xᵀ * X) * W t).trace ≤
      ((W (t + 1))ᵀ * (Xᵀ * X) * W (t + 1)).trace := by
    nlinarith
  have hobj : ∀ A : Matrix (Fin n) (Fin r) ℝ, A.IsOrthonormalCols →
      frobObj X A = (1 / 2 : ℝ) * ((X * Xᵀ).trace - (Aᵀ * (Xᵀ * X) * A).trace) := by
    intro A hA
    rw [frobObj_eq_half_trace_of_isOrthonormalCols X hA,
      (repair_trace_sub_proj_ge_sum_sq X hA).2.1]
    congr 2
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hobj (W (t + 1)) (hW_orth (t + 1)), hobj (W t) (hW_orth t)]
  linarith

end OptimizationAndStagnation

/-! ### 5. PCA Eigenvector Scaling and Attribute Projection -/

section PCAProjection

/-- Counterexample (`m = 3, n = 2`, `m > n`, `r = 1`): for `X` with singular values `(2, 1)`,
unit eigenvector `v = e₀` of `Xᵀ * X` with eigenvalue `4`:
1. `u_raw := X *ᵥ v` has `dotProduct u_raw u_raw = 4 ≠ 1` (not unit norm) and
   `Xᵀ *ᵥ u_raw = 4 • v ≠ v`,
2. `Xᵀ * X * V_r * Λ_r^{-1/2}` has type `Matrix (Fin 2) (Fin 1) ℝ` (in attribute space `ℝ^n`, not
   sample space `ℝ^m`), equals `V_r * Λ_r^{1/2}`, and fails `IsOrthonormalCols` (`4 ≠ 1`),
3. Even in `2 × 2`, `(X₂ᵀ * X₂ * V₂ * Λ₂^{-1/2}) 0 0 = 2 ≠ 1 = (X₂ * V₂ * Λ₂^{-1/2}) 0 0`. -/
theorem erratum_pca_unnormalized_and_attr_space_counterexample :
    ∃ (X : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 2 → ℝ)
      (V_r : Matrix (Fin 2) (Fin 1) ℝ) (Λ_r : Fin 1 → ℝ)
      (X₂ V₂ : Matrix (Fin 2) (Fin 2) ℝ) (Λ₂ : Fin 2 → ℝ),
      dotProduct v v = 1 ∧
      (Xᵀ * X) *ᵥ v = (4 : ℝ) • v ∧
      V_r.IsOrthonormalCols ∧
      (Xᵀ * X) * V_r = V_r * Matrix.diagonal Λ_r ∧
      (let u_raw := X *ᵥ v
       dotProduct u_raw u_raw = 4 ∧
       dotProduct u_raw u_raw ≠ 1 ∧
       Xᵀ *ᵥ u_raw = (4 : ℝ) • v ∧
       Xᵀ *ᵥ u_raw ≠ v) ∧
      (let U_paper : Matrix (Fin 2) (Fin 1) ℝ :=
         Xᵀ * X * V_r * Matrix.diagonal (fun k ↦ (Real.sqrt (Λ_r k))⁻¹)
       let U_true : Matrix (Fin 3) (Fin 1) ℝ :=
         X * V_r * Matrix.diagonal (fun k ↦ (Real.sqrt (Λ_r k))⁻¹)
       U_paper = V_r * Matrix.diagonal (fun k ↦ Real.sqrt (Λ_r k)) ∧
       ¬ U_paper.IsOrthonormalCols ∧
       (U_paperᵀ * U_paper) 0 0 = 4 ∧
       U_true.IsOrthonormalCols) ∧
      (X₂ᵀ * X₂ * V₂ * Matrix.diagonal (fun k ↦ (Real.sqrt (Λ₂ k))⁻¹)) 0 0 = 2 ∧
      (X₂ * V₂ * Matrix.diagonal (fun k ↦ (Real.sqrt (Λ₂ k))⁻¹)) 0 0 = 1 := by
  let X : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (if i.1 = 0 then 2 else 1) else 0
  let v : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let V_r : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ v j
  let Λ_r : Fin 1 → ℝ := fun _ ↦ 4
  let X₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 1
  let V₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Λ₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 1
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv_norm : dotProduct v v = 1 := by
    simp [v, dotProduct]
  have hv_eig : (Xᵀ * X) *ᵥ v = (4 : ℝ) • v := by
    ext j
    fin_cases j <;> simp [X, v, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_three] ; norm_num
  have hVr : V_r.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [V_r, v, Matrix.mul_apply]
  have hVr_eig : (Xᵀ * X) * V_r = V_r * Matrix.diagonal Λ_r := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, V_r, v, Λ_r, Matrix.mul_apply, Fin.sum_univ_three] ; norm_num
  have hu_norm : dotProduct (X *ᵥ v) (X *ᵥ v) = 4 := by
    simp [X, v, Matrix.mulVec, dotProduct]
    norm_num
  have hXtu : Xᵀ *ᵥ (X *ᵥ v) = (4 : ℝ) • v := by
    rw [Matrix.mulVec_mulVec]
    exact hv_eig
  have hv_ne : (4 : ℝ) • v ≠ v := by
    intro h
    have h0 := congrFun h 0
    simp [v] at h0
  let U_paper : Matrix (Fin 2) (Fin 1) ℝ :=
    Xᵀ * X * V_r * Matrix.diagonal (fun k ↦ (Real.sqrt (Λ_r k))⁻¹)
  let U_true : Matrix (Fin 3) (Fin 1) ℝ :=
    X * V_r * Matrix.diagonal (fun k ↦ (Real.sqrt (Λ_r k))⁻¹)
  have hUpaper_eq : U_paper = V_r * Matrix.diagonal (fun k ↦ Real.sqrt (Λ_r k)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_paper, X, V_r, v, Λ_r, hs4, Matrix.mul_apply, Fin.sum_univ_three]
  have hUpaper00 : (U_paperᵀ * U_paper) 0 0 = 4 := by
    simp [U_paper, X, V_r, v, Λ_r, hs4, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hUpaper_not : ¬ U_paper.IsOrthonormalCols := by
    intro h
    rw [Matrix.isOrthonormalCols_iff] at h
    have h00 := congrFun (congrFun h 0) 0
    rw [hUpaper00] at h00
    norm_num at h00
  have hUtrue : U_true.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [U_true, X, V_r, v, Λ_r, hs4, Matrix.mul_apply]
  have hsq1 : (X₂ᵀ * X₂ * V₂ * Matrix.diagonal (fun k ↦ (Real.sqrt (Λ₂ k))⁻¹)) 0 0 = 2 := by
    simp [X₂, V₂, Λ₂, hs4, Matrix.mul_apply]
  have hsq2 : (X₂ * V₂ * Matrix.diagonal (fun k ↦ (Real.sqrt (Λ₂ k))⁻¹)) 0 0 = 1 := by
    simp [X₂, V₂, Λ₂, hs4, Matrix.mul_apply]
  refine ⟨X, v, V_r, Λ_r, X₂, V₂, Λ₂, hv_norm, hv_eig, hVr, hVr_eig,
    ⟨hu_norm, by norm_num [hu_norm], hXtu, by rw [hXtu]; exact hv_ne⟩,
    ⟨hUpaper_eq, hUpaper_not, hUpaper00, hUtrue⟩, hsq1, hsq2⟩

/-- Sharp PCA singular-vector pair repair: for `0 < lam`, unit `v` with `(Xᵀ * X) *ᵥ v = lam • v`,
setting `u := (√lam)⁻¹ • (X *ᵥ v)` yields unit `u`, `(X * Xᵀ) *ᵥ u = lam • u`,
`X *ᵥ v = √lam • u`, and `v = (√lam)⁻¹ • (Xᵀ *ᵥ u)`. -/
theorem repair_pca_vector_pair {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {v : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hv_norm : dotProduct v v = 1) (hv_eig : (Xᵀ * X) *ᵥ v = lam • v) :
    let u : Fin m → ℝ := (Real.sqrt lam)⁻¹ • (X *ᵥ v)
    dotProduct u u = 1 ∧
      (X * Xᵀ) *ᵥ u = lam • u ∧
      X *ᵥ v = Real.sqrt lam • u ∧
      v = (Real.sqrt lam)⁻¹ • (Xᵀ *ᵥ u) ∧
      (lam ≠ 1 → Xᵀ *ᵥ (X *ᵥ v) ≠ v) := by
  intro u
  have hs_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs_sq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
  have hu_norm : dotProduct u u = 1 := by
    calc dotProduct u u
        = (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ * dotProduct (X *ᵥ v) (X *ᵥ v) := by
          simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      _ = (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ * dotProduct v ((Xᵀ * X) *ᵥ v) := by
          conv_lhs => enter [2, 1]; rw [← Matrix.vecMul_transpose X v]
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ * (lam * dotProduct v v) := by
          rw [hv_eig, dotProduct_smul, smul_eq_mul]
      _ = ((Real.sqrt lam)⁻¹ * Real.sqrt lam) * ((Real.sqrt lam)⁻¹ * Real.sqrt lam) := by
          rw [hv_norm, mul_one]; nth_rw 3 [← hs_sq]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hs_pos.ne', one_mul]
  have hu_eig : (X * Xᵀ) *ᵥ u = lam • u := by
    calc (X * Xᵀ) *ᵥ u
        = (Real.sqrt lam)⁻¹ • (X *ᵥ ((Xᵀ * X) *ᵥ v)) := by
          simp only [u, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Real.sqrt lam)⁻¹ • (X *ᵥ (lam • v)) := by rw [hv_eig]
      _ = lam • u := by
          rw [Matrix.mulVec_smul, smul_comm]
  have hXv : X *ᵥ v = Real.sqrt lam • u := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  have hv_back : v = (Real.sqrt lam)⁻¹ • (Xᵀ *ᵥ u) := by
    have hcoeff : lam⁻¹ * Real.sqrt lam = (Real.sqrt lam)⁻¹ := by
      calc lam⁻¹ * Real.sqrt lam
          = (Real.sqrt lam * Real.sqrt lam)⁻¹ * Real.sqrt lam := by nth_rw 1 [← hs_sq]
        _ = (Real.sqrt lam)⁻¹ * ((Real.sqrt lam)⁻¹ * Real.sqrt lam) := by
            rw [mul_inv, mul_assoc]
        _ = (Real.sqrt lam)⁻¹ := by rw [inv_mul_cancel₀ hs_pos.ne', mul_one]
    calc v = lam⁻¹ • (lam • v) := (inv_smul_smul₀ hlam.ne' v).symm
      _ = lam⁻¹ • (Xᵀ *ᵥ (X *ᵥ v)) := by rw [← hv_eig, Matrix.mulVec_mulVec]
      _ = lam⁻¹ • (Real.sqrt lam • (Xᵀ *ᵥ u)) := by rw [hXv, Matrix.mulVec_smul]
      _ = (Real.sqrt lam)⁻¹ • (Xᵀ *ᵥ u) := by rw [smul_smul, hcoeff]
  have hne : lam ≠ 1 → Xᵀ *ᵥ (X *ᵥ v) ≠ v := by
    intro hlam1 heq
    rw [Matrix.mulVec_mulVec, hv_eig] at heq
    have h0 : (lam - 1) • v = 0 := by
      ext j
      have hj := congrFun heq j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      linarith
    have hv0 : v = 0 := (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hlam1)
    rw [hv0, dotProduct_zero] at hv_norm
    norm_num at hv_norm
  exact ⟨hu_norm, hu_eig, hXv, hv_back, hne⟩

/-- Sharp PCA matrix subspace repair: for `V_r : Matrix (Fin n) (Fin r) ℝ` with orthonormal
columns and `(Xᵀ * X) * V_r = V_r * diagonal lam_r` (`∀ k, 0 < lam_r k`),
`U_r := X * V_r * diagonal (fun k ↦ (√(lam_r k))⁻¹) : Matrix (Fin m) (Fin r) ℝ` has orthonormal
columns, satisfies `(X * Xᵀ) * U_r = U_r * diagonal lam_r`, `X * V_r = U_r * diagonal √lam_r`, and
`Xᵀ * U_r = V_r * diagonal √lam_r`, while `Xᵀ * X * V_r * diagonal (fun k ↦ (√(lam_r k))⁻¹) =
V_r * diagonal √lam_r` gives the `n × r` attribute loadings. -/
theorem repair_pca_matrix_subspace {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {V_r : Matrix (Fin n) (Fin r) ℝ} {lam_r : Fin r → ℝ}
    (hV : V_r.IsOrthonormalCols) (hlam : ∀ k, 0 < lam_r k)
    (hEig : (Xᵀ * X) * V_r = V_r * Matrix.diagonal lam_r) :
    let U_r : Matrix (Fin m) (Fin r) ℝ :=
      X * V_r * Matrix.diagonal (fun k ↦ (Real.sqrt (lam_r k))⁻¹)
    let D_r : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun k ↦ Real.sqrt (lam_r k))
    U_r.IsOrthonormalCols ∧
      (X * Xᵀ) * U_r = U_r * Matrix.diagonal lam_r ∧
      X * V_r = U_r * D_r ∧
      Xᵀ * U_r = V_r * D_r ∧
      Xᵀ * X * V_r * Matrix.diagonal (fun k ↦ (Real.sqrt (lam_r k))⁻¹) = V_r * D_r := by
  intro U_r D_r
  have hVgram : V_rᵀ * V_r = 1 := Matrix.isOrthonormalCols_iff.mp hV
  let Dinv : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun k ↦ (Real.sqrt (lam_r k))⁻¹)
  have hDinv_mul_D : Dinv * D_r = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext k
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam k)).ne'
  have hU_orth : U_r.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    calc U_rᵀ * U_r
        = Dinv * (V_rᵀ * ((Xᵀ * X) * V_r)) * Dinv := by
          simp only [U_r, Dinv, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Dinv * ((V_rᵀ * V_r) * Matrix.diagonal lam_r) * Dinv := by
          rw [hEig]; simp only [Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal lam_r * Dinv := by rw [hVgram, Matrix.one_mul]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext k
          have hsq : Real.sqrt (lam_r k) * Real.sqrt (lam_r k) = lam_r k :=
            Real.mul_self_sqrt (hlam k).le
          have hne : Real.sqrt (lam_r k) ≠ 0 := (Real.sqrt_pos.mpr (hlam k)).ne'
          calc (Real.sqrt (lam_r k))⁻¹ * lam_r k * (Real.sqrt (lam_r k))⁻¹
              = ((Real.sqrt (lam_r k))⁻¹ * Real.sqrt (lam_r k)) *
                  ((Real.sqrt (lam_r k))⁻¹ * Real.sqrt (lam_r k)) := by
                  nth_rw 2 [← hsq]; ring
            _ = 1 := by rw [inv_mul_cancel₀ hne, one_mul]
  have hdiag_comm : Matrix.diagonal lam_r * Dinv = Dinv * Matrix.diagonal lam_r := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext k; ring
  have hU_eig : (X * Xᵀ) * U_r = U_r * Matrix.diagonal lam_r := by
    calc (X * Xᵀ) * U_r
        = X * ((Xᵀ * X) * V_r) * Dinv := by simp only [U_r, Dinv, Matrix.mul_assoc]
      _ = X * V_r * (Matrix.diagonal lam_r * Dinv) := by rw [hEig]; simp only [Matrix.mul_assoc]
      _ = X * V_r * (Dinv * Matrix.diagonal lam_r) := by rw [hdiag_comm]
      _ = U_r * Matrix.diagonal lam_r := by simp only [U_r, Dinv, Matrix.mul_assoc]
  have hXV : X * V_r = U_r * D_r := by
    calc X * V_r = X * V_r * 1 := (Matrix.mul_one _).symm
      _ = X * V_r * (Dinv * D_r) := by rw [hDinv_mul_D]
      _ = U_r * D_r := by simp only [U_r, Dinv, Matrix.mul_assoc]
  have hXtU : Xᵀ * U_r = V_r * D_r := by
    have hmul : Matrix.diagonal lam_r * Dinv = D_r := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext k
      have hsq : Real.sqrt (lam_r k) * Real.sqrt (lam_r k) = lam_r k :=
        Real.mul_self_sqrt (hlam k).le
      have hne : Real.sqrt (lam_r k) ≠ 0 := (Real.sqrt_pos.mpr (hlam k)).ne'
      calc lam_r k * (Real.sqrt (lam_r k))⁻¹
          = Real.sqrt (lam_r k) * (Real.sqrt (lam_r k) * (Real.sqrt (lam_r k))⁻¹) := by
              nth_rw 1 [← hsq]; ring
        _ = Real.sqrt (lam_r k) := by rw [mul_inv_cancel₀ hne, mul_one]
    calc Xᵀ * U_r = ((Xᵀ * X) * V_r) * Dinv := by simp only [U_r, Dinv, Matrix.mul_assoc]
      _ = V_r * (Matrix.diagonal lam_r * Dinv) := by rw [hEig]; simp only [Matrix.mul_assoc]
      _ = V_r * D_r := by rw [hmul]
  have hAttr : Xᵀ * X * V_r * Dinv = V_r * D_r := by
    calc Xᵀ * X * V_r * Dinv = Xᵀ * U_r := by simp only [U_r, Dinv, Matrix.mul_assoc]
      _ = V_r * D_r := hXtU
  exact ⟨hU_orth, hU_eig, hXV, hXtU, hAttr⟩

end PCAProjection

end Papers.arxiv_2410_23999
