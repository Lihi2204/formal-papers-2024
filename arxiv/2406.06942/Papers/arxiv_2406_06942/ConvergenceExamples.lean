module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Katherine Keegan,
   "Optimal Matrix-Mimetic Tensor Algebras via Variable Projection", arXiv:2406.06942v1,
   https://arxiv.org/abs/2406.06942v1, DOI: https://doi.org/10.1137/24m1702635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TubalTensor.Pseudoinverse
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Convergence Landscape Examples and Synthetic `t`-Linear Regression

Univariate reduced-objective landscape of `⋆_M`-optimization on planar rotations (Section 3.6
Example 3.3 and Figure 4) together with zero-residual optimality and `O(η²)` noisy spatial
perturbation bounds for synthetic `t`-linear regression (Section 3.6 Example 3.4 and Appendix I).

## Main declarations

* `Papers.«arxiv-2406.06942».angleExampleTensorA`,
  `Papers.«arxiv-2406.06942».angleExampleTensorB`: the `3 × 2 × 2` design tensor and `3 × 1 × 2`
  all-ones target tensor of Example 3.3 (`\label{exam:nonconvergence}`).
* `Papers.«arxiv-2406.06942».transpose_mul_self_frontalSlice_mode3Prod_angleExampleTensorA`,
  `Papers.«arxiv-2406.06942».implicitRank_angleExampleTensorA`,
  `Papers.«arxiv-2406.06942».starMOpNorm_starMPinv_angleExampleTensorA_le`: uniform transform-slice
  Gram formula `[[1, c * s], [c * s, 1]]`, determinant bound `1 - (c * s) ^ 2 ≥ 3 / 4`, full
  implicit rank `4`, `⋆_M`-invertibility of `Aᵀ ⋆_M A`, and sharp uniform pseudoinverse operator
  norm bound `(A.starMPinv M).starMOpNorm M ≤ √2` across all `M ∈ Matrix.orthogonalGroup (Fin 2) ℝ`.
* `Papers.«arxiv-2406.06942».angleReducedObj`,
  `Papers.«arxiv-2406.06942».half_norm_sq_starM_starMPinv_angleExampleTensor_eq_angleReducedObj`:
  closed-form univariate reduced objective `3 - 16 / (7 + cos (4 * θ))` of equation `(3.20)`.
* `Papers.«arxiv-2406.06942».contDiff_angleReducedObj`,
  `Papers.«arxiv-2406.06942».mem_Ico_and_angleReducedObj_eq_one_div_three_iff`,
  `Papers.«arxiv-2406.06942».mem_Ico_and_angleReducedObj_eq_one_iff`,
  `Papers.«arxiv-2406.06942».deriv_deriv_angleReducedObj`,
  `Papers.«arxiv-2406.06942».abs_deriv_deriv_angleReducedObj_le_ten`: smoothness, `π / 2`
  periodicity, sharp range `[1 / 3, 1]`, characterization of the four global minima `n * π / 4`
  (`n = 1, 3, 5, 7`) and four global maxima `n * π / 4` (`n = 0, 2, 4, 6`) in `[0, 2π)`, exact
  first and second derivatives, curvature `64 / 9` at `π / 4`, and global bound `|φ̄''(θ)| ≤ 10`.
* `Papers.«arxiv-2406.06942».half_norm_sq_starM_starMPinv_syntheticModel_eq_zero`,
  `Papers.«arxiv-2406.06942».half_norm_sq_starM_starMPinv_noisySyntheticModel_le`,
  `Papers.«arxiv-2406.06942».slopeInterceptDesignHat`,
  `Papers.«arxiv-2406.06942».slopeInterceptObsHat`: synthetic transform-domain linear regression
  zero-residual optimality `Φ̄_reg(M_true) = 0` (Example 3.4), `1`D slope-intercept specialization
  `(3.21)`–`(3.22)`, and Appendix I `O(η²)` noisy spatial-perturbation bound.

## Source correspondence

* `Newman_OptimalTensorAlgebras_ArXiv.tex` (`arXiv:2406.06942`):
  * Section 3.6 Example 3.3 (`\label{exam:nonconvergence}`, eqs. `(3.19)`–`(3.20)`
    `\label{eq:angleObjFctn}`, Figure 4, lines 616–655): `angleExampleTensorA`,
    `angleExampleTensorB`, `angleReducedObj`,
    `half_norm_sq_starM_starMPinv_angleExampleTensor_eq_angleReducedObj`, and landscape theorems.
    Note: line 617 writes `A ∈ ℝ^{3 × 1 × 2}` in prose for the `3 × 2 × 2` frontal slices displayed
    on lines 619–624.
  * Section 3.6 Example 3.4 (`\label{exam:varproAD}`, eqs. `(3.21)`–`(3.23)`, Figure 5,
    lines 659–691): `starM_syntheticModel_eq`,
    `half_norm_sq_starM_starMPinv_syntheticModel_eq_zero`, `slopeInterceptDesignHat`,
    `slopeInterceptParamHat`, `slopeInterceptObsHat`, and
    `half_norm_sq_starM_starMPinv_slopeIntercept_eq_zero`.
* `sections/04_01_geometric_intuition.tex`, Appendix I
  (`\label{sec:leastSquares}`, lines 6–9 and 82): `norm_starM_starMPinv_noisySyntheticModel_le`,
  `half_norm_sq_starM_starMPinv_noisySyntheticModel_le`,
  `half_norm_sq_starM_starMPinv_noisySyntheticModel_isMinOn_le`, and
  `half_norm_sq_starM_starMPinv_noisySlopeIntercept_le`.

-/

@[expose] public section

namespace Papers.arxiv_2406_06942

open TubalTensor TubalTensor.TubalArray Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Example 3.3 (`\label{exam:nonconvergence}`): Tensors, Conditioning, and `(3.20)` -/

/-- Concrete `3 × 2 × 2` design tensor with frontal slices `[[1, 0], [0, 1], [0, 0]]` and
`[[0, 0], [1, 0], [0, 1]]`. -/
def angleExampleTensorA : TubalArray (Fin 3) (Fin 2) (Fin 2) ℝ :=
  ofFrontalSlices
    ![Matrix.of ![![1, 0], ![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0], ![0, 1]]]

theorem angleExampleTensorA_def :
    angleExampleTensorA =
      ofFrontalSlices
        ![Matrix.of ![![1, 0], ![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0], ![0, 1]]] := rfl

@[simp] theorem frontalSlice_zero_angleExampleTensorA :
    angleExampleTensorA.frontalSlice 0 = Matrix.of ![![1, 0], ![0, 1], ![0, 0]] := rfl

@[simp] theorem frontalSlice_one_angleExampleTensorA :
    angleExampleTensorA.frontalSlice 1 = Matrix.of ![![0, 0], ![1, 0], ![0, 1]] := rfl

/-- Concrete `3 × 1 × 2` constant all-ones observation tensor. -/
def angleExampleTensorB : TubalArray (Fin 3) (Fin 1) (Fin 2) ℝ := fun _ _ _ ↦ 1

theorem angleExampleTensorB_def :
    angleExampleTensorB = (fun _ _ _ ↦ (1 : ℝ)) := rfl

@[simp] theorem angleExampleTensorB_apply (r : Fin 3) (c : Fin 1) (k : Fin 2) :
    angleExampleTensorB r c k = 1 := rfl

@[simp] theorem frontalSlice_angleExampleTensorB (k : Fin 2) :
    angleExampleTensorB.frontalSlice k = Matrix.of ![![1], ![1], ![1]] := by
  ext r c; fin_cases r <;> fin_cases c <;> rfl

/-- Explicit `i`-th transform-domain frontal slice of `angleExampleTensorA` under any `2 × 2`
matrix `M`: `[[M i 0, 0], [M i 1, M i 0], [0, M i 1]]`. -/
theorem frontalSlice_mode3Prod_angleExampleTensorA (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    (angleExampleTensorA.mode3Prod M).frontalSlice i =
      Matrix.of ![![M i 0, 0], ![M i 1, M i 0], ![0, M i 1]] := by
  rw [frontalSlice_mode3Prod, Fin.sum_univ_two, frontalSlice_zero_angleExampleTensorA,
    frontalSlice_one_angleExampleTensorA]
  ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma orth2_row_sum_sq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (i : Fin 2) :
    M i 0 ^ 2 + M i 1 ^ 2 = 1 := by
  have hMMt : (M * Mᵀ) i i = (1 : Matrix (Fin 2) (Fin 2) ℝ) i i :=
    congr_fun (congr_fun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hM) i) i
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_eq,
    sq] using hMMt

/-- For every `M ∈ Matrix.orthogonalGroup (Fin 2) ℝ` and `i : Fin 2`, the Gram matrix of the `i`-th
transform frontal slice of `angleExampleTensorA` equals `[[1, c * s], [c * s, 1]]` where
`c = M i 0` and `s = M i 1`. -/
theorem transpose_mul_self_frontalSlice_mode3Prod_angleExampleTensorA
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (i : Fin 2) :
    ((angleExampleTensorA.mode3Prod M).frontalSlice i)ᵀ *
        (angleExampleTensorA.mode3Prod M).frontalSlice i =
      Matrix.of ![![1, M i 0 * M i 1], ![M i 0 * M i 1, 1]] := by
  have hrow := orth2_row_sum_sq hM i
  rw [frontalSlice_mode3Prod_angleExampleTensorA]
  ext r c
  fin_cases r <;> fin_cases c
  · simp only [Fin.isValue, Fin.zero_eta, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linear_combination hrow
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  · simp only [Fin.isValue, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linear_combination hrow

/-- Determinant of the `i`-th transform Gram matrix of `angleExampleTensorA`:
`1 - (M i 0 * M i 1) ^ 2`. -/
theorem det_transpose_mul_self_frontalSlice_mode3Prod_angleExampleTensorA
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (i : Fin 2) :
    (((angleExampleTensorA.mode3Prod M).frontalSlice i)ᵀ *
        (angleExampleTensorA.mode3Prod M).frontalSlice i).det =
      1 - (M i 0 * M i 1) ^ 2 := by
  rw [transpose_mul_self_frontalSlice_mode3Prod_angleExampleTensorA hM i, Matrix.det_fin_two]
  simp [sq]

/-- Uniform determinant lower bound `3 / 4 ≤ det(Â_iᵀ Â_i)` for every
`M ∈ Matrix.orthogonalGroup (Fin 2) ℝ` and `i : Fin 2`. -/
theorem three_div_four_le_det_transpose_mul_self_frontalSlice_mode3Prod_angleExampleTensorA
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (i : Fin 2) :
    (3 / 4 : ℝ) ≤
      (((angleExampleTensorA.mode3Prod M).frontalSlice i)ᵀ *
        (angleExampleTensorA.mode3Prod M).frontalSlice i).det := by
  have hrow := orth2_row_sum_sq hM i
  rw [det_transpose_mul_self_frontalSlice_mode3Prod_angleExampleTensorA hM i]
  nlinarith [sq_nonneg (M i 0 ^ 2 - M i 1 ^ 2)]

/-- `Aᵀ ⋆_M A` is `⋆_M`-invertible for `angleExampleTensorA` across all
`M ∈ Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem isStarMInvertible_transpose_starM_self_angleExampleTensorA
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    (angleExampleTensorA.transpose.starM angleExampleTensorA M).IsStarMInvertible M := by
  have hMdet : IsUnit M.det :=
    Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hM)
  rw [isStarMInvertible_iff_isUnit_det hMdet]
  intro i
  rw [frontalSlice_mode3Prod_starM _ _ hMdet, ← transpose_mode3Prod, frontalSlice_transpose]
  have hle :=
    three_div_four_le_det_transpose_mul_self_frontalSlice_mode3Prod_angleExampleTensorA hM i
  exact isUnit_iff_ne_zero.mpr (by linarith)

/-- `angleExampleTensorA` has full `⋆_M`-implicit rank `4` for every
`M ∈ Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem implicitRank_angleExampleTensorA {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    angleExampleTensorA.implicitRank M = 4 := by
  have hMdet : IsUnit M.det :=
    Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hM)
  have h := (isStarMInvertible_transpose_starM_self_iff_implicitRank_eq angleExampleTensorA
    hMdet).mp (isStarMInvertible_transpose_starM_self_angleExampleTensorA hM)
  simpa using h

/-- Uniform `⋆_M`-pseudoinverse operator norm bound `(A.starMPinv M).starMOpNorm M ≤ √2` for
`angleExampleTensorA` across all `M ∈ Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem starMOpNorm_starMPinv_angleExampleTensorA_le {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    (angleExampleTensorA.starMPinv M).starMOpNorm M ≤ Real.sqrt 2 := by
  have hMdet : IsUnit M.det :=
    Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hM)
  refine (starMOpNorm_le_iff (Real.sqrt_nonneg 2)).mpr fun i ↦ ?_
  rw [frontalSlice_mode3Prod_starMPinv angleExampleTensorA hMdet i]
  let Z := (angleExampleTensorA.mode3Prod M).frontalSlice i
  let L := Z.pinv.toEuclideanLin.toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg 2) fun u ↦ ?_
  let w : Fin 2 → ℝ := Z.pinv *ᵥ u.ofLp
  have hnorm_eq : (Zᵀ * Z) *ᵥ w = Zᵀ *ᵥ u.ofLp := by
    simpa only [w, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_mul_self_mulVec_pinv Z u.ofLp
  have horth_dot : dotProduct (Z *ᵥ w) (u.ofLp - Z *ᵥ w) = 0 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, hnorm_eq, sub_self, zero_dotProduct]
  have hpyth : (∑ r : Fin 3, (Z *ᵥ w) r ^ 2) ≤ ∑ r : Fin 3, u.ofLp r ^ 2 := by
    have hsplit : ∑ r : Fin 3, u.ofLp r ^ 2 =
        (∑ r : Fin 3, (Z *ᵥ w) r ^ 2) + (∑ r : Fin 3, (u.ofLp r - (Z *ᵥ w) r) ^ 2) +
          2 * dotProduct (Z *ᵥ w) (u.ofLp - Z *ᵥ w) := by
      simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three]; ring
    have hnn : 0 ≤ ∑ r : Fin 3, (u.ofLp r - (Z *ᵥ w) r) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hZw_lower : (1 / 2 : ℝ) * (w 0 ^ 2 + w 1 ^ 2) ≤ ∑ r : Fin 3, (Z *ᵥ w) r ^ 2 := by
    have hrow := orth2_row_sum_sq hM i
    have hZw : ∑ r : Fin 3, (Z *ᵥ w) r ^ 2 =
        (M i 0 * w 0) ^ 2 + (M i 1 * w 0 + M i 0 * w 1) ^ 2 + (M i 1 * w 1) ^ 2 := by
      simp [Z, frontalSlice_mode3Prod_angleExampleTensorA, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_three]
    rw [hZw]
    have hdiff : ((M i 0 * w 0) ^ 2 + (M i 1 * w 0 + M i 0 * w 1) ^ 2 + (M i 1 * w 1) ^ 2) -
        (1 / 2 : ℝ) * (w 0 ^ 2 + w 1 ^ 2) =
        (1 / 4 : ℝ) * (M i 0 + M i 1) ^ 2 * (w 0 + w 1) ^ 2 +
          (1 / 4 : ℝ) * (M i 0 - M i 1) ^ 2 * (w 0 - w 1) ^ 2 := by
      linear_combination (w 0 ^ 2 + w 1 ^ 2) / 2 * hrow
    nlinarith [sq_nonneg ((M i 0 + M i 1) * (w 0 + w 1)),
      sq_nonneg ((M i 0 - M i 1) * (w 0 - w 1))]
  have hLw_sq : ‖L u‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [L, w, Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
  have hu_sq : ‖u‖ ^ 2 = ∑ r : Fin 3, u.ofLp r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num), hLw_sq,
    hu_sq]
  linarith

/-- Univariate reduced objective `φ̄(θ) = 3 - 16 / (7 + cos (4 * θ))` along planar rotations. -/
noncomputable def angleReducedObj (θ : ℝ) : ℝ :=
  3 - 16 / (7 + Real.cos (4 * θ))

theorem angleReducedObj_def (θ : ℝ) :
    angleReducedObj θ = 3 - 16 / (7 + Real.cos (4 * θ)) := rfl

private noncomputable def planarRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

private lemma planarRot_mem_orthogonalGroup (θ : ℝ) :
    planarRot θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarRot, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

private lemma norm_sq_frontalSlice_angleExample_residual {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    let X := (angleExampleTensorA.starMPinv M).starM angleExampleTensorB M
    ∀ i : Fin 2,
      ‖((angleExampleTensorA.starM X M - angleExampleTensorB).mode3Prod M).frontalSlice i‖ ^ 2 =
        (1 + 2 * M i 0 * M i 1) * (1 - M i 0 * M i 1) / (1 + M i 0 * M i 1) := by
  have hMdet : IsUnit M.det :=
    Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hM)
  let cand : TubalArray (Fin 2) (Fin 1) (Fin 2) ℝ :=
    (ofFrontalSlices fun i ↦
      ((1 + 2 * M i 0 * M i 1) / (1 + M i 0 * M i 1)) • Matrix.of ![![1], ![1]]).mode3Prod M⁻¹
  have hcand_slice : ∀ i : Fin 2, (cand.mode3Prod M).frontalSlice i =
      ((1 + 2 * M i 0 * M i 1) / (1 + M i 0 * M i 1)) • Matrix.of ![![1], ![1]] := fun i ↦ by
    rw [mode3Prod_mode3Prod, Matrix.mul_nonsing_inv M hMdet, mode3Prod_one,
      frontalSlice_ofFrontalSlices]
  have hden_pos : ∀ i : Fin 2, 0 < 1 + M i 0 * M i 1 := fun i ↦ by
    have hrow := orth2_row_sum_sq hM i
    nlinarith [sq_nonneg (M i 0 + M i 1)]
  have hcand_eq : cand = (angleExampleTensorA.starMPinv M).starM angleExampleTensorB M := by
    refine eq_starMPinv_starM_of_isStarMInvertible angleExampleTensorA angleExampleTensorB hMdet
      (isStarMInvertible_transpose_starM_self_angleExampleTensorA hM) ?_
    rw [← mode3Prod_inj hMdet]
    refine ext_frontalSlice fun i ↦ ?_
    have hrow := orth2_row_sum_sq hM i
    have hden_ne : 1 + M i 0 * M i 1 ≠ 0 := (hden_pos i).ne'
    rw [frontalSlice_mode3Prod_starM _ _ hMdet, frontalSlice_mode3Prod_starM _ _ hMdet,
      frontalSlice_mode3Prod_starM _ _ hMdet, ← transpose_mode3Prod, frontalSlice_transpose,
      transpose_mul_self_frontalSlice_mode3Prod_angleExampleTensorA hM i, hcand_slice i,
      frontalSlice_mode3Prod_angleExampleTensorA, frontalSlice_mode3Prod, Fin.sum_univ_two,
      frontalSlice_angleExampleTensorB, frontalSlice_angleExampleTensorB]
    ext r c; fin_cases c
    fin_cases r
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      field_simp
      linear_combination -hrow
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_two,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      field_simp
      grind
  intro X i
  have hX : X = cand := hcand_eq.symm
  have hrow := orth2_row_sum_sq hM i
  have hsub_m3 : (angleExampleTensorA.starM cand M - angleExampleTensorB).mode3Prod M =
      (angleExampleTensorA.starM cand M).mode3Prod M - angleExampleTensorB.mode3Prod M :=
    (mode3ProdLinearMap M).map_sub _ _
  rw [hX, hsub_m3, frontalSlice_sub,
    frontalSlice_mode3Prod_starM _ _ hMdet, frontalSlice_mode3Prod_angleExampleTensorA,
    hcand_slice i, frontalSlice_mode3Prod, Fin.sum_univ_two, frontalSlice_angleExampleTensorB,
    frontalSlice_angleExampleTensorB, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Fin.sum_univ_one,
    Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  field_simp
  grind

/-- Sharpness of the uniform `√2` pseudoinverse operator norm bound on `angleExampleTensorA` at
`planarRot (π / 4)`. -/
theorem starMOpNorm_starMPinv_angleExampleTensorA_pi_div_four :
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![Real.cos (Real.pi / 4), -Real.sin (Real.pi / 4)],
                  ![Real.sin (Real.pi / 4), Real.cos (Real.pi / 4)]]
    (angleExampleTensorA.starMPinv Q).starMOpNorm Q = Real.sqrt 2 := by
  intro Q
  have hQ_eq : Q = planarRot (Real.pi / 4) := rfl
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := hQ_eq ▸ planarRot_mem_orthogonalGroup _
  have hMdet : IsUnit Q.det :=
    Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hQ)
  refine le_antisymm (starMOpNorm_starMPinv_angleExampleTensorA_le hQ) ?_
  have hle := opNorm_frontalSlice_mode3Prod_le_starMOpNorm (angleExampleTensorA.starMPinv Q) Q 1
  rw [frontalSlice_mode3Prod_starMPinv angleExampleTensorA hMdet 1] at hle
  let Z := (angleExampleTensorA.mode3Prod Q).frontalSlice 1
  let L := Z.pinv.toEuclideanLin.toContinuousLinearMap
  let w : Fin 2 → ℝ := ![1, -1]
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Z *ᵥ w)
  have hZ_inj : Function.Injective Z.mulVec := by
    rw [← Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isUnit_iff_isUnit_det]
    have hdet :=
      three_div_four_le_det_transpose_mul_self_frontalSlice_mode3Prod_angleExampleTensorA hQ 1
    exact isUnit_iff_ne_zero.mpr (by linarith)
  have hpinv_Zw : Z.pinv *ᵥ (Z *ᵥ w) = w := by
    have hunit : IsUnit (Zᵀ * Z) := by
      rwa [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective]
    have hdet : IsUnit (Zᵀ * Z).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [Matrix.pinv_eq_of_mulVec_injective hZ_inj, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hu_norm : ‖u‖ = 1 := by
    refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg u])
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [u, Z, Q, w, frontalSlice_mode3Prod_angleExampleTensorA,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.norm_eq_abs, sq_abs]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq2]
  have hLu_norm : ‖L u‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [Real.sq_sqrt (by norm_num), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hLu : (L u).ofLp = w := by simp [L, u, Matrix.toLpLin_apply, hpinv_Zw]
    rw [hLu]; simp [w]; norm_num
  have hbound := L.le_opNorm u
  rw [hLu_norm, hu_norm, mul_one] at hbound
  exact hbound.trans hle

/-- **Exact univariate reduced objective formula**: for every angle
`θ : ℝ` and planar rotation `Q = [[cos θ, -sin θ], [sin θ, cos θ]]`,
`(1 / 2) * ‖A ⋆_Q (A^† ⋆_Q B) - B‖_F^2 = 3 - 16 / (7 + cos (4 * θ))`. -/
theorem half_norm_sq_starM_starMPinv_angleExampleTensor_eq_angleReducedObj (θ : ℝ) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
    (1 / 2 : ℝ) *
        ‖angleExampleTensorA.starM
            ((angleExampleTensorA.starMPinv Q).starM angleExampleTensorB Q) Q -
          angleExampleTensorB‖ ^ 2 =
      angleReducedObj θ := by
  intro Q
  have hQ_eq : Q = planarRot θ := rfl
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := hQ_eq ▸ planarRot_mem_orthogonalGroup θ
  have hQcols : Q.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hQ)
  let R :=
    angleExampleTensorA.starM
      ((angleExampleTensorA.starMPinv Q).starM angleExampleTensorB Q) Q - angleExampleTensorB
  rw [← norm_mode3Prod_of_isOrthonormalCols hQcols R, norm_sq_eq_sum_frontalSlice,
    Fin.sum_univ_two, norm_sq_frontalSlice_angleExample_residual hQ 0,
    norm_sq_frontalSlice_angleExample_residual hQ 1, angleReducedObj_def]
  have hcos4 : Real.cos (4 * θ) = 1 - 8 * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by
    have h4 : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
    rw [h4, Real.cos_two_mul, Real.cos_two_mul]
    linear_combination 8 * Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq θ
  have hden0 : 0 < 1 - Real.cos θ * Real.sin θ := by
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ - Real.sin θ)]
  have hden1 : 0 < 1 + Real.sin θ * Real.cos θ := by
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ + Real.sin θ)]
  have hden4 : 0 < 7 + (1 - 8 * Real.cos θ ^ 2 * Real.sin θ ^ 2) := by
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ ^ 2 - Real.sin θ ^ 2)]
  simp only [Q, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hcos4]
  field_simp (disch := linarith)
  ring

/-! ### 2. Landscape, Extrema, and Derivatives of `angleReducedObj` (Example 3.3 & Figure 4) -/

private lemma seven_add_cos_pos (x : ℝ) : 0 < 7 + Real.cos x := by
  linarith [Real.neg_one_le_cos x]

private lemma seven_add_cos_ne_zero (x : ℝ) : 7 + Real.cos x ≠ 0 :=
  (seven_add_cos_pos x).ne'

/-- `angleReducedObj` is `C^∞` (indeed `ContDiff ℝ ⊤`) on all of `ℝ`. -/
theorem contDiff_angleReducedObj : ContDiff ℝ ⊤ angleReducedObj := by
  unfold angleReducedObj
  refine contDiff_const.sub (contDiff_const.div ?_ fun θ ↦ seven_add_cos_ne_zero (4 * θ))
  exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- `angleReducedObj` is `(π / 2)`-periodic. -/
theorem angleReducedObj_periodic : Function.Periodic angleReducedObj (Real.pi / 2) := fun θ ↦ by
  simp only [angleReducedObj_def]
  have h4 : 4 * (θ + Real.pi / 2) = 4 * θ + 2 * Real.pi := by ring
  rw [h4, Real.cos_add_two_pi]

@[simp] theorem angleReducedObj_add_pi_div_two (θ : ℝ) :
    angleReducedObj (θ + Real.pi / 2) = angleReducedObj θ :=
  angleReducedObj_periodic θ

/-- Sharp global range bounds `1 / 3 ≤ angleReducedObj θ ≤ 1` for all `θ : ℝ`. -/
theorem angleReducedObj_bounds (θ : ℝ) :
    1 / 3 ≤ angleReducedObj θ ∧ angleReducedObj θ ≤ 1 := by
  have hpos := seven_add_cos_pos (4 * θ)
  have hlow := Real.neg_one_le_cos (4 * θ)
  have hhigh := Real.cos_le_one (4 * θ)
  rw [angleReducedObj_def]
  constructor
  · have hdiv : 16 / (7 + Real.cos (4 * θ)) ≤ 8 / 3 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
    linarith
  · have hdiv : (2 : ℝ) ≤ 16 / (7 + Real.cos (4 * θ)) := by
      rw [le_div_iff₀ hpos]; linarith
    linarith

/-- `angleReducedObj θ = 1 / 3` iff `Real.cos (4 * θ) = -1`. -/
theorem angleReducedObj_eq_one_div_three_iff (θ : ℝ) :
    angleReducedObj θ = 1 / 3 ↔ Real.cos (4 * θ) = -1 := by
  have hne := seven_add_cos_ne_zero (4 * θ)
  rw [angleReducedObj_def]
  constructor <;> intro h
  · field_simp [hne] at h; linarith
  · rw [h]; norm_num

/-- `angleReducedObj θ = 1` iff `Real.cos (4 * θ) = 1`. -/
theorem angleReducedObj_eq_one_iff (θ : ℝ) :
    angleReducedObj θ = 1 ↔ Real.cos (4 * θ) = 1 := by
  have hne := seven_add_cos_ne_zero (4 * θ)
  rw [angleReducedObj_def]
  constructor <;> intro h
  · field_simp [hne] at h; linarith
  · rw [h]; norm_num

/-- On `[0, 2π)`, `angleReducedObj` attains its global minimum value `1 / 3` precisely at the four
odd multiples `n * π / 4` (`n = 1, 3, 5, 7`). -/
theorem mem_Ico_and_angleReducedObj_eq_one_div_three_iff (θ : ℝ) :
    (θ ∈ Set.Ico 0 (2 * Real.pi) ∧ angleReducedObj θ = 1 / 3) ↔
      θ ∈ ({Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4, 7 * Real.pi / 4} : Set ℝ) := by
  have hpi := Real.pi_pos
  have hneg : Real.cos (4 * θ) = -1 ↔ Real.cos (4 * θ - Real.pi) = 1 := by
    rw [Real.cos_sub_pi]; constructor <;> intro h <;> linarith
  rw [angleReducedObj_eq_one_div_three_iff, hneg, Real.cos_eq_one_iff]
  simp only [Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h2pi⟩, k, hk⟩
    have hk_low : (0 : ℝ) ≤ 1 + 2 * (k : ℝ) := by nlinarith [hk]
    have hk_high : 1 + 2 * (k : ℝ) < 8 := by nlinarith [hk]
    have hk_int0 : (0 : ℤ) ≤ 1 + 2 * k := by exact_mod_cast hk_low
    have hk_int8 : 1 + 2 * k < 8 := by exact_mod_cast hk_high
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · left; push_cast at hk; linarith
    · right; left; push_cast at hk; linarith
    · right; right; left; push_cast at hk; linarith
    · right; right; right; push_cast at hk; linarith
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨by positivity, by linarith⟩, 0, by push_cast; ring⟩
    · exact ⟨⟨by positivity, by linarith⟩, 1, by push_cast; ring⟩
    · exact ⟨⟨by positivity, by linarith⟩, 2, by push_cast; ring⟩
    · exact ⟨⟨by positivity, by linarith⟩, 3, by push_cast; ring⟩

/-- Each of the four points `π / 4`, `3π / 4`, `5π / 4`, `7π / 4` is a global minimizer of
`angleReducedObj` on `Set.univ`. -/
theorem isMinOn_angleReducedObj_of_mem_minima {θ : ℝ}
    (hθ : θ ∈ ({Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4, 7 * Real.pi / 4} : Set ℝ)) :
    IsMinOn angleReducedObj Set.univ θ := by
  have hval : angleReducedObj θ = 1 / 3 :=
    ((mem_Ico_and_angleReducedObj_eq_one_div_three_iff θ).mpr hθ).2
  rw [isMinOn_iff]
  intro x _
  rw [hval]
  exact (angleReducedObj_bounds x).1

/-- On `[0, 2π)`, `angleReducedObj` attains its global maximum value `1` precisely at the four
even multiples `n * π / 4` (`n = 0, 2, 4, 6`, i.e. `0, π / 2, π, 3π / 2`). -/
theorem mem_Ico_and_angleReducedObj_eq_one_iff (θ : ℝ) :
    (θ ∈ Set.Ico 0 (2 * Real.pi) ∧ angleReducedObj θ = 1) ↔
      θ ∈ ({0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ) := by
  have hpi := Real.pi_pos
  rw [angleReducedObj_eq_one_iff, Real.cos_eq_one_iff]
  simp only [Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h2pi⟩, k, hk⟩
    have hk_low : (0 : ℝ) ≤ 2 * (k : ℝ) := by nlinarith [hk]
    have hk_high : 2 * (k : ℝ) < 8 := by nlinarith [hk]
    have hk_int0 : (0 : ℤ) ≤ 2 * k := by exact_mod_cast hk_low
    have hk_int8 : 2 * k < 8 := by exact_mod_cast hk_high
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl
    · left; push_cast at hk; linarith
    · right; left; push_cast at hk; linarith
    · right; right; left; push_cast at hk; linarith
    · right; right; right; push_cast at hk; linarith
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨le_rfl, by positivity⟩, 0, by push_cast; ring⟩
    · exact ⟨⟨by positivity, by linarith⟩, 1, by push_cast; ring⟩
    · exact ⟨⟨by positivity, by linarith⟩, 2, by push_cast; ring⟩
    · exact ⟨⟨by positivity, by linarith⟩, 3, by push_cast; ring⟩

/-- Each of the four points `0`, `π / 2`, `π`, `3π / 2` is a global maximizer of
`angleReducedObj` on `Set.univ`. -/
theorem isMaxOn_angleReducedObj_of_mem_maxima {θ : ℝ}
    (hθ : θ ∈ ({0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Set ℝ)) :
    IsMaxOn angleReducedObj Set.univ θ := by
  have hval : angleReducedObj θ = 1 :=
    ((mem_Ico_and_angleReducedObj_eq_one_iff θ).mpr hθ).2
  rw [isMaxOn_iff]
  intro x _
  rw [hval]
  exact (angleReducedObj_bounds x).2

/-- First derivative of `angleReducedObj`:
`HasDerivAt angleReducedObj (-64 * sin (4 * θ) / (7 + cos (4 * θ)) ^ 2) θ`. -/
theorem hasDerivAt_angleReducedObj (θ : ℝ) :
    HasDerivAt angleReducedObj (-64 * Real.sin (4 * θ) / (7 + Real.cos (4 * θ)) ^ 2) θ := by
  have h4 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 θ :=
    ((hasDerivAt_id θ).const_mul (4 : ℝ)).congr_deriv (mul_one 4)
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (4 * x)) (-Real.sin (4 * θ) * 4) θ :=
    (Real.hasDerivAt_cos (4 * θ)).comp θ h4
  have hden : HasDerivAt (fun x : ℝ ↦ 7 + Real.cos (4 * x)) (-Real.sin (4 * θ) * 4) θ :=
    hcos.const_add (7 : ℝ)
  have hdiv : HasDerivAt (fun x : ℝ ↦ 16 / (7 + Real.cos (4 * x)))
      (64 * Real.sin (4 * θ) / (7 + Real.cos (4 * θ)) ^ 2) θ := by
    refine ((hasDerivAt_const θ (16 : ℝ)).div hden
      (seven_add_cos_ne_zero (4 * θ))).congr_deriv ?_
    ring
  refine ((hasDerivAt_const θ (3 : ℝ)).sub hdiv).congr_deriv ?_
  ring

/-- Closed-form first derivative `deriv angleReducedObj θ`. -/
theorem deriv_angleReducedObj (θ : ℝ) :
    deriv angleReducedObj θ = -64 * Real.sin (4 * θ) / (7 + Real.cos (4 * θ)) ^ 2 :=
  (hasDerivAt_angleReducedObj θ).deriv

/-- Second derivative of `angleReducedObj`:
`256 * (cos (4 * θ) ^ 2 - 7 * cos (4 * θ) - 2) / (7 + cos (4 * θ)) ^ 3`. -/
theorem hasDerivAt_deriv_angleReducedObj (θ : ℝ) :
    HasDerivAt (deriv angleReducedObj)
      (256 * (Real.cos (4 * θ) ^ 2 - 7 * Real.cos (4 * θ) - 2) /
        (7 + Real.cos (4 * θ)) ^ 3) θ := by
  have hfun : deriv angleReducedObj =
      fun x : ℝ ↦ (-64 * Real.sin (4 * x)) / (7 + Real.cos (4 * x)) ^ 2 :=
    funext deriv_angleReducedObj
  rw [hfun]
  have h4 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 θ :=
    ((hasDerivAt_id θ).const_mul (4 : ℝ)).congr_deriv (mul_one 4)
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (4 * x)) (Real.cos (4 * θ) * 4) θ :=
    (Real.hasDerivAt_sin (4 * θ)).comp θ h4
  have hnum : HasDerivAt (fun x : ℝ ↦ -64 * Real.sin (4 * x)) (-256 * Real.cos (4 * θ)) θ :=
    (hsin.const_mul (-64 : ℝ)).congr_deriv (by ring)
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (4 * x)) (-Real.sin (4 * θ) * 4) θ :=
    (Real.hasDerivAt_cos (4 * θ)).comp θ h4
  have hbase : HasDerivAt (fun x : ℝ ↦ 7 + Real.cos (4 * x)) (-Real.sin (4 * θ) * 4) θ :=
    hcos.const_add (7 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ (7 + Real.cos (4 * x)) ^ 2)
      (-8 * (7 + Real.cos (4 * θ)) * Real.sin (4 * θ)) θ :=
    (hbase.pow 2).congr_deriv (by ring)
  have hne : 7 + Real.cos (4 * θ) ≠ 0 := seven_add_cos_ne_zero (4 * θ)
  refine (hnum.div hden (pow_ne_zero 2 hne)).congr_deriv ?_
  field_simp [hne]
  linear_combination -512 * Real.cos_sq_add_sin_sq (4 * θ)

/-- Closed-form second derivative `deriv (deriv angleReducedObj) θ`. -/
theorem deriv_deriv_angleReducedObj (θ : ℝ) :
    deriv (deriv angleReducedObj) θ =
      256 * (Real.cos (4 * θ) ^ 2 - 7 * Real.cos (4 * θ) - 2) /
        (7 + Real.cos (4 * θ)) ^ 3 :=
  (hasDerivAt_deriv_angleReducedObj θ).deriv

/-- Positive curvature `φ̄''(π / 4) = 64 / 9` at the local minimum `θ = π / 4`. -/
theorem deriv_deriv_angleReducedObj_pi_div_four :
    deriv (deriv angleReducedObj) (Real.pi / 4) = 64 / 9 := by
  rw [deriv_deriv_angleReducedObj]
  have h4 : (4 : ℝ) * (Real.pi / 4) = Real.pi := by ring
  rw [h4, Real.cos_pi]
  norm_num

/-- Negative curvature `φ̄''(0) = -4` at the local maximum `θ = 0`. -/
theorem deriv_deriv_angleReducedObj_zero :
    deriv (deriv angleReducedObj) 0 = -4 := by
  rw [deriv_deriv_angleReducedObj]
  simp only [mul_zero, Real.cos_zero]
  norm_num

/-- Sharp global second-derivative range `-4 ≤ φ̄''(θ) ≤ 64 / 9` for all `θ : ℝ`. -/
theorem deriv_deriv_angleReducedObj_bounds (θ : ℝ) :
    -4 ≤ deriv (deriv angleReducedObj) θ ∧ deriv (deriv angleReducedObj) θ ≤ 64 / 9 := by
  rw [deriv_deriv_angleReducedObj]
  let t := Real.cos (4 * θ)
  have ht_low : -1 ≤ t := Real.neg_one_le_cos (4 * θ)
  have ht_high : t ≤ 1 := Real.cos_le_one (4 * θ)
  have hpos3 : 0 < (7 + t) ^ 3 := pow_pos (seven_add_cos_pos (4 * θ)) 3
  constructor
  · rw [le_div_iff₀ hpos3]
    have hfac : 256 * (t ^ 2 - 7 * t - 2) - (-4) * (7 + t) ^ 3 =
        4 * (1 - t) * (128 + 86 * (1 - t) + (1 - t ^ 2)) := by ring
    nlinarith [sq_nonneg t]
  · rw [div_le_div_iff₀ hpos3 (by norm_num)]
    have hfac : 64 * (7 + t) ^ 3 - 256 * (t ^ 2 - 7 * t - 2) * 9 =
        64 * (1 + t) * ((t - 8) ^ 2 + 351) := by ring
    nlinarith [sq_nonneg (t - 8)]

/-- Global second-derivative bound `|φ̄''(θ)| ≤ 10` for `angleReducedObj`. -/
theorem abs_deriv_deriv_angleReducedObj_le_ten (θ : ℝ) :
    |deriv (deriv angleReducedObj) θ| ≤ 10 := by
  obtain ⟨hlow, hhigh⟩ := deriv_deriv_angleReducedObj_bounds θ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 3. Example 3.4 (`\label{exam:varproAD}`) & Appendix I: Synthetic `t`-Linear Regression -/

/-- Transform-domain generative identity: for `MTrue ∈ Matrix.orthogonalGroup n₃ ℝ`,
`(Â ×₃ MTrueᵀ) ⋆_{MTrue} (X̂ ×₃ MTrueᵀ) = (Â ⊙ X̂) ×₃ MTrueᵀ`. -/
theorem starM_syntheticModel_eq {n₁ p n₂ n₃ : Type*} [Fintype p] [Fintype n₃] [DecidableEq n₃]
    (AHat : TubalArray n₁ p n₃ ℝ) (XHat : TubalArray p n₂ n₃ ℝ)
    {MTrue : Matrix n₃ n₃ ℝ} (hM : MTrue ∈ Matrix.orthogonalGroup n₃ ℝ) :
    (AHat.mode3Prod MTrueᵀ).starM (XHat.mode3Prod MTrueᵀ) MTrue =
      (AHat.facewiseProd XHat).mode3Prod MTrueᵀ := by
  have hMMt : MTrue * MTrueᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n₃ ℝ).mp hM
  rw [starM_eq_starMOrth _ _ hM, starMOrth_def, mode3Prod_mode3Prod, mode3Prod_mode3Prod, hMMt,
    mode3Prod_one, mode3Prod_one]

section SyntheticLinearModel
variable {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₂] [Fintype n₃] [DecidableEq n₃]

/-- **Zero-residual optimality at `MTrue`**: for synthetic spatial tensors `A = Â ×₃ MTrueᵀ` and
`B = (Â ⊙ X̂) ×₃ MTrueᵀ` with `MTrue ∈ Matrix.orthogonalGroup n₃ ℝ`, the reduced regression
objective vanishes: `Φ̄_reg(MTrue) = 0`. -/
theorem half_norm_sq_starM_starMPinv_syntheticModel_eq_zero (AHat : TubalArray n₁ p n₃ ℝ)
    (XHat : TubalArray p n₂ n₃ ℝ) {MTrue : Matrix n₃ n₃ ℝ}
    (hM : MTrue ∈ Matrix.orthogonalGroup n₃ ℝ) :
    let A := AHat.mode3Prod MTrueᵀ
    let B := (AHat.facewiseProd XHat).mode3Prod MTrueᵀ
    (1 / 2 : ℝ) * ‖A.starM ((A.starMPinv MTrue).starM B MTrue) MTrue - B‖ ^ 2 = 0 := by
  intro A B
  have hle := norm_starM_starMPinv_sub_le A B (XHat.mode3Prod MTrueᵀ) hM
  rw [starM_syntheticModel_eq AHat XHat hM, sub_self, norm_zero] at hle
  have hzero : ‖A.starM ((A.starMPinv MTrue).starM B MTrue) MTrue - B‖ = 0 :=
    le_antisymm hle (norm_nonneg _)
  rw [hzero]; ring

/-- Residual norm bound for spatially perturbed synthetic `t`-linear regression: for
`A_η = A + η • NA` and `B_η = B + η • NB`,
`‖A_η ⋆_{MTrue} (A_η^† ⋆_{MTrue} B_η) - B_η‖ ≤ |η| * (‖NA‖ * ‖XHat‖ + ‖NB‖)`. -/
theorem norm_starM_starMPinv_noisySyntheticModel_le (AHat : TubalArray n₁ p n₃ ℝ)
    (XHat : TubalArray p n₂ n₃ ℝ) (NA : TubalArray n₁ p n₃ ℝ) (NB : TubalArray n₁ n₂ n₃ ℝ)
    (η : ℝ) {MTrue : Matrix n₃ n₃ ℝ} (hM : MTrue ∈ Matrix.orthogonalGroup n₃ ℝ) :
    let A_η := AHat.mode3Prod MTrueᵀ + η • NA
    let B_η := (AHat.facewiseProd XHat).mode3Prod MTrueᵀ + η • NB
    ‖A_η.starM ((A_η.starMPinv MTrue).starM B_η MTrue) MTrue - B_η‖ ≤
      |η| * (‖NA‖ * ‖XHat‖ + ‖NB‖) := by
  intro A_η B_η
  let XTrue := XHat.mode3Prod MTrueᵀ
  have hMt_orth : (MTrueᵀ).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff n₃ ℝ).mp hM
  have hXnorm : ‖XTrue‖ = ‖XHat‖ := norm_mode3Prod_of_isOrthonormalCols hMt_orth XHat
  have hcancel : A_η.starM XTrue MTrue - B_η = η • (NA.starM XTrue MTrue - NB) := by
    dsimp only [A_η, B_η, XTrue]
    rw [add_starM, smul_starM, starM_syntheticModel_eq AHat XHat hM, smul_sub]
    abel
  calc ‖A_η.starM ((A_η.starMPinv MTrue).starM B_η MTrue) MTrue - B_η‖
      ≤ ‖A_η.starM XTrue MTrue - B_η‖ := norm_starM_starMPinv_sub_le A_η B_η XTrue hM
    _ = ‖η • (NA.starM XTrue MTrue - NB)‖ := by rw [hcancel]
    _ = |η| * ‖NA.starM XTrue MTrue - NB‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |η| * (‖NA.starM XTrue MTrue‖ + ‖NB‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg η)
    _ ≤ |η| * (‖NA‖ * ‖XTrue‖ + ‖NB‖) := by
        gcongr
        exact norm_starM_le NA XTrue hM
    _ = |η| * (‖NA‖ * ‖XHat‖ + ‖NB‖) := by rw [hXnorm]

/-- **`O(η²)` noisy spatial-perturbation bound at `MTrue`**:
for `A_η = A + η • NA` and `B_η = B + η • NB`,
`Φ̄_reg(MTrue) ≤ (1 / 2) * (‖NA‖ * ‖XHat‖ + ‖NB‖) ^ 2 * η ^ 2`. -/
theorem half_norm_sq_starM_starMPinv_noisySyntheticModel_le (AHat : TubalArray n₁ p n₃ ℝ)
    (XHat : TubalArray p n₂ n₃ ℝ) (NA : TubalArray n₁ p n₃ ℝ) (NB : TubalArray n₁ n₂ n₃ ℝ)
    (η : ℝ) {MTrue : Matrix n₃ n₃ ℝ} (hM : MTrue ∈ Matrix.orthogonalGroup n₃ ℝ) :
    let A_η := AHat.mode3Prod MTrueᵀ + η • NA
    let B_η := (AHat.facewiseProd XHat).mode3Prod MTrueᵀ + η • NB
    (1 / 2 : ℝ) * ‖A_η.starM ((A_η.starMPinv MTrue).starM B_η MTrue) MTrue - B_η‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖NA‖ * ‖XHat‖ + ‖NB‖) ^ 2 * η ^ 2 := by
  intro A_η B_η
  have hle := norm_starM_starMPinv_noisySyntheticModel_le AHat XHat NA NB η hM
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [mul_pow, sq_abs] at hsq
  linarith

/-- Any global minimizer `MOpt` of the noisy reduced regression objective over
`Matrix.orthogonalGroup n₃ ℝ` achieves optimal objective value bounded by
`(1 / 2) * (‖NA‖ * ‖XHat‖ + ‖NB‖) ^ 2 * η ^ 2`. -/
theorem half_norm_sq_starM_starMPinv_noisySyntheticModel_isMinOn_le (AHat : TubalArray n₁ p n₃ ℝ)
    (XHat : TubalArray p n₂ n₃ ℝ) (NA : TubalArray n₁ p n₃ ℝ) (NB : TubalArray n₁ n₂ n₃ ℝ)
    (η : ℝ) {MTrue MOpt : Matrix n₃ n₃ ℝ} (hM : MTrue ∈ Matrix.orthogonalGroup n₃ ℝ)
    (hOpt : IsMinOn
      (fun M : Matrix n₃ n₃ ℝ ↦
        let A_η := AHat.mode3Prod MTrueᵀ + η • NA
        let B_η := (AHat.facewiseProd XHat).mode3Prod MTrueᵀ + η • NB
        (1 / 2 : ℝ) * ‖A_η.starM ((A_η.starMPinv M).starM B_η M) M - B_η‖ ^ 2)
      (Matrix.orthogonalGroup n₃ ℝ) MOpt) :
    let A_η := AHat.mode3Prod MTrueᵀ + η • NA
    let B_η := (AHat.facewiseProd XHat).mode3Prod MTrueᵀ + η • NB
    (1 / 2 : ℝ) * ‖A_η.starM ((A_η.starMPinv MOpt).starM B_η MOpt) MOpt - B_η‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖NA‖ * ‖XHat‖ + ‖NB‖) ^ 2 * η ^ 2 :=
  (isMinOn_iff.mp hOpt MTrue hM).trans
    (half_norm_sq_starM_starMPinv_noisySyntheticModel_le AHat XHat NA NB η hM)

end SyntheticLinearModel

section SlopeInterceptDefs
variable {n₁ n₃ : Type*}

/-- Transform-domain `1`D slope-intercept design tensor `Â ∈ ℝ^{n₁ × 2 × n₃}` with
`(Â)_{r, 0, i} = 1` and `(Â)_{r, 1, i} = z i r`. -/
def slopeInterceptDesignHat (z : n₃ → n₁ → ℝ) : TubalArray n₁ (Fin 2) n₃ ℝ :=
  ofFrontalSlices fun i ↦ Matrix.of fun r ↦ ![1, z i r]

theorem slopeInterceptDesignHat_def (z : n₃ → n₁ → ℝ) :
    slopeInterceptDesignHat z = ofFrontalSlices fun i ↦ Matrix.of fun r ↦ ![1, z i r] := rfl

@[simp] theorem slopeInterceptDesignHat_apply_zero (z : n₃ → n₁ → ℝ) (r : n₁) (i : n₃) :
    slopeInterceptDesignHat z r 0 i = 1 := rfl

@[simp] theorem slopeInterceptDesignHat_apply_one (z : n₃ → n₁ → ℝ) (r : n₁) (i : n₃) :
    slopeInterceptDesignHat z r 1 i = z i r := rfl

/-- Transform-domain `2 × 1 × n₃` intercept-slope parameter tensor `X̂` with slice `i` equal to
`[[β i], [α i]]`. -/
def slopeInterceptParamHat (β α : n₃ → ℝ) : TubalArray (Fin 2) (Fin 1) n₃ ℝ :=
  ofFrontalSlices fun i ↦ Matrix.of ![![β i], ![α i]]

theorem slopeInterceptParamHat_def (β α : n₃ → ℝ) :
    slopeInterceptParamHat β α = ofFrontalSlices fun i ↦ Matrix.of ![![β i], ![α i]] := rfl

@[simp] theorem slopeInterceptParamHat_apply_zero (β α : n₃ → ℝ) (c : Fin 1) (i : n₃) :
    slopeInterceptParamHat β α 0 c i = β i := by
  fin_cases c; rfl

@[simp] theorem slopeInterceptParamHat_apply_one (β α : n₃ → ℝ) (c : Fin 1) (i : n₃) :
    slopeInterceptParamHat β α 1 c i = α i := by
  fin_cases c; rfl

/-- Transform-domain `1`D observation tensor `B̂ ∈ ℝ^{n₁ × 1 × n₃}` with
`(B̂)_{r, 0, i} = β i + α i * z i r`. -/
def slopeInterceptObsHat (z : n₃ → n₁ → ℝ) (β α : n₃ → ℝ) : TubalArray n₁ (Fin 1) n₃ ℝ :=
  TubalArray.of fun r _ i ↦ β i + α i * z i r

theorem slopeInterceptObsHat_def (z : n₃ → n₁ → ℝ) (β α : n₃ → ℝ) :
    slopeInterceptObsHat z β α = TubalArray.of fun r _ i ↦ β i + α i * z i r := rfl

@[simp] theorem slopeInterceptObsHat_apply (z : n₃ → n₁ → ℝ) (β α : n₃ → ℝ) (r : n₁) (c : Fin 1)
    (i : n₃) :
    slopeInterceptObsHat z β α r c i = β i + α i * z i r := rfl

/-- Facewise factorization `Â ⊙ X̂ = B̂` for the `1`D slope-intercept model. -/
theorem facewiseProd_slopeInterceptDesignHat_slopeInterceptParamHat (z : n₃ → n₁ → ℝ)
    (β α : n₃ → ℝ) :
    (slopeInterceptDesignHat z).facewiseProd (slopeInterceptParamHat β α) =
      slopeInterceptObsHat z β α := by
  ext r c i
  fin_cases c
  simp [Fin.sum_univ_two, mul_comm]

end SlopeInterceptDefs

section SlopeInterceptModel
variable {n₁ n₃ : Type*} [Fintype n₁] [Fintype n₃] [DecidableEq n₃]

/-- Zero-residual optimality `Φ̄_reg(MTrue) = 0` for the spatial `1`D slope-intercept regression
tensors. -/
theorem half_norm_sq_starM_starMPinv_slopeIntercept_eq_zero (z : n₃ → n₁ → ℝ) (β α : n₃ → ℝ)
    {MTrue : Matrix n₃ n₃ ℝ} (hM : MTrue ∈ Matrix.orthogonalGroup n₃ ℝ) :
    let A := (slopeInterceptDesignHat z).mode3Prod MTrueᵀ
    let B := (slopeInterceptObsHat z β α).mode3Prod MTrueᵀ
    (1 / 2 : ℝ) * ‖A.starM ((A.starMPinv MTrue).starM B MTrue) MTrue - B‖ ^ 2 = 0 := by
  rw [← facewiseProd_slopeInterceptDesignHat_slopeInterceptParamHat z β α]
  exact half_norm_sq_starM_starMPinv_syntheticModel_eq_zero (slopeInterceptDesignHat z)
    (slopeInterceptParamHat β α) hM

/-- Quadratic `O(η²)` noisy spatial-perturbation bound specialized to the `1`D slope-intercept
regression model. -/
theorem half_norm_sq_starM_starMPinv_noisySlopeIntercept_le (z : n₃ → n₁ → ℝ) (β α : n₃ → ℝ)
    (NA : TubalArray n₁ (Fin 2) n₃ ℝ) (NB : TubalArray n₁ (Fin 1) n₃ ℝ) (η : ℝ)
    {MTrue : Matrix n₃ n₃ ℝ} (hM : MTrue ∈ Matrix.orthogonalGroup n₃ ℝ) :
    let A_η := (slopeInterceptDesignHat z).mode3Prod MTrueᵀ + η • NA
    let B_η := (slopeInterceptObsHat z β α).mode3Prod MTrueᵀ + η • NB
    (1 / 2 : ℝ) * ‖A_η.starM ((A_η.starMPinv MTrue).starM B_η MTrue) MTrue - B_η‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖NA‖ * ‖slopeInterceptParamHat β α‖ + ‖NB‖) ^ 2 * η ^ 2 := by
  rw [← facewiseProd_slopeInterceptDesignHat_slopeInterceptParamHat z β α]
  exact half_norm_sq_starM_starMPinv_noisySyntheticModel_le (slopeInterceptDesignHat z)
    (slopeInterceptParamHat β α) NA NB η hM

end SlopeInterceptModel

end Papers.arxiv_2406_06942
