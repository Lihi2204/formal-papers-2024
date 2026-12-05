module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaeddine Zahir, Khalide Jbilou, Ahmed
   Ratnani, "Higher order multi-dimension reduction methods via Einstein product",
   arXiv:2403.18171v3, https://arxiv.org/abs/2403.18171v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18171.Defs
public import PaperLib.Analysis.Matrix.DeflatedKyFan
public import PaperLib.Optimization.VariationalAnalysis.TraceRayleighKKT
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Einstein-Tensor Variational Trace Optimization, KKT Theory, and E-SVD Norm Extrema

This module formalizes the variational trace-optimization theory, intrinsic tensor Lagrangian
calculus, Karush–Kuhn–Tucker (KKT) spectral diagonalization equivalences, concrete errata
counterexamples, and Einstein singular value decomposition (E-SVD) Frobenius-norm extrema for
higher-order projection tensors under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_18171.transpose_mul_eq_id_iff_unfoldSliceMatrix`,
  `Papers.arxiv_2403_18171.transpose_mul_self_eq_id_iff_unfoldSliceMatrix`,
  `Papers.arxiv_2403_18171.trace_transpose_mul_eq_unfoldSliceMatrix`,
  `Papers.arxiv_2403_18171.transpose_mul_mul_unitary_eq_id`,
  `Papers.arxiv_2403_18171.transpose_mul_self_mul_unitary_eq_id`,
  `Papers.arxiv_2403_18171.trace_transpose_mul_unitary_right`: matricization bridges via
  `unfoldSliceMatrix` and `unfoldEquiv`, together with unitary right-rotation invariance of
  generalized orthonormality and trace objectives.
* `Papers.arxiv_2403_18171.genTensorEigenvaluesInc`,
  `Papers.arxiv_2403_18171.genTensorEigenvalues₀`,
  `Papers.arxiv_2403_18171.sum_genTensorEigenvaluesInc_le_trace`,
  `Papers.arxiv_2403_18171.exists_genOrthonormal_trace_eq_sum_genTensorEigenvaluesInc`,
  `Papers.arxiv_2403_18171.trace_le_sum_genTensorEigenvalues₀`,
  `Papers.arxiv_2403_18171.exists_genOrthonormal_trace_eq_sum_genTensorEigenvalues₀`,
  `Papers.arxiv_2403_18171.sum_symmEigenvaluesInc_le_trace`,
  `Papers.arxiv_2403_18171.exists_orthonormal_trace_eq_sum_symmEigenvaluesInc`,
  `Papers.arxiv_2403_18171.trace_le_sum_symmEigenvalues₀`,
  `Papers.arxiv_2403_18171.exists_orthonormal_trace_eq_sum_symmEigenvalues₀`: generalized
  and standard Einstein-tensor trace minimization and maximization bounds and attainment via the
  matricization isomorphism `Ψ`.
* `Papers.arxiv_2403_18171.traceQuadraticObj`,
  `Papers.arxiv_2403_18171.traceConstraintPenalty`,
  `Papers.arxiv_2403_18171.tensorLagrangian`,
  `Papers.arxiv_2403_18171.traceQuadraticObj_add_smul`,
  `Papers.arxiv_2403_18171.traceConstraintPenalty_add_smul`,
  `Papers.arxiv_2403_18171.hasDerivAt_traceQuadraticObj`,
  `Papers.arxiv_2403_18171.hasDerivAt_traceQuadraticObj_frobeniusInner`,
  `Papers.arxiv_2403_18171.hasDerivAt_traceConstraintPenalty`,
  `Papers.arxiv_2403_18171.hasDerivAt_traceConstraintPenalty_frobeniusInner`,
  `Papers.arxiv_2403_18171.hasDerivAt_tensorLagrangian`,
  `Papers.arxiv_2403_18171.forall_hasDerivAt_tensorLagrangian_zero_iff`,
  `Papers.arxiv_2403_18171.tensorLagrangian_kkt_iff_exists_unitary_genEigen`: intrinsic
  perturbation expansions, directional derivatives, Frobenius-gradient representations, and KKT
  spectral rotation equivalence.
* `Papers.arxiv_2403_18171.not_exists_scalar_lambda_minimizer_counterexample`,
  `Papers.arxiv_2403_18171.exists_kkt_stationary_not_minimizer_counterexample`: genuine
  order-4 (`2 × 2 × 2 × 2`) counterexamples establishing the scalar-eigenvalue vs diagonal-matrix
  and KKT-stationarity vs global-minimization distinctions.
* `Papers.arxiv_2403_18171.frobeniusNorm_sq_transpose_mul_eq_trace`,
  `Papers.arxiv_2403_18171.esvd_gram_eigenvalues₀`,
  `Papers.arxiv_2403_18171.esvd_gram_eigenvaluesInc`,
  `Papers.arxiv_2403_18171.sum_eigenvaluesInc_le_frobeniusNorm_sq_transpose_mul`,
  `Papers.arxiv_2403_18171.esvd_leftSingular_min_attainment`,
  `Papers.arxiv_2403_18171.frobeniusNorm_sq_transpose_mul_le_sum_eigenvalues₀`,
  `Papers.arxiv_2403_18171.esvd_leftSingular_max_attainment`: norm-to-trace reduction and
  global minimization/maximization of `‖Pᵀ *_M X‖_F^2` by trailing and leading E-SVD left
  singular tensors.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2403.18171v3`), Section 3:
* Theorem 3.17 (, lines 356--437):
  - Proof 1 via the unfolding isomorphism `Ψ` (lines 361--362): `genTensorEigenvaluesInc`,
    `genTensorEigenvalues₀`, `sum_genTensorEigenvaluesInc_le_trace`,
    `exists_genOrthonormal_trace_eq_sum_genTensorEigenvaluesInc`, and maximization/standard
    specializations.
  - Proof 2 via Lagrangian directional derivatives and KKT spectral diagonalization
    (lines 363--437): `traceQuadraticObj` (`f_1`), `traceConstraintPenalty` (`f_2`),
    `tensorLagrangian` (`L`), `traceQuadraticObj_add_smul`, `traceConstraintPenalty_add_smul`,
    `hasDerivAt_traceQuadraticObj`, `hasDerivAt_traceConstraintPenalty`,
    `hasDerivAt_tensorLagrangian`, `forall_hasDerivAt_tensorLagrangian_zero_iff`, and
    `tensorLagrangian_kkt_iff_exists_unitary_genEigen`.
* Corollary 3.18 (, lines 444--454): `frobeniusNorm_sq_transpose_mul_eq_trace`,
  `sum_eigenvaluesInc_le_frobeniusNorm_sq_transpose_mul`, `esvd_leftSingular_min_attainment`,
  and maximization duals `frobeniusNorm_sq_transpose_mul_le_sum_eigenvalues₀` and
  `esvd_leftSingular_max_attainment`.

## Formalization notes

See `Papers/arxiv_2403_18171/README.md` (`## Formalization Notes`) for full details on two
inaccuracies in Theorem 3.17:
1. **Scalar `λ` vs diagonal eigenvalue matrix `D = diag(λ_1, ..., λ_d)`**: For `d ≥ 2` with
   distinct generalized eigenvalues, no single scalar `λ ∈ ℝ` satisfies `X *_M P = λ B *_M P`
   at a global minimizer (`not_exists_scalar_lambda_minimizer_counterexample`); instead, up to a
   unitary right-rotation `Q`, `X *_M (P *_1 Q) = (B *_M (P *_1 Q)) *_1 D` holds for a diagonal
   tensor `D` whose entries are the `d` smallest generalized eigenvalues.
2. **KKT stationarity vs global minimization**: Stationary generalized eigen-tensors associated
   with non-minimal eigenvalues satisfy the KKT equation and generalized eigenvalue equation yet
   do not minimize `tr(Pᵀ *_M X *_M P)` (`exists_kkt_stationary_not_minimizer_counterexample`);
   moreover, any unitary right-rotation `P *_1 Q` preserves both `Pᵀ *_M B *_M P = I_d` and
   `tr(Pᵀ *_M X *_M P)` while mixing individual eigen-slices unless `Q` commutes with `D`.
-/

public section

namespace Papers.arxiv_2403_18171

open Matrix EinsteinTensor
open scoped InnerProductSpace

/-! ### 1. Matricization Bridges and Unitary Right-Rotation Invariance -/

section UnfoldingBridges

private lemma unfoldMatrix_id (d : ℕ) :
    unfoldMatrix ℝ d d (id (singleDim d) ℝ) = 1 := by
  ext r s
  rw [unfoldMatrix_apply, id_apply_multiIdxAppend, Matrix.one_apply]
  have hfun : ((fun _ : Fin 1 ↦ r) = fun _ : Fin 1 ↦ s) ↔ r = s :=
    ⟨fun h ↦ congr_fun h 0, fun h ↦ by subst h; rfl⟩
  simp [hfun]

private lemma unfoldMatrix_transpose_mul_mul {m d : ℕ} {I : Fin m → ℕ}
    (B : Tensor (Fin.append I I) ℝ) (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    unfoldMatrix ℝ d d (mul (mul (transpose P) B) P) =
      (unfoldSliceMatrix ℝ I P)ᵀ * unfoldEquiv ℝ I I B * unfoldSliceMatrix ℝ I P := by
  rw [EinsteinTensor.mul_assoc, unfoldMatrix_transpose_mul_slice, unfoldSliceMatrix_mul,
    Matrix.mul_assoc]

/-- Generalized `B`-orthonormality `Pᵀ *_m B *_m P = I_d` of a projection tensor is equivalent to
the matrix constraint `P_matᵀ * Ψ(B) * P_mat = 1` on `unfoldSliceMatrix ℝ I P`. -/
theorem transpose_mul_eq_id_iff_unfoldSliceMatrix {m d : ℕ} {I : Fin m → ℕ}
    (B : Tensor (Fin.append I I) ℝ) (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    mul (mul (transpose P) B) P = id (singleDim d) ℝ ↔
      (unfoldSliceMatrix ℝ I P)ᵀ * unfoldEquiv ℝ I I B * unfoldSliceMatrix ℝ I P = 1 := by
  rw [← (unfoldMatrix ℝ d d).injective.eq_iff, unfoldMatrix_transpose_mul_mul, unfoldMatrix_id]

/-- Standard orthonormality `Pᵀ *_m P = I_d` of a projection tensor is equivalent to
`P_matᵀ * P_mat = 1` on `unfoldSliceMatrix ℝ I P`. -/
theorem transpose_mul_self_eq_id_iff_unfoldSliceMatrix {m d : ℕ} {I : Fin m → ℕ}
    (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    mul (transpose P) P = id (singleDim d) ℝ ↔
      (unfoldSliceMatrix ℝ I P)ᵀ * unfoldSliceMatrix ℝ I P = 1 := by
  rw [← (unfoldMatrix ℝ d d).injective.eq_iff, unfoldMatrix_transpose_mul_slice, unfoldMatrix_id]

/-- The quadratic trace `trace (Pᵀ *_m X *_m P)` equals the matrix trace
`((unfoldSliceMatrix ℝ I P)ᵀ * unfoldEquiv ℝ I I X * unfoldSliceMatrix ℝ I P).trace`. -/
theorem trace_transpose_mul_eq_unfoldSliceMatrix {m d : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I I) ℝ) (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    trace (mul (mul (transpose P) X) P) =
      ((unfoldSliceMatrix ℝ I P)ᵀ * unfoldEquiv ℝ I I X * unfoldSliceMatrix ℝ I P).trace := by
  rw [← unfoldMatrix_transpose_mul_mul, trace_eq_matrix_trace (R := ℝ), unfoldMatrix_eq_submatrix]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (singleDimProdEquiv d) _ _ fun p ↦ by simp

/-- Right multiplication by a unitary tensor `Q` preserves generalized `B`-orthonormality
`Pᵀ *_m B *_m P = I_d`. -/
theorem transpose_mul_mul_unitary_eq_id {m d : ℕ} {I : Fin m → ℕ}
    {B : Tensor (Fin.append I I) ℝ} {P : Tensor (Fin.append I (singleDim d)) ℝ}
    {Q : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ}
    (hP : mul (mul (transpose P) B) P = id (singleDim d) ℝ) (hQ : IsUnitary Q) :
    mul (mul (transpose (mul P Q)) B) (mul P Q) = id (singleDim d) ℝ := by
  calc mul (mul (transpose (mul P Q)) B) (mul P Q)
      = mul (mul (transpose Q) (mul (mul (transpose P) B) P)) Q := by
        rw [EinsteinTensor.transpose_mul]; simp only [EinsteinTensor.mul_assoc]
    _ = mul (transpose Q) Q := by rw [hP, mul_id]
    _ = id (singleDim d) ℝ := (isUnitary_iff.mp hQ).1

/-- Right multiplication by a unitary tensor `Q` preserves standard orthonormality
`Pᵀ *_m P = I_d`. -/
theorem transpose_mul_self_mul_unitary_eq_id {m d : ℕ} {I : Fin m → ℕ}
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    {Q : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) (hQ : IsUnitary Q) :
    mul (transpose (mul P Q)) (mul P Q) = id (singleDim d) ℝ := by
  calc mul (transpose (mul P Q)) (mul P Q)
      = mul (mul (transpose Q) (mul (transpose P) P)) Q := by
        rw [EinsteinTensor.transpose_mul]; simp only [EinsteinTensor.mul_assoc]
    _ = mul (transpose Q) Q := by rw [hP, mul_id]
    _ = id (singleDim d) ℝ := (isUnitary_iff.mp hQ).1

/-- Right multiplication by a unitary tensor `Q` preserves the quadratic trace objective
`trace (Pᵀ *_m X *_m P)`. -/
theorem trace_transpose_mul_unitary_right {m d : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I I) ℝ) (P : Tensor (Fin.append I (singleDim d)) ℝ)
    {Q : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ} (hQ : IsUnitary Q) :
    trace (mul (mul (transpose (mul P Q)) X) (mul P Q)) =
      trace (mul (mul (transpose P) X) P) := by
  have hprod : mul (mul (transpose (mul P Q)) X) (mul P Q) =
      mul (mul (transpose Q) (mul (mul (transpose P) X) P)) Q := by
    rw [EinsteinTensor.transpose_mul]; simp only [EinsteinTensor.mul_assoc]
  rw [hprod, EinsteinTensor.trace_mul_cycle, (isUnitary_iff.mp hQ).2, id_mul]

end UnfoldingBridges

/-! ### 2. Generalized and Standard Trace Extrema via Matricization -/

section VariationalTraceViaPsi

/-- Ascending generalized eigenvalues of `(X, B)` for symmetric `X` and positive-definite `B`,
defined as the ascending eigenvalues of `(CFC.sqrt (Ψ(B)))⁻¹ * Ψ(X) * (CFC.sqrt (Ψ(B)))⁻¹`. -/
noncomputable def genTensorEigenvaluesInc {m : ℕ} {I : Fin m → ℕ}
    {X B : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X) (_hB : IsPosDef B) :
    Fin (∏ r, I r) → ℝ :=
  fun k ↦ (PaperLib.Matrix.IsHermitian.invSqrtMul
    ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
    (B := unfoldEquiv ℝ I I B)).eigenvaluesInc (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k)

/-- Definitional expansion of `genTensorEigenvaluesInc`. -/
theorem genTensorEigenvaluesInc_def {m : ℕ} {I : Fin m → ℕ}
    {X B : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X) (hB : IsPosDef B) :
    genTensorEigenvaluesInc hX hB = fun k ↦
      (PaperLib.Matrix.IsHermitian.invSqrtMul
        ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
        (B := unfoldEquiv ℝ I I B)).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k) := by rfl

/-- Descending generalized eigenvalues of `(X, B)` for symmetric `X` and positive-definite `B`,
defined as the descending eigenvalues of `(CFC.sqrt (Ψ(B)))⁻¹ * Ψ(X) * (CFC.sqrt (Ψ(B)))⁻¹`. -/
noncomputable def genTensorEigenvalues₀ {m : ℕ} {I : Fin m → ℕ}
    {X B : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X) (_hB : IsPosDef B) :
    Fin (∏ r, I r) → ℝ :=
  fun k ↦ (PaperLib.Matrix.IsHermitian.invSqrtMul
    ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
    (B := unfoldEquiv ℝ I I B)).eigenvalues₀ (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k)

/-- Definitional expansion of `genTensorEigenvalues₀`. -/
theorem genTensorEigenvalues₀_def {m : ℕ} {I : Fin m → ℕ}
    {X B : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X) (hB : IsPosDef B) :
    genTensorEigenvalues₀ hX hB = fun k ↦
      (PaperLib.Matrix.IsHermitian.invSqrtMul
        ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
        (B := unfoldEquiv ℝ I I B)).eigenvalues₀
          (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k) := by rfl

/-- `genTensorEigenvaluesInc hX hB` is monotone (nondecreasing). -/
theorem genTensorEigenvaluesInc_monotone {m : ℕ} {I : Fin m → ℕ}
    {X B : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X) (hB : IsPosDef B) :
    Monotone (genTensorEigenvaluesInc hX hB) := fun _ _ hij ↦
  Matrix.IsHermitian.eigenvaluesInc_mono _ hij

/-- `genTensorEigenvalues₀ hX hB` is antitone (nonincreasing). -/
theorem genTensorEigenvalues₀_antitone {m : ℕ} {I : Fin m → ℕ}
    {X B : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X) (hB : IsPosDef B) :
    Antitone (genTensorEigenvalues₀ hX hB) := fun _ _ hij ↦
  Matrix.IsHermitian.eigenvalues₀_antitone _ hij

/-- Order reversal relating `genTensorEigenvaluesInc` and `genTensorEigenvalues₀`. -/
theorem genTensorEigenvaluesInc_eq_₀_rev {m : ℕ} {I : Fin m → ℕ}
    {X B : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X) (hB : IsPosDef B)
    (k : Fin (∏ r, I r)) :
    genTensorEigenvaluesInc hX hB k = genTensorEigenvalues₀ hX hB (Fin.rev k) := by
  rw [genTensorEigenvaluesInc_def, genTensorEigenvalues₀_def]
  dsimp only
  rw [Matrix.IsHermitian.eigenvaluesInc_def]
  have hrev : (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k).rev =
      Fin.cast (Fintype.card_fin (∏ r, I r)).symm (Fin.rev k) := by
    ext; simp [Fin.val_rev, Fintype.card_fin]
  rw [hrev]

private lemma colMajorVecEquiv_frontalSlice_eq_col {m d : ℕ} {I : Fin m → ℕ}
    (P : Tensor (Fin.append I (singleDim d)) ℝ) (r : Fin d) :
    colMajorVecEquiv ℝ I (frontalSlice P r) = fun p ↦ unfoldSliceMatrix ℝ I P p r := by
  ext p
  rw [frontalSlice_eq_colSlice, colMajorVecEquiv_colSlice, unfoldSliceMatrix_eq_submatrix,
    Matrix.submatrix_apply, id_eq, colMajorEquiv_singleDim_const]

private lemma col_ne_zero_of_transpose_mul_eq_one {n d : ℕ}
    {B : Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin d) ℝ}
    (hP : Pᵀ * B * P = 1) (r : Fin d) :
    (fun p ↦ P p r) ≠ 0 := by
  intro h0
  have hrr := congr_fun (congr_fun hP r) r
  have hp0 : ∀ p : Fin n, P p r = 0 := fun p ↦ congr_fun h0 p
  simp [Matrix.mul_apply, Matrix.transpose_apply, hp0] at hrr

private lemma mul_eq_lastModeProd_diagonal_of_cols {m d : ℕ} {I : Fin m → ℕ}
    {X B : Tensor (Fin.append I I) ℝ} {P : Tensor (Fin.append I (singleDim d)) ℝ}
    {lam : Fin d → ℝ}
    (hcol : ∀ r : Fin d,
      unfoldEquiv ℝ I I X *ᵥ (fun p ↦ unfoldSliceMatrix ℝ I P p r) =
        lam r • (unfoldEquiv ℝ I I B *ᵥ (fun p ↦ unfoldSliceMatrix ℝ I P p r))) :
    mul X P = lastModeProd (mul B P) (Matrix.diagonal lam) := by
  apply (unfoldSliceMatrix ℝ I).injective
  rw [unfoldSliceMatrix_mul, unfoldSliceMatrix_lastModeProd, unfoldSliceMatrix_mul,
    Matrix.diagonal_transpose]
  ext p r
  have hr := congr_fun (hcol r) p
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hr
  calc (unfoldEquiv ℝ I I X * unfoldSliceMatrix ℝ I P) p r
      = ∑ q, unfoldEquiv ℝ I I X p q * unfoldSliceMatrix ℝ I P q r := by rw [Matrix.mul_apply]
    _ = lam r * ∑ q, unfoldEquiv ℝ I I B p q * unfoldSliceMatrix ℝ I P q r := hr
    _ = ((unfoldEquiv ℝ I I B * unfoldSliceMatrix ℝ I P) * Matrix.diagonal lam) p r := by
      rw [Matrix.mul_diagonal, Matrix.mul_apply, mul_comm]

/-- Generalized trace minimization bound: for symmetric `X`, positive-definite `B`, and any `P`
satisfying `Pᵀ *_m B *_m P = I_d`, `trace (Pᵀ *_m X *_m P)` is at least the sum of the `d`
smallest generalized eigenvalues of `(X, B)`. -/
theorem sum_genTensorEigenvaluesInc_le_trace {m d : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {X B : Tensor (Fin.append I I) ℝ}
    (hX : IsSymmetric X) (hB : IsPosDef B)
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (mul (transpose P) B) P = id (singleDim d) ℝ) :
    ∑ r : Fin d, genTensorEigenvaluesInc hX hB ⟨r.1, lt_of_lt_of_le r.2 hd⟩ ≤
      trace (mul (mul (transpose P) X) P) := by
  rw [trace_transpose_mul_eq_unfoldSliceMatrix, genTensorEigenvaluesInc_def]
  exact Matrix.sum_genEigenvaluesInc_le_trace_transpose_mul
    (hd.trans_eq (Fintype.card_fin _).symm)
    ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
    ((isPosDef_iff_unfoldEquiv B).mp hB)
    ((transpose_mul_eq_id_iff_unfoldSliceMatrix B P).mp hP)

/-- Generalized trace minimization attainment: for `d ≤ ∏ r, I r`, symmetric `X`, and
positive-definite `B`, there exists a `B`-orthonormal projection tensor `P` whose frontal slices
are generalized eigen-tensors for the `d` smallest generalized eigenvalues of `(X, B)` and whose
trace `trace (Pᵀ *_m X *_m P)` attains their sum. -/
theorem exists_genOrthonormal_trace_eq_sum_genTensorEigenvaluesInc {m d : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {X B : Tensor (Fin.append I I) ℝ}
    (hX : IsSymmetric X) (hB : IsPosDef B) :
    ∃ P : Tensor (Fin.append I (singleDim d)) ℝ,
      mul (mul (transpose P) B) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsGenEigenpair X B
          (genTensorEigenvaluesInc hX hB ⟨r.1, lt_of_lt_of_le r.2 hd⟩)
          (frontalSlice P r)) ∧
      mul X P = lastModeProd (mul B P)
        (Matrix.diagonal fun r : Fin d ↦
          genTensorEigenvaluesInc hX hB ⟨r.1, lt_of_lt_of_le r.2 hd⟩) ∧
      trace (mul (mul (transpose P) X) P) =
        ∑ r : Fin d, genTensorEigenvaluesInc hX hB ⟨r.1, lt_of_lt_of_le r.2 hd⟩ := by
  obtain ⟨Pmat, hPmat, heig, htr⟩ :=
    Matrix.exists_genOrthonormalCols_trace_eq_sum_genEigenvaluesInc
      (hd.trans_eq (Fintype.card_fin _).symm)
      ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
      ((isPosDef_iff_unfoldEquiv B).mp hB)
  let P : Tensor (Fin.append I (singleDim d)) ℝ := (unfoldSliceMatrix ℝ I).symm Pmat
  have hP_unf : unfoldSliceMatrix ℝ I P = Pmat := LinearEquiv.apply_symm_apply _ _
  refine ⟨P, ?_, fun r ↦ ?_, ?_, ?_⟩
  · rw [transpose_mul_eq_id_iff_unfoldSliceMatrix, hP_unf]; exact hPmat
  · rw [isGenEigenpair_iff_unfoldEquiv, colMajorVecEquiv_frontalSlice_eq_col, hP_unf,
      genTensorEigenvaluesInc_def]
    exact ⟨col_ne_zero_of_transpose_mul_eq_one hPmat r, heig r⟩
  · refine mul_eq_lastModeProd_diagonal_of_cols fun r ↦ ?_
    rw [hP_unf, genTensorEigenvaluesInc_def]
    exact heig r
  · rw [trace_transpose_mul_eq_unfoldSliceMatrix, hP_unf, genTensorEigenvaluesInc_def]
    exact htr

/-- Generalized trace maximization bound: for symmetric `X`, positive-definite `B`, and any `P`
satisfying `Pᵀ *_m B *_m P = I_d`, `trace (Pᵀ *_m X *_m P)` is at most the sum of the `d`
largest generalized eigenvalues of `(X, B)`. -/
theorem trace_le_sum_genTensorEigenvalues₀ {m d : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {X B : Tensor (Fin.append I I) ℝ}
    (hX : IsSymmetric X) (hB : IsPosDef B)
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (mul (transpose P) B) P = id (singleDim d) ℝ) :
    trace (mul (mul (transpose P) X) P) ≤
      ∑ r : Fin d, genTensorEigenvalues₀ hX hB ⟨r.1, lt_of_lt_of_le r.2 hd⟩ := by
  rw [trace_transpose_mul_eq_unfoldSliceMatrix, genTensorEigenvalues₀_def]
  exact Matrix.trace_transpose_mul_le_sum_genEigenvalues₀
    (hd.trans_eq (Fintype.card_fin _).symm)
    ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
    ((isPosDef_iff_unfoldEquiv B).mp hB)
    ((transpose_mul_eq_id_iff_unfoldSliceMatrix B P).mp hP)

/-- Generalized trace maximization attainment: for `d ≤ ∏ r, I r`, symmetric `X`, and
positive-definite `B`, there exists a `B`-orthonormal projection tensor `P` whose frontal slices
are generalized eigen-tensors for the `d` largest generalized eigenvalues of `(X, B)` and whose
trace `trace (Pᵀ *_m X *_m P)` attains their sum. -/
theorem exists_genOrthonormal_trace_eq_sum_genTensorEigenvalues₀ {m d : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {X B : Tensor (Fin.append I I) ℝ}
    (hX : IsSymmetric X) (hB : IsPosDef B) :
    ∃ P : Tensor (Fin.append I (singleDim d)) ℝ,
      mul (mul (transpose P) B) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsGenEigenpair X B
          (genTensorEigenvalues₀ hX hB ⟨r.1, lt_of_lt_of_le r.2 hd⟩)
          (frontalSlice P r)) ∧
      mul X P = lastModeProd (mul B P)
        (Matrix.diagonal fun r : Fin d ↦
          genTensorEigenvalues₀ hX hB ⟨r.1, lt_of_lt_of_le r.2 hd⟩) ∧
      trace (mul (mul (transpose P) X) P) =
        ∑ r : Fin d, genTensorEigenvalues₀ hX hB ⟨r.1, lt_of_lt_of_le r.2 hd⟩ := by
  obtain ⟨Pmat, hPmat, heig, htr⟩ :=
    Matrix.exists_genOrthonormalCols_trace_eq_sum_genEigenvalues₀
      (hd.trans_eq (Fintype.card_fin _).symm)
      ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
      ((isPosDef_iff_unfoldEquiv B).mp hB)
  let P : Tensor (Fin.append I (singleDim d)) ℝ := (unfoldSliceMatrix ℝ I).symm Pmat
  have hP_unf : unfoldSliceMatrix ℝ I P = Pmat := LinearEquiv.apply_symm_apply _ _
  refine ⟨P, ?_, fun r ↦ ?_, ?_, ?_⟩
  · rw [transpose_mul_eq_id_iff_unfoldSliceMatrix, hP_unf]; exact hPmat
  · rw [isGenEigenpair_iff_unfoldEquiv, colMajorVecEquiv_frontalSlice_eq_col, hP_unf,
      genTensorEigenvalues₀_def]
    exact ⟨col_ne_zero_of_transpose_mul_eq_one hPmat r, heig r⟩
  · refine mul_eq_lastModeProd_diagonal_of_cols fun r ↦ ?_
    rw [hP_unf, genTensorEigenvalues₀_def]
    exact heig r
  · rw [trace_transpose_mul_eq_unfoldSliceMatrix, hP_unf, genTensorEigenvalues₀_def]
    exact htr

/-- Standard symmetric trace minimization bound: for symmetric `X` and orthonormal `P`
(`Pᵀ *_m P = I_d`), `trace (Pᵀ *_m X *_m P)` is at least the sum of the `d` smallest eigenvalues
of `Ψ(X)`. -/
theorem sum_symmEigenvaluesInc_le_trace {m d : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {X : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X)
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) :
    ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX).eigenvaluesInc
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ ≤
      trace (mul (mul (transpose P) X) P) := by
  rw [trace_transpose_mul_eq_unfoldSliceMatrix]
  exact Matrix.IsHermitian.sum_eigenvaluesInc_le_trace_transpose_mul
    (hd.trans_eq (Fintype.card_fin _).symm)
    ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
    ((transpose_mul_self_eq_id_iff_unfoldSliceMatrix P).mp hP)

/-- Standard symmetric trace minimization attainment: for `d ≤ ∏ r, I r` and symmetric `X`,
there exists an orthonormal `P` (`Pᵀ *_m P = I_d`) whose frontal slices are eigen-tensors for
the `d` smallest eigenvalues of `X` and whose trace attains their sum. -/
theorem exists_orthonormal_trace_eq_sum_symmEigenvaluesInc {m d : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {X : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X) :
    ∃ P : Tensor (Fin.append I (singleDim d)) ℝ,
      mul (transpose P) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsEigenpair X
          (((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice P r)) ∧
      mul X P = lastModeProd P
        (Matrix.diagonal fun r : Fin d ↦
          ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩) ∧
      trace (mul (mul (transpose P) X) P) =
        ∑ r : Fin d,
          ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ := by
  obtain ⟨Pmat, hPmat, heig, htr⟩ :=
    Matrix.IsHermitian.exists_orthonormalCols_trace_eq_sum_eigenvaluesInc
      (hd.trans_eq (Fintype.card_fin _).symm)
      ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
  let P : Tensor (Fin.append I (singleDim d)) ℝ := (unfoldSliceMatrix ℝ I).symm Pmat
  have hP_unf : unfoldSliceMatrix ℝ I P = Pmat := LinearEquiv.apply_symm_apply _ _
  have hPmat1 : Pmatᵀ * (1 : Matrix (Fin (∏ r, I r)) (Fin (∏ r, I r)) ℝ) * Pmat = 1 := by
    simpa using hPmat
  refine ⟨P, ?_, fun r ↦ ?_, ?_, ?_⟩
  · rw [transpose_mul_self_eq_id_iff_unfoldSliceMatrix, hP_unf]; exact hPmat
  · rw [isEigenpair_iff_unfoldEquiv, colMajorVecEquiv_frontalSlice_eq_col, hP_unf]
    exact ⟨col_ne_zero_of_transpose_mul_eq_one hPmat1 r, heig r⟩
  · have hB := mul_eq_lastModeProd_diagonal_of_cols (X := X) (B := id I ℝ) (P := P)
      (lam := fun r : Fin d ↦
        ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX).eigenvaluesInc
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
      (fun r ↦ by rw [hP_unf, unfoldEquiv_id, Matrix.one_mulVec]; exact heig r)
    simpa [id_mul] using hB
  · rw [trace_transpose_mul_eq_unfoldSliceMatrix, hP_unf]; exact htr

/-- Standard symmetric trace maximization bound: for symmetric `X` and orthonormal `P`
(`Pᵀ *_m P = I_d`), `trace (Pᵀ *_m X *_m P)` is at most the sum of the `d` largest eigenvalues
of `Ψ(X)`. -/
theorem trace_le_sum_symmEigenvalues₀ {m d : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {X : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X)
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) :
    trace (mul (mul (transpose P) X) P) ≤
      ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX).eigenvalues₀
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ := by
  rw [trace_transpose_mul_eq_unfoldSliceMatrix]
  exact Matrix.IsHermitian.trace_transpose_mul_le_sum_eigenvalues₀
    ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
    (hd.trans_eq (Fintype.card_fin _).symm)
    (mem_stiefelMatrixSet_iff.mpr (isOrthonormalCols_iff.mpr
      ((transpose_mul_self_eq_id_iff_unfoldSliceMatrix P).mp hP)))

/-- Standard symmetric trace maximization attainment: for `d ≤ ∏ r, I r` and symmetric `X`,
there exists an orthonormal `P` (`Pᵀ *_m P = I_d`) whose frontal slices are eigen-tensors for
the `d` largest eigenvalues of `X` and whose trace attains their sum. -/
theorem exists_orthonormal_trace_eq_sum_symmEigenvalues₀ {m d : ℕ} {I : Fin m → ℕ}
    (hd : d ≤ ∏ r, I r) {X : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X) :
    ∃ P : Tensor (Fin.append I (singleDim d)) ℝ,
      mul (transpose P) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        IsEigenpair X
          (((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX).eigenvalues₀
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice P r)) ∧
      mul X P = lastModeProd P
        (Matrix.diagonal fun r : Fin d ↦
          ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX).eigenvalues₀
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩) ∧
      trace (mul (mul (transpose P) X) P) =
        ∑ r : Fin d,
          ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX).eigenvalues₀
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ := by
  obtain ⟨Pmat, hPmat, heig, htr⟩ :=
    Matrix.IsHermitian.exists_orthonormalCols_trace_eq_sum_eigenvalues₀
      (hd.trans_eq (Fintype.card_fin _).symm)
      ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX)
  let P : Tensor (Fin.append I (singleDim d)) ℝ := (unfoldSliceMatrix ℝ I).symm Pmat
  have hP_unf : unfoldSliceMatrix ℝ I P = Pmat := LinearEquiv.apply_symm_apply _ _
  have hPmat1 : Pmatᵀ * (1 : Matrix (Fin (∏ r, I r)) (Fin (∏ r, I r)) ℝ) * Pmat = 1 := by
    simpa using hPmat
  refine ⟨P, ?_, fun r ↦ ?_, ?_, ?_⟩
  · rw [transpose_mul_self_eq_id_iff_unfoldSliceMatrix, hP_unf]; exact hPmat
  · rw [isEigenpair_iff_unfoldEquiv, colMajorVecEquiv_frontalSlice_eq_col, hP_unf]
    exact ⟨col_ne_zero_of_transpose_mul_eq_one hPmat1 r, heig r⟩
  · have hB := mul_eq_lastModeProd_diagonal_of_cols (X := X) (B := id I ℝ) (P := P)
      (lam := fun r : Fin d ↦
        ((isSymmetric_iff_isHermitian_unfoldEquiv X).mp hX).eigenvalues₀
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
      (fun r ↦ by rw [hP_unf, unfoldEquiv_id, Matrix.one_mulVec]; exact heig r)
    simpa [id_mul] using hB
  · rw [trace_transpose_mul_eq_unfoldSliceMatrix, hP_unf]; exact htr

end VariationalTraceViaPsi

/-! ### 3. Tensor Lagrangian, Directional Derivatives, KKT Rotation, and Errata Witnesses -/

section TensorLagrangianAndKKT

/-- Quadratic trace objective `f₁(P) = trace (Pᵀ *_m X *_m P)`. -/
noncomputable def traceQuadraticObj {m d : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I I) ℝ) (P : Tensor (Fin.append I (singleDim d)) ℝ) : ℝ :=
  trace (mul (mul (transpose P) X) P)

/-- Definitional expansion of `traceQuadraticObj`. -/
theorem traceQuadraticObj_def {m d : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I I) ℝ) (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    traceQuadraticObj X P = trace (mul (mul (transpose P) X) P) := by rfl

/-- Generalized-orthonormality constraint pairing
`f₂(P) = trace (Λᵀ *_1 (Pᵀ *_m B *_m P - I_d))`. -/
noncomputable def traceConstraintPenalty {m d : ℕ} {I : Fin m → ℕ}
    (B : Tensor (Fin.append I I) ℝ)
    (Λ : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) : ℝ :=
  trace (mul (transpose Λ) (mul (mul (transpose P) B) P - id (singleDim d) ℝ))

/-- Definitional expansion of `traceConstraintPenalty`. -/
theorem traceConstraintPenalty_def {m d : ℕ} {I : Fin m → ℕ}
    (B : Tensor (Fin.append I I) ℝ)
    (Λ : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    traceConstraintPenalty B Λ P =
      trace (mul (transpose Λ) (mul (mul (transpose P) B) P - id (singleDim d) ℝ)) := by rfl

/-- Tensor Lagrangian `L(P, Λ) = f₁(P) - f₂(P)` for constrained trace optimization. -/
noncomputable def tensorLagrangian {m d : ℕ} {I : Fin m → ℕ}
    (X B : Tensor (Fin.append I I) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ)
    (Λ : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ) : ℝ :=
  traceQuadraticObj X P - traceConstraintPenalty B Λ P

/-- Definitional expansion of `tensorLagrangian`. -/
theorem tensorLagrangian_def {m d : ℕ} {I : Fin m → ℕ}
    (X B : Tensor (Fin.append I I) ℝ)
    (P : Tensor (Fin.append I (singleDim d)) ℝ)
    (Λ : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ) :
    tensorLagrangian X B P Λ = traceQuadraticObj X P - traceConstraintPenalty B Λ P := by rfl

private lemma mul_sub_right {l m n : ℕ} {I : Fin l → ℕ} {K : Fin m → ℕ} {J : Fin n → ℕ}
    (A : Tensor (Fin.append I K) ℝ) (Y Z : Tensor (Fin.append K J) ℝ) :
    mul A (Y - Z) = mul A Y - mul A Z := by
  have h : Y - Z = Y + (-1 : ℝ) • Z := by funext idx; simp [sub_eq_add_neg]
  rw [h, EinsteinTensor.mul_add, EinsteinTensor.mul_smul]
  funext idx; simp [sub_eq_add_neg]

private lemma bilinear_perturbation_expand {m d : ℕ} {I : Fin m → ℕ}
    (M : Tensor (Fin.append I I) ℝ)
    (P H : Tensor (Fin.append I (singleDim d)) ℝ) (ε : ℝ) :
    mul (mul (transpose (P + ε • H)) M) (P + ε • H) =
      mul (mul (transpose P) M) P +
        ε • (mul (mul (transpose H) M) P + mul (mul (transpose P) M) H) +
        (ε ^ 2) • mul (mul (transpose H) M) H := by
  rw [EinsteinTensor.transpose_add, EinsteinTensor.transpose_smul, EinsteinTensor.add_mul,
    EinsteinTensor.mul_add, EinsteinTensor.add_mul, EinsteinTensor.add_mul,
    EinsteinTensor.smul_mul, EinsteinTensor.smul_mul, EinsteinTensor.mul_smul,
    EinsteinTensor.mul_smul, EinsteinTensor.smul_mul, smul_smul, ← sq, smul_add]
  abel

/-- Exact second-order directional perturbation expansion of `traceQuadraticObj`. -/
theorem traceQuadraticObj_add_smul {m d : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I I) ℝ)
    (P H : Tensor (Fin.append I (singleDim d)) ℝ) (ε : ℝ) :
    traceQuadraticObj X (P + ε • H) =
      traceQuadraticObj X P +
        ε * trace (mul (mul (transpose H) (X + transpose X)) P) +
        ε ^ 2 * traceQuadraticObj X H := by
  rw [traceQuadraticObj_def, traceQuadraticObj_def, traceQuadraticObj_def,
    bilinear_perturbation_expand, EinsteinTensor.trace_add, EinsteinTensor.trace_add,
    EinsteinTensor.trace_smul, EinsteinTensor.trace_smul, EinsteinTensor.trace_add,
    smul_eq_mul, smul_eq_mul]
  have htr : trace (mul (mul (transpose P) X) H) =
      trace (mul (mul (transpose H) (transpose X)) P) := by
    rw [← EinsteinTensor.trace_transpose (mul (mul (transpose P) X) H),
      EinsteinTensor.transpose_mul, EinsteinTensor.transpose_mul,
      EinsteinTensor.transpose_transpose, EinsteinTensor.mul_assoc]
  rw [htr, ← EinsteinTensor.trace_add, ← EinsteinTensor.add_mul, ← EinsteinTensor.mul_add]

/-- Exact second-order directional perturbation expansion of `traceConstraintPenalty`. -/
theorem traceConstraintPenalty_add_smul {m d : ℕ} {I : Fin m → ℕ}
    (B : Tensor (Fin.append I I) ℝ)
    (Λ : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ)
    (P H : Tensor (Fin.append I (singleDim d)) ℝ) (ε : ℝ) :
    traceConstraintPenalty B Λ (P + ε • H) =
      traceConstraintPenalty B Λ P +
        ε * trace (mul (transpose H)
          (mul (mul B P) (transpose Λ) + mul (mul (transpose B) P) Λ)) +
        ε ^ 2 * trace (mul (transpose Λ) (mul (mul (transpose H) B) H)) := by
  rw [traceConstraintPenalty_def, traceConstraintPenalty_def, bilinear_perturbation_expand]
  have hsub :
      mul (mul (transpose P) B) P +
          ε • (mul (mul (transpose H) B) P + mul (mul (transpose P) B) H) +
          ε ^ 2 • mul (mul (transpose H) B) H - id (singleDim d) ℝ =
        (mul (mul (transpose P) B) P - id (singleDim d) ℝ) +
          ε • (mul (mul (transpose H) B) P + mul (mul (transpose P) B) H) +
          ε ^ 2 • mul (mul (transpose H) B) H := by abel
  rw [hsub, EinsteinTensor.mul_add, EinsteinTensor.mul_add, EinsteinTensor.mul_smul,
    EinsteinTensor.mul_smul, EinsteinTensor.trace_add, EinsteinTensor.trace_add,
    EinsteinTensor.trace_smul, EinsteinTensor.trace_smul, smul_eq_mul, smul_eq_mul,
    EinsteinTensor.mul_add, EinsteinTensor.trace_add]
  have ht1 : trace (mul (transpose Λ) (mul (mul (transpose H) B) P)) =
      trace (mul (transpose H) (mul (mul B P) (transpose Λ))) := by
    rw [EinsteinTensor.trace_mul_comm]; simp only [EinsteinTensor.mul_assoc]
  have ht2 : trace (mul (transpose Λ) (mul (mul (transpose P) B) H)) =
      trace (mul (transpose H) (mul (mul (transpose B) P) Λ)) := by
    rw [← EinsteinTensor.trace_transpose (mul (transpose Λ) (mul (mul (transpose P) B) H)),
      EinsteinTensor.transpose_mul, EinsteinTensor.transpose_mul, EinsteinTensor.transpose_mul,
      EinsteinTensor.transpose_transpose, EinsteinTensor.transpose_transpose]
    simp only [EinsteinTensor.mul_assoc]
  rw [ht1, ht2, ← EinsteinTensor.trace_add, ← EinsteinTensor.mul_add]

private lemma hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c₀ + ε * c₁ + ε ^ 2 * c₂) c₁ 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ ε * c₁) (1 * c₁) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul_const c₁
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * c₂) (((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) * c₂) 0 :=
    ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c₂
  have hsum := (h1.const_add c₀).add h2
  convert hsum using 1
  ring

/-- Directional derivative of `traceQuadraticObj X` at `P` along `H` for symmetric `X`. -/
theorem hasDerivAt_traceQuadraticObj {m d : ℕ} {I : Fin m → ℕ}
    {X : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X)
    (P H : Tensor (Fin.append I (singleDim d)) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ traceQuadraticObj X (P + ε • H))
      (2 * trace (mul (mul (transpose H) X) P)) 0 := by
  have hfun : (fun ε : ℝ ↦ traceQuadraticObj X (P + ε • H)) =
      fun ε : ℝ ↦ traceQuadraticObj X P +
        ε * (2 * trace (mul (mul (transpose H) X) P)) +
        ε ^ 2 * traceQuadraticObj X H := by
    funext ε
    rw [traceQuadraticObj_add_smul, isSymmetric_iff.mp hX]
    have htwo : X + X = (2 : ℝ) • X := by funext idx; simp [two_mul]
    rw [htwo, EinsteinTensor.mul_smul, EinsteinTensor.smul_mul, EinsteinTensor.trace_smul,
      smul_eq_mul]
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

/-- Frobenius-inner-product gradient form of `hasDerivAt_traceQuadraticObj` for symmetric `X`. -/
theorem hasDerivAt_traceQuadraticObj_frobeniusInner {m d : ℕ} {I : Fin m → ℕ}
    {X : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X)
    (P H : Tensor (Fin.append I (singleDim d)) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ traceQuadraticObj X (P + ε • H))
      (frobeniusInner H ((2 : ℝ) • mul X P)) 0 := by
  have hinner : frobeniusInner H ((2 : ℝ) • mul X P) =
      2 * trace (mul (mul (transpose H) X) P) := by
    rw [frobeniusInner_eq_trace_transpose_mul, EinsteinTensor.mul_smul,
      EinsteinTensor.trace_smul, smul_eq_mul, EinsteinTensor.mul_assoc]
  rw [hinner]
  exact hasDerivAt_traceQuadraticObj hX P H

/-- Directional derivative of `traceConstraintPenalty B Λ` at `P` along `H` for symmetric `B`. -/
theorem hasDerivAt_traceConstraintPenalty {m d : ℕ} {I : Fin m → ℕ}
    {B : Tensor (Fin.append I I) ℝ} (hB : IsSymmetric B)
    (Λ : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ)
    (P H : Tensor (Fin.append I (singleDim d)) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ traceConstraintPenalty B Λ (P + ε • H))
      (trace (mul (transpose H) (mul (mul B P) (Λ + transpose Λ)))) 0 := by
  have hfun : (fun ε : ℝ ↦ traceConstraintPenalty B Λ (P + ε • H)) =
      fun ε : ℝ ↦ traceConstraintPenalty B Λ P +
        ε * trace (mul (transpose H) (mul (mul B P) (Λ + transpose Λ))) +
        ε ^ 2 * trace (mul (transpose Λ) (mul (mul (transpose H) B) H)) := by
    funext ε
    rw [traceConstraintPenalty_add_smul, isSymmetric_iff.mp hB, ← EinsteinTensor.mul_add,
      add_comm (transpose Λ)]
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

/-- Frobenius-inner-product gradient form of `hasDerivAt_traceConstraintPenalty` for symmetric
`B`. -/
theorem hasDerivAt_traceConstraintPenalty_frobeniusInner {m d : ℕ} {I : Fin m → ℕ}
    {B : Tensor (Fin.append I I) ℝ} (hB : IsSymmetric B)
    (Λ : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ)
    (P H : Tensor (Fin.append I (singleDim d)) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ traceConstraintPenalty B Λ (P + ε • H))
      (frobeniusInner H (mul (mul B P) (Λ + transpose Λ))) 0 := by
  rw [frobeniusInner_eq_trace_transpose_mul]
  exact hasDerivAt_traceConstraintPenalty hB Λ P H

/-- Directional derivative of `tensorLagrangian X B` at `P` along `H` expressed as the Frobenius
inner product with `2 • (X *_m P) - (B *_m P) *_1 (Λ + Λᵀ)`. -/
theorem hasDerivAt_tensorLagrangian {m d : ℕ} {I : Fin m → ℕ}
    {X B : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X) (hB : IsSymmetric B)
    (P : Tensor (Fin.append I (singleDim d)) ℝ)
    (Λ : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ)
    (H : Tensor (Fin.append I (singleDim d)) ℝ) :
    HasDerivAt (fun ε : ℝ ↦ tensorLagrangian X B (P + ε • H) Λ)
      (frobeniusInner H ((2 : ℝ) • mul X P - mul (mul B P) (Λ + transpose Λ))) 0 := by
  have hsub : frobeniusInner H ((2 : ℝ) • mul X P - mul (mul B P) (Λ + transpose Λ)) =
      frobeniusInner H ((2 : ℝ) • mul X P) -
        frobeniusInner H (mul (mul B P) (Λ + transpose Λ)) := by
    rw [frobeniusInner_eq_trace_transpose_mul, frobeniusInner_eq_trace_transpose_mul,
      frobeniusInner_eq_trace_transpose_mul, mul_sub_right, EinsteinTensor.trace_sub]
  rw [hsub]
  exact (hasDerivAt_traceQuadraticObj_frobeniusInner hX P H).sub
    (hasDerivAt_traceConstraintPenalty_frobeniusInner hB Λ P H)

/-- Vanishing of all directional derivatives of `tensorLagrangian X B · Λ` at `P` is equivalent
to the tensor KKT stationarity equation `2 • (X *_m P) = (B *_m P) *_1 (Λ + Λᵀ)`. -/
theorem forall_hasDerivAt_tensorLagrangian_zero_iff {m d : ℕ} {I : Fin m → ℕ}
    {X B : Tensor (Fin.append I I) ℝ} (hX : IsSymmetric X) (hB : IsSymmetric B)
    (P : Tensor (Fin.append I (singleDim d)) ℝ)
    (Λ : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ) :
    (∀ H : Tensor (Fin.append I (singleDim d)) ℝ,
        HasDerivAt (fun ε : ℝ ↦ tensorLagrangian X B (P + ε • H) Λ) 0 0) ↔
      (2 : ℝ) • mul X P = mul (mul B P) (Λ + transpose Λ) := by
  set G := (2 : ℝ) • mul X P - mul (mul B P) (Λ + transpose Λ)
  constructor
  · intro hstat
    have hG0 : frobeniusInner G G = 0 :=
      (hasDerivAt_tensorLagrangian hX hB P Λ G).unique (hstat G)
    exact sub_eq_zero.mp ((frobeniusInner_self_eq_zero G).mp hG0)
  · intro hG H
    have h0 : frobeniusInner H G = 0 := by
      have hGzero : G = 0 := sub_eq_zero.mpr hG
      rw [hGzero, frobeniusInner_eq_trace_transpose_mul, EinsteinTensor.mul_zero,
        EinsteinTensor.trace_zero]
    exact h0 ▸ hasDerivAt_tensorLagrangian hX hB P Λ H

private lemma frontalSlice_mul_diagonal_singleDim {m d : ℕ} {I : Fin m → ℕ}
    (Y : Tensor (Fin.append I (singleDim d)) ℝ)
    (lam : MultiIdx (singleDim d) → ℝ) (r : Fin d) :
    frontalSlice (mul Y (diagonal lam)) r = lam (fun _ ↦ r) • frontalSlice Y r := by
  funext i
  rw [frontalSlice_apply, mul_apply_multiIdxAppend]
  rw [Finset.sum_eq_single (fun _ ↦ r)
    (fun k _ hk ↦ by simp [diagonal_apply_multiIdxAppend, hk])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
  simp [diagonal_apply_multiIdxAppend, frontalSlice_apply, mul_comm]

/-- Intrinsic tensor KKT stationarity equivalence: for symmetric `X`, `B` and feasible `P`
(`Pᵀ *_m B *_m P = I_d`), `P` is a stationary point of `tensorLagrangian X B · Λ` for some
multiplier `Λ` if and only if some unitary right-rotation `P *_1 Q` preserves `B`-orthonormality
and diagonalizes the generalized eigenvalue system `X *_m (P *_1 Q) = (B *_m (P *_1 Q)) *_1 D`. -/
theorem tensorLagrangian_kkt_iff_exists_unitary_genEigen {m d : ℕ} {I : Fin m → ℕ}
    {X B : Tensor (Fin.append I I) ℝ} {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hX : IsSymmetric X) (hB : IsSymmetric B)
    (hP : mul (mul (transpose P) B) P = id (singleDim d) ℝ) :
    (∃ Λ : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ,
        ∀ H : Tensor (Fin.append I (singleDim d)) ℝ,
          HasDerivAt (fun ε : ℝ ↦ tensorLagrangian X B (P + ε • H) Λ) 0 0) ↔
      ∃ (Q : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ)
        (lam : MultiIdx (singleDim d) → ℝ),
        IsUnitary Q ∧
        mul (mul (transpose (mul P Q)) B) (mul P Q) = id (singleDim d) ℝ ∧
        mul X (mul P Q) = mul (mul B (mul P Q)) (diagonal lam) ∧
        (∀ r : Fin d,
          mulVec X (frontalSlice (mul P Q) r) =
            lam (fun _ ↦ r) • mulVec B (frontalSlice (mul P Q) r)) := by
  constructor
  · rintro ⟨Λ, hstat⟩
    have hkkt := (forall_hasDerivAt_tensorLagrangian_zero_iff hX hB P Λ).mp hstat
    let S : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ :=
      ((1 : ℝ) / 2) • (Λ + transpose Λ)
    have hS_symm : IsSymmetric S := by
      rw [isSymmetric_iff]
      dsimp only [S]
      rw [EinsteinTensor.transpose_smul, EinsteinTensor.transpose_add,
        EinsteinTensor.transpose_transpose]
      exact congr_arg (((1 : ℝ) / 2) • ·) (add_comm _ _)
    have hXP : mul X P = mul (mul B P) S := by
      have hhalf := congr_arg (((1 : ℝ) / 2) • ·) hkkt
      rw [smul_smul] at hhalf
      norm_num at hhalf
      exact hhalf.trans (EinsteinTensor.mul_smul _ _ _).symm
    obtain ⟨Q, lam, hQ, hS_eq, -, -, -, -⟩ := EinsteinTensor.spectral hS_symm
    have hPQ_feas := transpose_mul_mul_unitary_eq_id hP hQ
    have hXPQ : mul X (mul P Q) = mul (mul B (mul P Q)) (diagonal lam) := by
      calc mul X (mul P Q)
          = mul (mul X P) Q := by rw [EinsteinTensor.mul_assoc]
        _ = mul (mul (mul B P) (mul (mul Q (diagonal lam)) (transpose Q))) Q := by
          rw [hXP, ← hS_eq]
        _ = mul (mul B P) (mul (mul Q (diagonal lam)) (mul (transpose Q) Q)) := by
          simp only [EinsteinTensor.mul_assoc]
        _ = mul (mul B (mul P Q)) (diagonal lam) := by
          rw [(isUnitary_iff.mp hQ).1, mul_id]; simp only [EinsteinTensor.mul_assoc]
    refine ⟨Q, lam, hQ, hPQ_feas, hXPQ, fun r ↦ ?_⟩
    have hfr := congr_arg (fun T ↦ frontalSlice T r) hXPQ
    rwa [frontalSlice_mul X (mul P Q) r, frontalSlice_mul_diagonal_singleDim,
      frontalSlice_mul B (mul P Q) r] at hfr
  · rintro ⟨Q, lam, hQ, -, hXPQ, -⟩
    let Λ : Tensor (Fin.append (singleDim d) (singleDim d)) ℝ :=
      mul (mul Q (diagonal lam)) (transpose Q)
    have hΛ_symm : transpose Λ = Λ := by
      dsimp only [Λ]
      rw [EinsteinTensor.transpose_mul, EinsteinTensor.transpose_mul,
        EinsteinTensor.transpose_transpose, isSymmetric_iff.mp (isSymmetric_diagonal _),
        EinsteinTensor.mul_assoc]
    have hXP : mul X P = mul (mul B P) Λ := by
      calc mul X P
          = mul X (mul P (mul Q (transpose Q))) := by rw [(isUnitary_iff.mp hQ).2, mul_id]
        _ = mul (mul X (mul P Q)) (transpose Q) := by simp only [EinsteinTensor.mul_assoc]
        _ = mul (mul B P) Λ := by rw [hXPQ]; simp only [Λ, EinsteinTensor.mul_assoc]
    refine ⟨Λ, (forall_hasDerivAt_tensorLagrangian_zero_iff hX hB P Λ).mpr ?_⟩
    have htwo : Λ + transpose Λ = (2 : ℝ) • Λ := by
      rw [hΛ_symm]; funext idx; simp [two_mul]
    rw [htwo, EinsteinTensor.mul_smul, hXP]

private def errataDiagTensor : Tensor (Fin.append dimTwoTwo dimTwoTwo) ℝ :=
  diagonal fun i : MultiIdx dimTwoTwo ↦ ((colMajorEquiv dimTwoTwo i).1 : ℝ) + 1

private lemma prod_dimTwoTwo : ∏ r : Fin 2, dimTwoTwo r = 4 := by
  simp [dimTwoTwo_def, Fin.prod_univ_two]

private lemma unfoldEquiv_errataDiagTensor :
    unfoldEquiv ℝ dimTwoTwo dimTwoTwo errataDiagTensor =
      Matrix.diagonal fun p : Fin (∏ r, dimTwoTwo r) ↦ (p.1 : ℝ) + 1 := by
  rw [errataDiagTensor, unfoldEquiv_diagonal]
  congr 1; funext p; simp only [Function.comp_apply, Equiv.apply_symm_apply]

private lemma trace_errataDiag_eq {d : ℕ}
    (Q : Matrix (Fin (∏ r, dimTwoTwo r)) (Fin d) ℝ) :
    let e4 : Fin 4 ≃ Fin (∏ r, dimTwoTwo r) := finCongr prod_dimTwoTwo.symm
    (Qᵀ * unfoldEquiv ℝ dimTwoTwo dimTwoTwo errataDiagTensor * Q).trace =
      ∑ r : Fin d,
        (Q (e4 0) r ^ 2 + 2 * Q (e4 1) r ^ 2 +
          3 * Q (e4 2) r ^ 2 + 4 * Q (e4 3) r ^ 2) := by
  intro e4
  rw [unfoldEquiv_errataDiagTensor]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmul : (Qᵀ * (Matrix.diagonal fun p : Fin (∏ k, dimTwoTwo k) ↦ (p.1 : ℝ) + 1) * Q) r r =
      ∑ p : Fin (∏ k, dimTwoTwo k), ((p.1 : ℝ) + 1) * Q p r ^ 2 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.diagonal_mul]
    ring
  rw [hmul, ← e4.sum_comp, Fin.sum_univ_four]
  have hv0 : (e4 0).1 = 0 := rfl
  have hv1 : (e4 1).1 = 1 := rfl
  have hv2 : (e4 2).1 = 2 := rfl
  have hv3 : (e4 3).1 = 3 := rfl
  rw [hv0, hv1, hv2, hv3]
  norm_num

/-- Genuine order-4 (`2 × 2 × 2 × 2`) counterexample with `d = 2` showing that at a global
minimizer `P` of `traceQuadraticObj X` over `Pᵀ *_2 B *_2 P = I_2` with distinct generalized
eigenvalues, no single scalar `λ : ℝ` can satisfy `X *_2 P = λ • (B *_2 P)`. -/
theorem not_exists_scalar_lambda_minimizer_counterexample :
    ∃ (X B : Tensor (Fin.append dimTwoTwo dimTwoTwo) ℝ)
      (P : Tensor (Fin.append dimTwoTwo (singleDim 2)) ℝ),
      IsSymmetric X ∧ IsPosDef B ∧
      mul (mul (transpose P) B) P = id (singleDim 2) ℝ ∧
      traceQuadraticObj X P = 3 ∧
      (∀ P' : Tensor (Fin.append dimTwoTwo (singleDim 2)) ℝ,
        mul (mul (transpose P') B) P' = id (singleDim 2) ℝ →
          traceQuadraticObj X P ≤ traceQuadraticObj X P') ∧
      ¬ ∃ lam : ℝ, mul X P = lam • mul B P := by
  let X := errataDiagTensor
  let B := id dimTwoTwo ℝ
  let Pmat : Matrix (Fin (∏ r, dimTwoTwo r)) (Fin 2) ℝ :=
    Matrix.of fun p r ↦ if p.1 = r.1 then 1 else 0
  let P : Tensor (Fin.append dimTwoTwo (singleDim 2)) ℝ :=
    (unfoldSliceMatrix ℝ dimTwoTwo).symm Pmat
  have hP_unf : unfoldSliceMatrix ℝ dimTwoTwo P = Pmat := LinearEquiv.apply_symm_apply _ _
  let e4 : Fin 4 ≃ Fin (∏ r, dimTwoTwo r) := finCongr prod_dimTwoTwo.symm
  have he4_val : ∀ a : Fin 4, (e4 a).1 = a.1 := fun _ ↦ rfl
  have hfeas : mul (mul (transpose P) B) P = id (singleDim 2) ℝ := by
    rw [transpose_mul_eq_id_iff_unfoldSliceMatrix, hP_unf, unfoldEquiv_id, Matrix.mul_one]
    ext r s
    rw [Matrix.mul_apply, ← e4.sum_comp]
    fin_cases r <;> fin_cases s <;>
      simp [Pmat, he4_val, Fin.sum_univ_four]
  have hval : traceQuadraticObj X P = 3 := by
    rw [traceQuadraticObj_def, trace_transpose_mul_eq_unfoldSliceMatrix, hP_unf,
      trace_errataDiag_eq, Fin.sum_univ_two]
    simp [Pmat]
    norm_num
  have hmin : ∀ P' : Tensor (Fin.append dimTwoTwo (singleDim 2)) ℝ,
      mul (mul (transpose P') B) P' = id (singleDim 2) ℝ →
        traceQuadraticObj X P ≤ traceQuadraticObj X P' := by
    intro P' hP'
    rw [hval, traceQuadraticObj_def, trace_transpose_mul_eq_unfoldSliceMatrix,
      trace_errataDiag_eq, Fin.sum_univ_two]
    have hQ : (unfoldSliceMatrix ℝ dimTwoTwo P')ᵀ * unfoldSliceMatrix ℝ dimTwoTwo P' = 1 := by
      have hm := (transpose_mul_eq_id_iff_unfoldSliceMatrix B P').mp hP'
      dsimp only [B] at hm
      rwa [unfoldEquiv_id, Matrix.mul_one] at hm
    set Q := unfoldSliceMatrix ℝ dimTwoTwo P'
    have h00 : ∑ a : Fin 4, Q (e4 a) 0 * Q (e4 a) 0 = 1 := by
      have h := congr_fun (congr_fun hQ 0) 0
      rwa [Matrix.mul_apply, ← e4.sum_comp] at h
    have h11 : ∑ a : Fin 4, Q (e4 a) 1 * Q (e4 a) 1 = 1 := by
      have h := congr_fun (congr_fun hQ 1) 1
      rwa [Matrix.mul_apply, ← e4.sum_comp] at h
    have h01 : ∑ a : Fin 4, Q (e4 a) 0 * Q (e4 a) 1 = 0 := by
      have h := congr_fun (congr_fun hQ 0) 1
      rwa [Matrix.mul_apply, ← e4.sum_comp] at h
    rw [Fin.sum_univ_four] at h00 h11 h01
    have hrow0 : Q (e4 0) 0 ^ 2 + Q (e4 0) 1 ^ 2 ≤ 1 := by
      have hdiff :
          (Q (e4 0) 0 ^ 2 + Q (e4 0) 1 ^ 2) - (Q (e4 0) 0 ^ 2 + Q (e4 0) 1 ^ 2) ^ 2 =
            (Q (e4 0) 0 * Q (e4 1) 0 + Q (e4 0) 1 * Q (e4 1) 1) ^ 2 +
              (Q (e4 0) 0 * Q (e4 2) 0 + Q (e4 0) 1 * Q (e4 2) 1) ^ 2 +
              (Q (e4 0) 0 * Q (e4 3) 0 + Q (e4 0) 1 * Q (e4 3) 1) ^ 2 := by
        linear_combination
          -Q (e4 0) 0 ^ 2 * h00 - Q (e4 0) 1 ^ 2 * h11 - 2 * Q (e4 0) 0 * Q (e4 0) 1 * h01
      nlinarith [sq_nonneg (Q (e4 0) 0 * Q (e4 1) 0 + Q (e4 0) 1 * Q (e4 1) 1),
        sq_nonneg (Q (e4 0) 0 * Q (e4 2) 0 + Q (e4 0) 1 * Q (e4 2) 1),
        sq_nonneg (Q (e4 0) 0 * Q (e4 3) 0 + Q (e4 0) 1 * Q (e4 3) 1),
        sq_nonneg (Q (e4 0) 0 ^ 2 + Q (e4 0) 1 ^ 2 - 1)]
    nlinarith [sq_nonneg (Q (e4 2) 0), sq_nonneg (Q (e4 2) 1),
      sq_nonneg (Q (e4 3) 0), sq_nonneg (Q (e4 3) 1)]
  have hnoscalar : ¬ ∃ lam : ℝ, mul X P = lam • mul B P := by
    rintro ⟨lam, hlam⟩
    have hm := congr_arg (unfoldSliceMatrix ℝ dimTwoTwo) hlam
    rw [LinearEquiv.map_smul, unfoldSliceMatrix_mul, unfoldSliceMatrix_mul, hP_unf,
      unfoldEquiv_errataDiagTensor, unfoldEquiv_id, Matrix.one_mul] at hm
    have h0 := congr_fun (congr_fun hm (e4 0)) 0
    have h1 := congr_fun (congr_fun hm (e4 1)) 1
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Pmat, Matrix.of_apply,
      he4_val] at h0 h1
    norm_num at h0 h1
    linarith
  exact ⟨X, B, P, isSymmetric_diagonal _, isPosDef_id dimTwoTwo, hfeas, hval, hmin, hnoscalar⟩

/-- Genuine order-4 (`2 × 2 × 2 × 2`) counterexample with `d = 1` exhibiting a feasible
KKT-stationary generalized eigen-tensor `P_max` (`X *_2 P_max = 4 • (B *_2 P_max)`) whose
objective strictly exceeds that of the global minimizer `P_min`. -/
theorem exists_kkt_stationary_not_minimizer_counterexample :
    ∃ (X B : Tensor (Fin.append dimTwoTwo dimTwoTwo) ℝ)
      (P_min P_max : Tensor (Fin.append dimTwoTwo (singleDim 1)) ℝ),
      IsSymmetric X ∧ IsPosDef B ∧
      mul (mul (transpose P_min) B) P_min = id (singleDim 1) ℝ ∧
      (∀ P' : Tensor (Fin.append dimTwoTwo (singleDim 1)) ℝ,
        mul (mul (transpose P') B) P' = id (singleDim 1) ℝ →
          traceQuadraticObj X P_min ≤ traceQuadraticObj X P') ∧
      mul (mul (transpose P_max) B) P_max = id (singleDim 1) ℝ ∧
      IsGenEigenpair X B 4 (frontalSlice P_max 0) ∧
      mul X P_max = (4 : ℝ) • mul B P_max ∧
      (∃ Λ : Tensor (Fin.append (singleDim 1) (singleDim 1)) ℝ,
        ∀ H : Tensor (Fin.append dimTwoTwo (singleDim 1)) ℝ,
          HasDerivAt (fun ε : ℝ ↦ tensorLagrangian X B (P_max + ε • H) Λ) 0 0) ∧
      traceQuadraticObj X P_min < traceQuadraticObj X P_max := by
  let X := errataDiagTensor
  let B := id dimTwoTwo ℝ
  let e4 : Fin 4 ≃ Fin (∏ r, dimTwoTwo r) := finCongr prod_dimTwoTwo.symm
  have he4_val : ∀ a : Fin 4, (e4 a).1 = a.1 := fun _ ↦ rfl
  let PminMat : Matrix (Fin (∏ r, dimTwoTwo r)) (Fin 1) ℝ :=
    Matrix.of fun p _ ↦ if p.1 = 0 then 1 else 0
  let PmaxMat : Matrix (Fin (∏ r, dimTwoTwo r)) (Fin 1) ℝ :=
    Matrix.of fun p _ ↦ if p.1 = 3 then 1 else 0
  let P_min := (unfoldSliceMatrix ℝ dimTwoTwo).symm PminMat
  let P_max := (unfoldSliceMatrix ℝ dimTwoTwo).symm PmaxMat
  have hmin_unf : unfoldSliceMatrix ℝ dimTwoTwo P_min = PminMat :=
    LinearEquiv.apply_symm_apply _ _
  have hmax_unf : unfoldSliceMatrix ℝ dimTwoTwo P_max = PmaxMat :=
    LinearEquiv.apply_symm_apply _ _
  have hfeas_min : mul (mul (transpose P_min) B) P_min = id (singleDim 1) ℝ := by
    rw [transpose_mul_eq_id_iff_unfoldSliceMatrix, hmin_unf, unfoldEquiv_id, Matrix.mul_one]
    ext r s; fin_cases r; fin_cases s
    rw [Matrix.mul_apply, ← e4.sum_comp, Fin.sum_univ_four]
    simp [PminMat, he4_val]
  have hfeas_max : mul (mul (transpose P_max) B) P_max = id (singleDim 1) ℝ := by
    rw [transpose_mul_eq_id_iff_unfoldSliceMatrix, hmax_unf, unfoldEquiv_id, Matrix.mul_one]
    ext r s; fin_cases r; fin_cases s
    rw [Matrix.mul_apply, ← e4.sum_comp, Fin.sum_univ_four]
    simp [PmaxMat, he4_val]
  have heig_max : mul X P_max = (4 : ℝ) • mul B P_max := by
    apply (unfoldSliceMatrix ℝ dimTwoTwo).injective
    rw [LinearEquiv.map_smul, unfoldSliceMatrix_mul, unfoldSliceMatrix_mul, hmax_unf,
      unfoldEquiv_errataDiagTensor, unfoldEquiv_id, Matrix.one_mul]
    ext p r; fin_cases r
    obtain ⟨a, rfl⟩ := e4.surjective p
    fin_cases a <;>
      simp [Matrix.diagonal_mul, PmaxMat, he4_val];
    norm_num
  have hgen_max : IsGenEigenpair X B 4 (frontalSlice P_max 0) := by
    refine isGenEigenpair_iff.mpr ⟨?_, ?_⟩
    · have hne : colMajorVecEquiv ℝ dimTwoTwo (frontalSlice P_max 0) ≠ 0 := by
        rw [colMajorVecEquiv_frontalSlice_eq_col]
        exact col_ne_zero_of_transpose_mul_eq_one
          ((transpose_mul_eq_id_iff_unfoldSliceMatrix B P_max).mp hfeas_max) 0
      exact fun h0 ↦ hne (by simp [h0])
    · have hfr := congr_arg (fun T ↦ frontalSlice T 0) heig_max
      rwa [frontalSlice_mul X P_max 0, frontalSlice_smul, frontalSlice_mul B P_max 0] at hfr
  have hkkt_max : ∃ Λ : Tensor (Fin.append (singleDim 1) (singleDim 1)) ℝ,
      ∀ H : Tensor (Fin.append dimTwoTwo (singleDim 1)) ℝ,
        HasDerivAt (fun ε : ℝ ↦ tensorLagrangian X B (P_max + ε • H) Λ) 0 0 := by
    refine ⟨(4 : ℝ) • id (singleDim 1) ℝ,
      (forall_hasDerivAt_tensorLagrangian_zero_iff (X := X) (B := B)
        (isSymmetric_diagonal _) (isSymmetric_id dimTwoTwo ℝ) P_max _).mpr ?_⟩
    rw [heig_max, EinsteinTensor.transpose_smul, transpose_id]
    have hadd : (4 : ℝ) • id (singleDim 1) ℝ + (4 : ℝ) • id (singleDim 1) ℝ =
        (8 : ℝ) • id (singleDim 1) ℝ := by
      funext idx; simp; ring
    rw [hadd, EinsteinTensor.mul_smul, mul_id, smul_smul]
    norm_num
  have htr_min : traceQuadraticObj X P_min = 1 := by
    rw [traceQuadraticObj_def, trace_transpose_mul_eq_unfoldSliceMatrix, hmin_unf,
      trace_errataDiag_eq, Fin.sum_univ_one]
    simp [PminMat]
  have hmin_global : ∀ P' : Tensor (Fin.append dimTwoTwo (singleDim 1)) ℝ,
      mul (mul (transpose P') B) P' = id (singleDim 1) ℝ →
        traceQuadraticObj X P_min ≤ traceQuadraticObj X P' := by
    intro P' hP'
    rw [htr_min, traceQuadraticObj_def, trace_transpose_mul_eq_unfoldSliceMatrix,
      trace_errataDiag_eq, Fin.sum_univ_one]
    have hQ : (unfoldSliceMatrix ℝ dimTwoTwo P')ᵀ * unfoldSliceMatrix ℝ dimTwoTwo P' = 1 := by
      have hm := (transpose_mul_eq_id_iff_unfoldSliceMatrix B P').mp hP'
      dsimp only [B] at hm
      rwa [unfoldEquiv_id, Matrix.mul_one] at hm
    set Q := unfoldSliceMatrix ℝ dimTwoTwo P'
    have h00 : ∑ a : Fin 4, Q (e4 a) 0 * Q (e4 a) 0 = 1 := by
      have h := congr_fun (congr_fun hQ 0) 0
      rwa [Matrix.mul_apply, ← e4.sum_comp] at h
    rw [Fin.sum_univ_four] at h00
    nlinarith [sq_nonneg (Q (e4 1) 0), sq_nonneg (Q (e4 2) 0), sq_nonneg (Q (e4 3) 0)]
  have htr_max : traceQuadraticObj X P_max = 4 := by
    rw [traceQuadraticObj_def, trace_transpose_mul_eq_unfoldSliceMatrix, hmax_unf,
      trace_errataDiag_eq, Fin.sum_univ_one]
    simp [PmaxMat]
  exact ⟨X, B, P_min, P_max, isSymmetric_diagonal _, isPosDef_id dimTwoTwo,
    hfeas_min, hmin_global, hfeas_max, hgen_max, heig_max, hkkt_max, by linarith⟩

end TensorLagrangianAndKKT

/-! ### 4. Frobenius-Norm Minimization and Maximization via E-SVD Left Singular Tensors -/

section FrobeniusNormESVD

/-- Norm-to-trace identity `‖Pᵀ *_m X‖_F^2 = trace (Pᵀ *_m (X *_n Xᵀ) *_m P)`. -/
theorem frobeniusNorm_sq_transpose_mul_eq_trace {m n d : ℕ} {I : Fin m → ℕ} {K : Fin n → ℕ}
    (X : Tensor (Fin.append I K) ℝ) (P : Tensor (Fin.append I (singleDim d)) ℝ) :
    frobeniusNorm (mul (transpose P) X) ^ 2 =
      trace (mul (mul (transpose P) (mul X (transpose X))) P) := by
  rw [frobeniusNorm_sq_eq_trace_mul_transpose, EinsteinTensor.transpose_mul,
    EinsteinTensor.transpose_transpose]
  simp only [EinsteinTensor.mul_assoc]

/-- Lower bound on `‖Pᵀ *_m X‖_F^2` over orthonormal `P`: at least the sum of the `d` smallest
eigenvalues of the Gram tensor `X *_n Xᵀ`. -/
theorem sum_eigenvaluesInc_le_frobeniusNorm_sq_transpose_mul {m n d : ℕ}
    {I : Fin m → ℕ} {K : Fin n → ℕ} (hd : d ≤ ∏ r, I r)
    (X : Tensor (Fin.append I K) ℝ)
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) :
    ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
          (isSymmetric_mul_transpose X)).eigenvaluesInc
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ ≤
      frobeniusNorm (mul (transpose P) X) ^ 2 := by
  rw [frobeniusNorm_sq_transpose_mul_eq_trace]
  exact sum_symmEigenvaluesInc_le_trace hd (isSymmetric_mul_transpose X) hP

/-- Upper bound on `‖Pᵀ *_m X‖_F^2` over orthonormal `P`: at most the sum of the `d` largest
eigenvalues of the Gram tensor `X *_n Xᵀ`. -/
theorem frobeniusNorm_sq_transpose_mul_le_sum_eigenvalues₀ {m n d : ℕ}
    {I : Fin m → ℕ} {K : Fin n → ℕ} (hd : d ≤ ∏ r, I r)
    (X : Tensor (Fin.append I K) ℝ)
    {P : Tensor (Fin.append I (singleDim d)) ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ) :
    frobeniusNorm (mul (transpose P) X) ^ 2 ≤
      ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
          (isSymmetric_mul_transpose X)).eigenvalues₀
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ := by
  rw [frobeniusNorm_sq_transpose_mul_eq_trace]
  exact trace_le_sum_symmEigenvalues₀ hd (isSymmetric_mul_transpose X) hP

private lemma eigenvalues₀_eq_of_unitary_diagonal {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsHermitian)
    (U : unitaryGroup (Fin n) ℝ) {μ : Fin n → ℝ} (hμ : Antitone μ)
    (hcol : ∀ k : Fin n,
      G *ᵥ (fun p ↦ (U : Matrix (Fin n) (Fin n) ℝ) p k) =
        μ k • (fun p ↦ (U : Matrix (Fin n) (Fin n) ℝ) p k)) :
    ∀ k : Fin n, hG.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) = μ k := by
  intro k
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let hT := isSymmetric_toEuclideanLin_iff.mpr hG
  let eFun : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ WithLp.toLp 2 (fun p ↦ (U : Matrix (Fin n) (Fin n) ℝ) p j)
  have hUTU : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.star_mul_self_of_mem U.2
  have heFun : Orthonormal ℝ eFun := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    have hdot : ⟪eFun i, eFun j⟫_ℝ = ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * U) i j := by
      rw [PiLp.inner_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [eFun, RCLike.inner_apply, mul_comm]
    rw [hdot, hUTU, Matrix.one_apply]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range eFun) := by
    have hcard : Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin]
    exact (heFun.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  let bU : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk heFun hspan
  have hbeig : ∀ j : Fin n, G.toEuclideanLin (bU j) = (μ j : ℝ) • bU j := fun j ↦ by
    simp only [bU, OrthonormalBasis.coe_mk]
    ext p
    exact congr_fun (hcol j) p
  have hspec := hT.eigenvalues_eq_of_eigenbasis hn bU hμ hbeig
  have hcast := hT.eigenvalues_cast finrank_euclideanSpace hn (Fintype.card_fin n)
    (Fin.cast (Fintype.card_fin n).symm k)
  rw [IsHermitian.eigenvalues₀]
  exact hcast.trans (congr_fun hspec k)

/-- Exact identification of the descending eigenvalues of `X *_n Xᵀ` with the padded squared
singular values `σ_k^2` from any E-SVD of `X`. -/
theorem esvd_gram_eigenvalues₀ {m n : ℕ} {I : Fin m → ℕ} {K : Fin n → ℕ}
    {X : Tensor (Fin.append I K) ℝ} {U : Tensor (Fin.append I I) ℝ}
    {V : Tensor (Fin.append K K) ℝ}
    {σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ}
    (hU : IsUnitary U) (hV : IsUnitary V)
    (hσ_nn : ∀ t, 0 ≤ σ t) (hσ_anti : Antitone σ)
    (hX : X = mul (mul U (rectDiagTensor I K σ)) (transpose V))
    (k : Fin (∏ r, I r)) :
    ((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
      (isSymmetric_mul_transpose X)).eigenvalues₀
      (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k) =
      if h : k.1 < min (∏ r, I r) (∏ s, K s) then σ ⟨k.1, h⟩ ^ 2 else 0 := by
  let Umat : unitaryGroup (Fin (∏ r, I r)) ℝ :=
    ⟨unfoldEquiv ℝ I I U, (isUnitary_iff_mem_unitaryGroup U).mp hU⟩
  let Vmat : unitaryGroup (Fin (∏ s, K s)) ℝ :=
    ⟨unfoldEquiv ℝ K K V, (isUnitary_iff_mem_unitaryGroup V).mp hV⟩
  have hXmat : unfoldEquiv ℝ I K X =
      (Umat : Matrix (Fin (∏ r, I r)) (Fin (∏ r, I r)) ℝ) *
        Matrix.rectDiagMatrix (𝕜 := ℝ) σ *
        (Vmat : Matrix (Fin (∏ s, K s)) (Fin (∏ s, K s)) ℝ)ᵀ := by
    rw [hX, unfoldEquiv_mul, unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_rectDiagTensor]
  let μ : Fin (∏ r, I r) → ℝ :=
    fun p ↦ if h : p.1 < min (∏ r, I r) (∏ s, K s) then σ ⟨p.1, h⟩ ^ 2 else 0
  have hμ_anti : Antitone μ := fun p q hpq ↦ by
    by_cases hq : q.1 < min (∏ r, I r) (∏ s, K s)
    · have hp : p.1 < min (∏ r, I r) (∏ s, K s) := lt_of_le_of_lt hpq hq
      simp only [μ, hp, hq, ↓reduceDIte]
      have hle : σ ⟨q.1, hq⟩ ≤ σ ⟨p.1, hp⟩ := hσ_anti hpq
      exact pow_le_pow_left₀ (hσ_nn ⟨q.1, hq⟩) hle 2
    · simp only [μ, hq, ↓reduceDIte]
      by_cases hp : p.1 < min (∏ r, I r) (∏ s, K s)
      · simp only [hp, ↓reduceDIte]; exact sq_nonneg _
      · simp [hp]
  have hfull : Matrix.IsUnitaryFullSVD (unfoldEquiv ℝ I K X) Umat σ Vmat :=
    (Matrix.isUnitaryFullSVD_iff).mpr ⟨hσ_nn, hσ_anti, by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hXmat⟩
  have hmul := Matrix.mul_conjTranspose_mul_eq_of_isUnitaryFullSVD hfull
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.rectDiagMatrix_mul_conjTranspose] at hmul
  have hdiag : (unfoldEquiv ℝ I K X * (unfoldEquiv ℝ I K X)ᵀ) *
      (Umat : Matrix (Fin (∏ r, I r)) (Fin (∏ r, I r)) ℝ) =
      (Umat : Matrix (Fin (∏ r, I r)) (Fin (∏ r, I r)) ℝ) * Matrix.diagonal μ := by
    refine hmul.trans ?_
    congr 2; ext p; simp only [μ]; split_ifs <;> simp [star_trivial, sq]
  have hG_eq : unfoldEquiv ℝ I I (mul X (transpose X)) =
      unfoldEquiv ℝ I K X * (unfoldEquiv ℝ I K X)ᵀ := by
    rw [unfoldEquiv_mul, unfoldEquiv_transpose]
  have hcol : ∀ p : Fin (∏ r, I r),
      unfoldEquiv ℝ I I (mul X (transpose X)) *ᵥ
        (fun q ↦ (Umat : Matrix (Fin (∏ r, I r)) (Fin (∏ r, I r)) ℝ) q p) =
        μ p • (fun q ↦ (Umat : Matrix (Fin (∏ r, I r)) (Fin (∏ r, I r)) ℝ) q p) := fun p ↦ by
    rw [hG_eq]
    ext q
    have hqp := congr_fun (congr_fun hdiag q) p
    rw [Matrix.mul_diagonal] at hqp
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hqp
  exact eigenvalues₀_eq_of_unitary_diagonal
    ((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
      (isSymmetric_mul_transpose X))
    Umat hμ_anti hcol k

/-- Exact identification of the ascending eigenvalues of `X *_n Xᵀ` with the reversed padded
squared singular values from any E-SVD of `X`. -/
theorem esvd_gram_eigenvaluesInc {m n : ℕ} {I : Fin m → ℕ} {K : Fin n → ℕ}
    {X : Tensor (Fin.append I K) ℝ} {U : Tensor (Fin.append I I) ℝ}
    {V : Tensor (Fin.append K K) ℝ}
    {σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ}
    (hU : IsUnitary U) (hV : IsUnitary V)
    (hσ_nn : ∀ t, 0 ≤ σ t) (hσ_anti : Antitone σ)
    (hX : X = mul (mul U (rectDiagTensor I K σ)) (transpose V))
    (k : Fin (∏ r, I r)) :
    ((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
      (isSymmetric_mul_transpose X)).eigenvaluesInc
      (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k) =
      if h : (Fin.rev k).1 < min (∏ r, I r) (∏ s, K s) then σ ⟨(Fin.rev k).1, h⟩ ^ 2 else 0 := by
  have hrev : (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k).rev =
      Fin.cast (Fintype.card_fin (∏ r, I r)).symm (Fin.rev k) := by
    ext; simp [Fin.val_rev, Fintype.card_fin]
  rw [Matrix.IsHermitian.eigenvaluesInc_def, hrev]
  exact esvd_gram_eigenvalues₀ hU hV hσ_nn hσ_anti hX (Fin.rev k)

private lemma transpose_mul_ofFrontalSlices_colSlice_eq_id {m d : ℕ} {I : Fin m → ℕ}
    {U : Tensor (Fin.append I I) ℝ} (hU : IsUnitary U)
    {idx : Fin d → MultiIdx I} (hidx : Function.Injective idx) :
    mul (transpose (ofFrontalSlices fun r ↦ colSlice U (idx r)))
      (ofFrontalSlices fun r ↦ colSlice U (idx r)) = id (singleDim d) ℝ := by
  apply (unfoldMatrix ℝ d d).injective
  rw [unfoldMatrix_id]
  ext r s
  rw [unfoldMatrix_apply, mul_apply_multiIdxAppend, Matrix.one_apply]
  have hsum : (∑ i : MultiIdx I,
      transpose (ofFrontalSlices fun t ↦ colSlice U (idx t))
          (multiIdxAppend (singleDim d) I (fun _ ↦ r) i) *
        (ofFrontalSlices fun t ↦ colSlice U (idx t))
          (multiIdxAppend I (singleDim d) i (fun _ ↦ s))) =
      frobeniusInner (colSlice U (idx r)) (colSlice U (idx s)) := by
    rw [frobeniusInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [transpose_apply_multiIdxAppend, ofFrontalSlices_apply_multiIdxAppend,
      ofFrontalSlices_apply_multiIdxAppend]
  rw [hsum, frobeniusInner_colSlice_of_transpose_mul_eq_id (isUnitary_iff.mp hU).1]
  simp only [hidx.eq_iff]

private lemma trace_of_orthonormal_eigenpairs {m d : ℕ} {I : Fin m → ℕ}
    {G : Tensor (Fin.append I I) ℝ} {P : Tensor (Fin.append I (singleDim d)) ℝ}
    {μ : Fin d → ℝ}
    (hP : mul (transpose P) P = id (singleDim d) ℝ)
    (heig : ∀ r : Fin d, mulVec G (frontalSlice P r) = μ r • frontalSlice P r) :
    trace (mul (mul (transpose P) G) P) = ∑ r : Fin d, μ r := by
  rw [EinsteinTensor.mul_assoc, ← frobeniusInner_eq_trace_transpose_mul,
    frobeniusInner_eq_sum_frontalSlice]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hunit : frobeniusInner (frontalSlice P r) (frontalSlice P r) = 1 := by
    have hentry :=
      congr_fun hP (multiIdxAppend (singleDim d) (singleDim d) (fun _ ↦ r) (fun _ ↦ r))
    simp only [mul_apply_multiIdxAppend, id_apply_multiIdxAppend, ↓reduceIte] at hentry
    rw [frobeniusInner_def]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hentry
    rw [transpose_apply_multiIdxAppend, frontalSlice_apply]
  rw [frontalSlice_mul, heig r, frobeniusInner_def]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ i : MultiIdx I, frontalSlice P r i * (μ r * frontalSlice P r i)
      = μ r * ∑ i : MultiIdx I, frontalSlice P r i * frontalSlice P r i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = μ r := by rw [← frobeniusInner_def, hunit, mul_one]

/-- Explicit E-SVD attainment for Frobenius-norm minimization: given any E-SVD
`X = U *_m rectDiagTensor I K σ *_n Vᵀ` and `d ≤ ∏ r, I r`, assembling `P` from the `d` trailing
left singular slices of `U` produces an orthonormal projection tensor whose slices are
eigen-tensors of `X *_n Xᵀ` and which attains the exact global minimum of
`‖P'ᵀ *_m X‖_F^2` over all orthonormal `P'`. -/
theorem esvd_leftSingular_min_attainment {m n d : ℕ} {I : Fin m → ℕ} {K : Fin n → ℕ}
    (hd : d ≤ ∏ r, I r)
    {X : Tensor (Fin.append I K) ℝ} {U : Tensor (Fin.append I I) ℝ}
    {V : Tensor (Fin.append K K) ℝ}
    {σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ}
    (hU : IsUnitary U) (hV : IsUnitary V)
    (hσ_nn : ∀ t, 0 ≤ σ t) (hσ_anti : Antitone σ)
    (hX : X = mul (mul U (rectDiagTensor I K σ)) (transpose V)) :
    let P : Tensor (Fin.append I (singleDim d)) ℝ :=
      ofFrontalSlices fun r : Fin d ↦
        colSlice U ((colMajorEquiv I).symm (Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩))
    mul (transpose P) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        frontalSlice P r =
          colSlice U ((colMajorEquiv I).symm (Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩))) ∧
      (∀ r : Fin d,
        IsEigenpair (mul X (transpose X))
          (((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
            (isSymmetric_mul_transpose X)).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice P r)) ∧
      frobeniusNorm (mul (transpose P) X) ^ 2 =
        ∑ r : Fin d,
          (if h : (Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩).1 < min (∏ i, I i) (∏ j, K j) then
            σ ⟨(Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩).1, h⟩ ^ 2
          else 0) ∧
      frobeniusNorm (mul (transpose P) X) ^ 2 =
        ∑ r : Fin d,
          ((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
            (isSymmetric_mul_transpose X)).eigenvaluesInc
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ ∧
      (∀ P' : Tensor (Fin.append I (singleDim d)) ℝ,
        mul (transpose P') P' = id (singleDim d) ℝ →
          frobeniusNorm (mul (transpose P) X) ^ 2 ≤
            frobeniusNorm (mul (transpose P') X) ^ 2) := by
  intro P
  let idx : Fin d → MultiIdx I :=
    fun r ↦ (colMajorEquiv I).symm (Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩)
  have hidx_inj : Function.Injective idx := fun r s hrs ↦ by
    have h1 := (colMajorEquiv I).symm.injective hrs
    have h2 := Fin.rev_injective h1
    exact Fin.ext (Fin.mk.inj h2)
  have hP_orth : mul (transpose P) P = id (singleDim d) ℝ :=
    transpose_mul_ofFrontalSlices_colSlice_eq_id hU hidx_inj
  have hP_slice : ∀ r : Fin d, frontalSlice P r = colSlice U (idx r) := fun r ↦
    congr_fun (frontalSlice_ofFrontalSlices _) r
  have heig : ∀ r : Fin d,
      IsEigenpair (mul X (transpose X))
        (((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
          (isSymmetric_mul_transpose X)).eigenvaluesInc
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
        (frontalSlice P r) := fun r ↦ by
    have hcast :
        (⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ :
          Fin (Fintype.card (Fin (∏ r, I r)))) =
        Fin.cast (Fintype.card_fin (∏ r, I r)).symm ⟨r.1, lt_of_lt_of_le r.2 hd⟩ := Fin.ext rfl
    rw [hP_slice r, hcast, esvd_gram_eigenvaluesInc hU hV hσ_nn hσ_anti hX]
    simpa [idx] using colSlice_left_isEigenpair_of_eq_esvd hU hV hX (idx r)
  have hval_eig : frobeniusNorm (mul (transpose P) X) ^ 2 =
      ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
          (isSymmetric_mul_transpose X)).eigenvaluesInc
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ := by
    rw [frobeniusNorm_sq_transpose_mul_eq_trace]
    exact trace_of_orthonormal_eigenpairs hP_orth fun r ↦ (isEigenpair_iff.mp (heig r)).2
  have hval_sv : frobeniusNorm (mul (transpose P) X) ^ 2 =
      ∑ r : Fin d,
        (if h : (Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩).1 < min (∏ i, I i) (∏ j, K j) then
          σ ⟨(Fin.rev ⟨r.1, lt_of_lt_of_le r.2 hd⟩).1, h⟩ ^ 2
        else 0) := by
    rw [hval_eig]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcast :
        (⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ :
          Fin (Fintype.card (Fin (∏ r, I r)))) =
        Fin.cast (Fintype.card_fin (∏ r, I r)).symm ⟨r.1, lt_of_lt_of_le r.2 hd⟩ := Fin.ext rfl
    rw [hcast]
    exact esvd_gram_eigenvaluesInc hU hV hσ_nn hσ_anti hX _
  refine ⟨hP_orth, hP_slice, heig, hval_sv, hval_eig, fun P' hP' ↦ ?_⟩
  rw [hval_eig]
  exact sum_eigenvaluesInc_le_frobeniusNorm_sq_transpose_mul hd X hP'

/-- Explicit E-SVD attainment for Frobenius-norm maximization: given any E-SVD
`X = U *_m rectDiagTensor I K σ *_n Vᵀ` and `d ≤ ∏ r, I r`, assembling `P` from the `d` leading
left singular slices of `U` produces an orthonormal projection tensor whose slices are
eigen-tensors of `X *_n Xᵀ` and which attains the exact global maximum
`∑_{r < d} σ_r^2` of `‖P'ᵀ *_m X‖_F^2` over all orthonormal `P'`. -/
theorem esvd_leftSingular_max_attainment {m n d : ℕ} {I : Fin m → ℕ} {K : Fin n → ℕ}
    (hd : d ≤ ∏ r, I r)
    {X : Tensor (Fin.append I K) ℝ} {U : Tensor (Fin.append I I) ℝ}
    {V : Tensor (Fin.append K K) ℝ}
    {σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ}
    (hU : IsUnitary U) (hV : IsUnitary V)
    (hσ_nn : ∀ t, 0 ≤ σ t) (hσ_anti : Antitone σ)
    (hX : X = mul (mul U (rectDiagTensor I K σ)) (transpose V)) :
    let P : Tensor (Fin.append I (singleDim d)) ℝ :=
      ofFrontalSlices fun r : Fin d ↦
        colSlice U ((colMajorEquiv I).symm ⟨r.1, lt_of_lt_of_le r.2 hd⟩)
    mul (transpose P) P = id (singleDim d) ℝ ∧
      (∀ r : Fin d,
        frontalSlice P r = colSlice U ((colMajorEquiv I).symm ⟨r.1, lt_of_lt_of_le r.2 hd⟩)) ∧
      (∀ r : Fin d,
        IsEigenpair (mul X (transpose X))
          (((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
            (isSymmetric_mul_transpose X)).eigenvalues₀
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
          (frontalSlice P r)) ∧
      frobeniusNorm (mul (transpose P) X) ^ 2 =
        ∑ r : Fin d,
          (if h : r.1 < min (∏ i, I i) (∏ j, K j) then σ ⟨r.1, h⟩ ^ 2 else 0) ∧
      frobeniusNorm (mul (transpose P) X) ^ 2 =
        ∑ r : Fin d,
          ((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
            (isSymmetric_mul_transpose X)).eigenvalues₀
            ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ ∧
      (∀ P' : Tensor (Fin.append I (singleDim d)) ℝ,
        mul (transpose P') P' = id (singleDim d) ℝ →
          frobeniusNorm (mul (transpose P') X) ^ 2 ≤
            frobeniusNorm (mul (transpose P) X) ^ 2) := by
  intro P
  let idx : Fin d → MultiIdx I :=
    fun r ↦ (colMajorEquiv I).symm ⟨r.1, lt_of_lt_of_le r.2 hd⟩
  have hidx_inj : Function.Injective idx := fun r s hrs ↦ by
    have h1 := (colMajorEquiv I).symm.injective hrs
    exact Fin.ext (Fin.mk.inj h1)
  have hP_orth : mul (transpose P) P = id (singleDim d) ℝ :=
    transpose_mul_ofFrontalSlices_colSlice_eq_id hU hidx_inj
  have hP_slice : ∀ r : Fin d, frontalSlice P r = colSlice U (idx r) := fun r ↦
    congr_fun (frontalSlice_ofFrontalSlices _) r
  have heig : ∀ r : Fin d,
      IsEigenpair (mul X (transpose X))
        (((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
          (isSymmetric_mul_transpose X)).eigenvalues₀
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩)
        (frontalSlice P r) := fun r ↦ by
    have hcast :
        (⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ :
          Fin (Fintype.card (Fin (∏ r, I r)))) =
        Fin.cast (Fintype.card_fin (∏ r, I r)).symm ⟨r.1, lt_of_lt_of_le r.2 hd⟩ := Fin.ext rfl
    rw [hP_slice r, hcast, esvd_gram_eigenvalues₀ hU hV hσ_nn hσ_anti hX]
    simpa [idx] using colSlice_left_isEigenpair_of_eq_esvd hU hV hX (idx r)
  have hval_eig : frobeniusNorm (mul (transpose P) X) ^ 2 =
      ∑ r : Fin d,
        ((isSymmetric_iff_isHermitian_unfoldEquiv (mul X (transpose X))).mp
          (isSymmetric_mul_transpose X)).eigenvalues₀
          ⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ := by
    rw [frobeniusNorm_sq_transpose_mul_eq_trace]
    exact trace_of_orthonormal_eigenpairs hP_orth fun r ↦ (isEigenpair_iff.mp (heig r)).2
  have hval_sv : frobeniusNorm (mul (transpose P) X) ^ 2 =
      ∑ r : Fin d,
        (if h : r.1 < min (∏ i, I i) (∏ j, K j) then σ ⟨r.1, h⟩ ^ 2 else 0) := by
    rw [hval_eig]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcast :
        (⟨r.1, lt_of_lt_of_le r.2 (hd.trans_eq (Fintype.card_fin _).symm)⟩ :
          Fin (Fintype.card (Fin (∏ r, I r)))) =
        Fin.cast (Fintype.card_fin (∏ r, I r)).symm ⟨r.1, lt_of_lt_of_le r.2 hd⟩ := Fin.ext rfl
    rw [hcast]
    exact esvd_gram_eigenvalues₀ hU hV hσ_nn hσ_anti hX _
  refine ⟨hP_orth, hP_slice, heig, hval_sv, hval_eig, fun P' hP' ↦ ?_⟩
  rw [hval_eig]
  exact frobeniusNorm_sq_transpose_mul_le_sum_eigenvalues₀ hd X hP'

end FrobeniusNormESVD

end Papers.arxiv_2403_18171
