module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson,
   P. N. Smith, C. C. Pain, "Coarsening and parallelism with reduction multigrids for hyperbolic
   Boltzmann transport", arXiv:2408.08262, https://arxiv.org/abs/2408.08262. Original paper
   UK Ministry of Defence © Crown owned copyright 2024/AWE, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.SchurMultigrid
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

/-!
# Reduction Multigrid and Fixed-Sparsity GMRES Polynomials (AIRG)

Formalization of the two-grid reduction multigrid framework and fixed-sparsity GMRES polynomial
approximate inverses (AIRG) for asymmetric linear systems:

1. **Coarse/fine (CF) block splitting and grid-transfer operators**: `cfBlockMatrix` on `F ⊕ C`,
   `onePointProlongator`, `approxProlongator`, `idealProlongator`, `approxRestrictor`,
   `idealRestrictor`, the index bridge `cfSumEquiv` to `Matrix.idealProlongation`, exact
   Schur-complement coarse-grid preservation `idealRestrictor_mul_cfBlockMatrix_mul_fromRows`
   (independent of the prolongation weights `W`), approximate Schur-complement coarse operator
   `approxRestrictor_mul_cfBlockMatrix_mul_onePoint`, and exact two-grid error annihilation
   `fPointSmoother_mul_amgErrorPropagation_ideal` alongside the exact approximate two-grid error
   block decomposition `fPointSmoother_mul_amgErrorPropagation_approx`.
2. **GMRES polynomials and tall-skinny QR least-squares formulation**: `gmresMatrixPoly`,
   `krylovPowerMatrix`, `qrUpperRight`, exact QR residual reduction
   `krylovResidual_eq_qr_mulVec` and Euclidean norm preservation `norm_krylovResidual_eq_qr`, and
   Elman's accretive residual contraction bound `gmresMatrixPoly_residual_bound_of_re_inner_ge`
   bridged to `Matrix.gmresIterate`.
3. **Fixed-sparsity matrix power polynomials and locality**: `fixedSparsityPattern`,
   `fixedSparsityPower`, `fixedSparsityGmresPoly`, `supportPattern_fixedSparsityPower_subset`,
   distance-2 restrictor stencil locality `distanceTwoRestrictor_locality`, 1-ring halo row
   independence `fixedSparsityPower_one_row_eq_of_eq_on_nbrs` (with sharpness witness
   `exists_fixedSparsityPower_one_three_row_ne_of_eq_on_nbrs` at degree 3 and arbitrary-degree
   iterated sparse powers `iteratedFixedSparsityPower`), and diagonal preservation
   `isDiag_fixedSparsityGmresPoly_of_isDiag`.

## Main declarations

- CF splitting, grid-transfer operators, and two-grid error propagation: `cfBlockMatrix`,
  `cfBlockMatrix_def`, `cfBlockMatrix_apply₁₁`, `cfBlockMatrix_apply₁₂`, `cfBlockMatrix_apply₂₁`,
  `cfBlockMatrix_apply₂₂`, `onePointProlongator`, `onePointProlongator_def`,
  `onePointProlongator_apply_inl`, `onePointProlongator_apply_inr`, `approxProlongator`,
  `approxProlongator_def`, `approxProlongator_apply_inl`, `approxProlongator_apply_inr`,
  `approxProlongator_zero_left`, `idealProlongator`, `idealProlongator_def`,
  `idealProlongator_apply_inl`, `idealProlongator_apply_inr`,
  `idealProlongator_eq_approxProlongator`, `approxRestrictor`, `approxRestrictor_def`,
  `approxRestrictor_apply_inl`, `approxRestrictor_apply_inr`, `idealRestrictor`,
  `idealRestrictor_def`, `idealRestrictor_apply_inl`, `idealRestrictor_apply_inr`,
  `idealRestrictor_eq_approxRestrictor`, `cfSumEquiv`, `cfSumEquiv_def`,
  `cfSumEquiv_apply_inl`, `cfSumEquiv_apply_inr`, `cfSumEquiv_symm_apply_inl`,
  `cfSumEquiv_symm_apply_inr`, `idealProlongator_submatrix_cfSumEquiv_symm`,
  `idealProlongation_submatrix_cfSumEquiv`, `cfBlockMatrix_submatrix_cfSumEquiv_symm`,
  `idealRestrictor_mul_cfBlockMatrix_mul_fromRows`,
  `idealRestrictor_mul_cfBlockMatrix_mul_idealProlongator`,
  `idealRestrictor_mul_cfBlockMatrix_mul_onePoint`,
  `approxRestrictor_mul_cfBlockMatrix_mul_onePoint`, `fPointSmoother`, `fPointSmoother_def`,
  `fPointSmoother_cfBlockMatrix`, `fPointSmoother_apply₁₁`, `fPointSmoother_apply₁₂`,
  `fPointSmoother_apply₂₁`, `fPointSmoother_apply₂₂`,
  `fPointSmoother_mul_amgErrorPropagation_ideal`,
  `fPointSmoother_mul_amgErrorPropagation_approx`,
  `fPointSmoother_mul_amgErrorPropagation_approx_of_isUnit`.
- GMRES polynomials and QR least-squares formulation: `gmresMatrixPoly`, `gmresMatrixPoly_def`,
  `gmresMatrixPoly_apply`, `gmresMatrixPoly_zero`, `gmresMatrixPoly_mulVec`,
  `krylovPowerMatrix`, `krylovPowerMatrix_def`, `krylovPowerMatrix_apply`,
  `krylovPowerMatrix_mulVec_single`, `qrUpperRight`, `qrUpperRight_def`, `qrUpperRight_apply`,
  `krylovResidual_eq_qr_mulVec`, `norm_krylovResidual_eq_qr`,
  `gmresIterate_zero_eq_gmresMatrixPoly`, `gmresMatrixPoly_residual_bound_of_re_inner_ge`,
  `gmresMatrixPoly_residual_bound_pi_of_re_inner_ge`.
- Fixed-sparsity matrix power polynomials and locality: `fixedSparsityPattern`,
  `fixedSparsityPattern_def`, `mem_fixedSparsityPattern_iff`,
  `mem_fixedSparsityPattern_one_iff`, `fixedSparsityPower`, `fixedSparsityPower_def`,
  `fixedSparsityPower_zero`, `fixedSparsityPower_one`, `fixedSparsityPower_of_le_one`,
  `fixedSparsityPower_of_two_le`, `fixedSparsityPower_apply`, `fixedSparsityPower_apply_of_mem`,
  `fixedSparsityPower_apply_of_notMem`, `fixedSparsityGmresPoly`, `fixedSparsityGmresPoly_def`,
  `fixedSparsityGmresPoly_apply`, `fixedSparsityGmresPoly_zero`,
  `supportPattern_fixedSparsityPower_subset`, `distanceTwoRestrictor_locality`,
  `fixedSparsityPower_one_row_eq_of_eq_on_nbrs`,
  `fixedSparsityGmresPoly_one_row_eq_of_eq_on_nbrs`,
  `exists_fixedSparsityPower_one_three_row_ne_of_eq_on_nbrs`,
  `iteratedFixedSparsityPower`, `iteratedFixedSparsityPower_zero`,
  `iteratedFixedSparsityPower_one`, `iteratedFixedSparsityPower_add_two`,
  `iteratedFixedSparsityPower_add_two_apply`,
  `iteratedFixedSparsityPower_eq_fixedSparsityPower_of_le_two`,
  `supportPattern_iteratedFixedSparsityPower_subset`,
  `iteratedFixedSparsityPower_one_row_eq_of_eq_on_nbrs`, `iteratedFixedSparsityGmresPoly`,
  `iteratedFixedSparsityGmresPoly_def`, `iteratedFixedSparsityGmresPoly_apply`,
  `iteratedFixedSparsityGmresPoly_zero`,
  `iteratedFixedSparsityGmresPoly_one_row_eq_of_eq_on_nbrs`,
  `isDiag_fixedSparsityPower_of_isDiag`, `isDiag_fixedSparsityGmresPoly_of_isDiag`,
  `exists_reductionMultigrid_twoGrid_exact_witness`,
  `exists_distanceTwoRestrictor_and_isDiag_witness`.

## Source correspondence

- `paper.tex`, Section  and Subsection
  :
  - : `cfBlockMatrix`, `cfSumEquiv`, `cfBlockMatrix_submatrix_cfSumEquiv_symm`.
  - : `onePointProlongator`, `approxProlongator`, `idealProlongator`,
    `approxRestrictor`, `idealRestrictor`, `idealProlongator_submatrix_cfSumEquiv_symm`,
    `idealRestrictor_mul_cfBlockMatrix_mul_fromRows`,
    `approxRestrictor_mul_cfBlockMatrix_mul_onePoint`, `fPointSmoother`,
    `fPointSmoother_mul_amgErrorPropagation_ideal`,
    `fPointSmoother_mul_amgErrorPropagation_approx`.
  -  and tall-skinny QR setup: `gmresMatrixPoly`, `krylovPowerMatrix`,
    `qrUpperRight`, `krylovResidual_eq_qr_mulVec`, `norm_krylovResidual_eq_qr`,
    `gmresMatrixPoly_residual_bound_of_re_inner_ge`.
  -  and distance-2 / 1-ring halo locality: `fixedSparsityPattern`,
    `fixedSparsityPower`, `fixedSparsityGmresPoly`, `supportPattern_fixedSparsityPower_subset`,
    `distanceTwoRestrictor_locality`, `fixedSparsityPower_one_row_eq_of_eq_on_nbrs`,
    `exists_fixedSparsityPower_one_three_row_ne_of_eq_on_nbrs`,
    `iteratedFixedSparsityPower`, `iteratedFixedSparsityPower_one_row_eq_of_eq_on_nbrs`,
    `isDiag_fixedSparsityGmresPoly_of_isDiag`.

## Formalization Notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2408_08262

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. CF block splitting, ideal/approximate grid-transfer operators, and two-grid error -/

section CFBlockAndOperators

private lemma fromBlocks_sub {F C R : Type*} [Sub R]
    (A₁₁ : Matrix F F R) (A₁₂ : Matrix F C R) (A₂₁ : Matrix C F R) (A₂₂ : Matrix C C R)
    (B₁₁ : Matrix F F R) (B₁₂ : Matrix F C R) (B₂₁ : Matrix C F R) (B₂₂ : Matrix C C R) :
    Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ - Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      Matrix.fromBlocks (A₁₁ - B₁₁) (A₁₂ - B₁₂) (A₂₁ - B₂₁) (A₂₂ - B₂₂) := by
  ext (f | c) (f' | c') <;> rfl

/-- Two-level coarse/fine (CF) block matrix `Matrix.fromBlocks Aff Afc Acf Acc` on `F ⊕ C`. -/
def cfBlockMatrix {F C R : Type*} (Aff : Matrix F F R) (Afc : Matrix F C R)
    (Acf : Matrix C F R) (Acc : Matrix C C R) : Matrix (F ⊕ C) (F ⊕ C) R :=
  Matrix.fromBlocks Aff Afc Acf Acc

/-- Definitional formula for `cfBlockMatrix`. -/
theorem cfBlockMatrix_def {F C R : Type*} (Aff : Matrix F F R) (Afc : Matrix F C R)
    (Acf : Matrix C F R) (Acc : Matrix C C R) :
    cfBlockMatrix Aff Afc Acf Acc = Matrix.fromBlocks Aff Afc Acf Acc := rfl

@[simp, grind =] theorem cfBlockMatrix_apply₁₁ {F C R : Type*} (Aff : Matrix F F R)
    (Afc : Matrix F C R) (Acf : Matrix C F R) (Acc : Matrix C C R) (f f' : F) :
    cfBlockMatrix Aff Afc Acf Acc (Sum.inl f) (Sum.inl f') = Aff f f' := rfl

@[simp, grind =] theorem cfBlockMatrix_apply₁₂ {F C R : Type*} (Aff : Matrix F F R)
    (Afc : Matrix F C R) (Acf : Matrix C F R) (Acc : Matrix C C R) (f : F) (c : C) :
    cfBlockMatrix Aff Afc Acf Acc (Sum.inl f) (Sum.inr c) = Afc f c := rfl

@[simp, grind =] theorem cfBlockMatrix_apply₂₁ {F C R : Type*} (Aff : Matrix F F R)
    (Afc : Matrix F C R) (Acf : Matrix C F R) (Acc : Matrix C C R) (c : C) (f : F) :
    cfBlockMatrix Aff Afc Acf Acc (Sum.inr c) (Sum.inl f) = Acf c f := rfl

@[simp, grind =] theorem cfBlockMatrix_apply₂₂ {F C R : Type*} (Aff : Matrix F F R)
    (Afc : Matrix F C R) (Acf : Matrix C F R) (Acc : Matrix C C R) (c c' : C) :
    cfBlockMatrix Aff Afc Acf Acc (Sum.inr c) (Sum.inr c') = Acc c c' := rfl

/-- Classical one-point prolongation matrix `Matrix.fromRows 0 1` on `F ⊕ C`. -/
def onePointProlongator (F C R : Type*) [DecidableEq C] [Zero R] [One R] :
    Matrix (F ⊕ C) C R :=
  Matrix.fromRows (0 : Matrix F C R) (1 : Matrix C C R)

/-- Definitional formula for `onePointProlongator`. -/
theorem onePointProlongator_def (F C R : Type*) [DecidableEq C] [Zero R] [One R] :
    onePointProlongator F C R = Matrix.fromRows (0 : Matrix F C R) (1 : Matrix C C R) := rfl

@[simp, grind =] theorem onePointProlongator_apply_inl (F C R : Type*) [DecidableEq C] [Zero R]
    [One R] (f : F) (c : C) : onePointProlongator F C R (Sum.inl f) c = 0 := rfl

@[simp, grind =] theorem onePointProlongator_apply_inr (F C R : Type*) [DecidableEq C] [Zero R]
    [One R] (c c' : C) :
    onePointProlongator F C R (Sum.inr c) c' = (1 : Matrix C C R) c c' := rfl

/-- Approximate ideal prolongation operator `Matrix.fromRows (-(AffInv * Afc)) 1` on `F ⊕ C`. -/
def approxProlongator {F C R : Type*} [Fintype F] [DecidableEq C] [Ring R]
    (AffInv : Matrix F F R) (Afc : Matrix F C R) : Matrix (F ⊕ C) C R :=
  Matrix.fromRows (-(AffInv * Afc)) (1 : Matrix C C R)

/-- Definitional formula for `approxProlongator`. -/
theorem approxProlongator_def {F C R : Type*} [Fintype F] [DecidableEq C] [Ring R]
    (AffInv : Matrix F F R) (Afc : Matrix F C R) :
    approxProlongator AffInv Afc = Matrix.fromRows (-(AffInv * Afc)) (1 : Matrix C C R) := rfl

@[simp, grind =] theorem approxProlongator_apply_inl {F C R : Type*} [Fintype F] [DecidableEq C]
    [Ring R] (AffInv : Matrix F F R) (Afc : Matrix F C R) (f : F) (c : C) :
    approxProlongator AffInv Afc (Sum.inl f) c = -(AffInv * Afc) f c := rfl

@[simp, grind =] theorem approxProlongator_apply_inr {F C R : Type*} [Fintype F] [DecidableEq C]
    [Ring R] (AffInv : Matrix F F R) (Afc : Matrix F C R) (c c' : C) :
    approxProlongator AffInv Afc (Sum.inr c) c' = (1 : Matrix C C R) c c' := rfl

@[simp, grind =] theorem approxProlongator_zero_left {F C R : Type*} [Fintype F] [DecidableEq C]
    [Ring R] (Afc : Matrix F C R) :
    approxProlongator (0 : Matrix F F R) Afc = onePointProlongator F C R := by
  simp [approxProlongator_def, onePointProlongator_def]

/-- Ideal reduction-multigrid prolongation operator `Matrix.fromRows (-(Aff⁻¹ * Afc)) 1` on
`F ⊕ C`. -/
noncomputable def idealProlongator {F C R : Type*} [Fintype F] [DecidableEq F] [DecidableEq C]
    [CommRing R] (Aff : Matrix F F R) (Afc : Matrix F C R) : Matrix (F ⊕ C) C R :=
  Matrix.fromRows (-(Aff⁻¹ * Afc)) (1 : Matrix C C R)

/-- Definitional formula for `idealProlongator`. -/
theorem idealProlongator_def {F C R : Type*} [Fintype F] [DecidableEq F] [DecidableEq C]
    [CommRing R] (Aff : Matrix F F R) (Afc : Matrix F C R) :
    idealProlongator Aff Afc = Matrix.fromRows (-(Aff⁻¹ * Afc)) (1 : Matrix C C R) := rfl

@[simp, grind =] theorem idealProlongator_apply_inl {F C R : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq C] [CommRing R] (Aff : Matrix F F R) (Afc : Matrix F C R) (f : F) (c : C) :
    idealProlongator Aff Afc (Sum.inl f) c = -(Aff⁻¹ * Afc) f c := rfl

@[simp, grind =] theorem idealProlongator_apply_inr {F C R : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq C] [CommRing R] (Aff : Matrix F F R) (Afc : Matrix F C R) (c c' : C) :
    idealProlongator Aff Afc (Sum.inr c) c' = (1 : Matrix C C R) c c' := rfl

/-- `idealProlongator Aff Afc` coincides with `approxProlongator Aff⁻¹ Afc`. -/
theorem idealProlongator_eq_approxProlongator {F C R : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq C] [CommRing R] (Aff : Matrix F F R) (Afc : Matrix F C R) :
    idealProlongator Aff Afc = approxProlongator Aff⁻¹ Afc := rfl

/-- Approximate ideal restriction operator `Matrix.fromCols (-(Acf * AffInv)) 1` on `F ⊕ C`. -/
def approxRestrictor {F C R : Type*} [Fintype F] [DecidableEq C] [Ring R]
    (Acf : Matrix C F R) (AffInv : Matrix F F R) : Matrix C (F ⊕ C) R :=
  Matrix.fromCols (-(Acf * AffInv)) (1 : Matrix C C R)

/-- Definitional formula for `approxRestrictor`. -/
theorem approxRestrictor_def {F C R : Type*} [Fintype F] [DecidableEq C] [Ring R]
    (Acf : Matrix C F R) (AffInv : Matrix F F R) :
    approxRestrictor Acf AffInv = Matrix.fromCols (-(Acf * AffInv)) (1 : Matrix C C R) := rfl

@[simp, grind =] theorem approxRestrictor_apply_inl {F C R : Type*} [Fintype F] [DecidableEq C]
    [Ring R] (Acf : Matrix C F R) (AffInv : Matrix F F R) (c : C) (f : F) :
    approxRestrictor Acf AffInv c (Sum.inl f) = -(Acf * AffInv) c f := rfl

@[simp, grind =] theorem approxRestrictor_apply_inr {F C R : Type*} [Fintype F] [DecidableEq C]
    [Ring R] (Acf : Matrix C F R) (AffInv : Matrix F F R) (c c' : C) :
    approxRestrictor Acf AffInv c (Sum.inr c') = (1 : Matrix C C R) c c' := rfl

/-- Ideal reduction-multigrid restriction operator `Matrix.fromCols (-(Acf * Aff⁻¹)) 1` on
`F ⊕ C`. -/
noncomputable def idealRestrictor {F C R : Type*} [Fintype F] [DecidableEq F] [DecidableEq C]
    [CommRing R] (Acf : Matrix C F R) (Aff : Matrix F F R) : Matrix C (F ⊕ C) R :=
  Matrix.fromCols (-(Acf * Aff⁻¹)) (1 : Matrix C C R)

/-- Definitional formula for `idealRestrictor`. -/
theorem idealRestrictor_def {F C R : Type*} [Fintype F] [DecidableEq F] [DecidableEq C]
    [CommRing R] (Acf : Matrix C F R) (Aff : Matrix F F R) :
    idealRestrictor Acf Aff = Matrix.fromCols (-(Acf * Aff⁻¹)) (1 : Matrix C C R) := rfl

@[simp, grind =] theorem idealRestrictor_apply_inl {F C R : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq C] [CommRing R] (Acf : Matrix C F R) (Aff : Matrix F F R) (c : C) (f : F) :
    idealRestrictor Acf Aff c (Sum.inl f) = -(Acf * Aff⁻¹) c f := rfl

@[simp, grind =] theorem idealRestrictor_apply_inr {F C R : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq C] [CommRing R] (Acf : Matrix C F R) (Aff : Matrix F F R) (c c' : C) :
    idealRestrictor Acf Aff c (Sum.inr c') = (1 : Matrix C C R) c c' := rfl

/-- `idealRestrictor Acf Aff` coincides with `approxRestrictor Acf Aff⁻¹`. -/
theorem idealRestrictor_eq_approxRestrictor {F C R : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq C] [CommRing R] (Acf : Matrix C F R) (Aff : Matrix F F R) :
    idealRestrictor Acf Aff = approxRestrictor Acf Aff⁻¹ := rfl

/-- Bridge equivalence `Equiv.sumComm F C` between fine-first `F ⊕ C` and coarse-first `C ⊕ F`. -/
def cfSumEquiv (F C : Type*) : F ⊕ C ≃ C ⊕ F := Equiv.sumComm F C

/-- Definitional formula for `cfSumEquiv`. -/
theorem cfSumEquiv_def (F C : Type*) : cfSumEquiv F C = Equiv.sumComm F C := rfl

@[simp, grind =] theorem cfSumEquiv_apply_inl (F C : Type*) (f : F) :
    cfSumEquiv F C (Sum.inl f) = Sum.inr f := rfl

@[simp, grind =] theorem cfSumEquiv_apply_inr (F C : Type*) (c : C) :
    cfSumEquiv F C (Sum.inr c) = Sum.inl c := rfl

@[simp, grind =] theorem cfSumEquiv_symm_apply_inl (F C : Type*) (c : C) :
    (cfSumEquiv F C).symm (Sum.inl c) = Sum.inr c := rfl

@[simp, grind =] theorem cfSumEquiv_symm_apply_inr (F C : Type*) (f : F) :
    (cfSumEquiv F C).symm (Sum.inr f) = Sum.inl f := rfl

/-- Reindexing `idealProlongator Aff Afc` along `(cfSumEquiv F C).symm` recovers
`Matrix.idealProlongation Afc Aff`. -/
theorem idealProlongator_submatrix_cfSumEquiv_symm {F C R : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq C] [CommRing R] (Aff : Matrix F F R) (Afc : Matrix F C R) :
    (idealProlongator Aff Afc).submatrix (cfSumEquiv F C).symm id =
      Matrix.idealProlongation Afc Aff := by
  ext (c | f) c' <;> simp

/-- Reindexing `Matrix.idealProlongation Afc Aff` along `cfSumEquiv F C` yields
`idealProlongator Aff Afc`. -/
theorem idealProlongation_submatrix_cfSumEquiv {F C R : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq C] [CommRing R] (Aff : Matrix F F R) (Afc : Matrix F C R) :
    (Matrix.idealProlongation Afc Aff).submatrix (cfSumEquiv F C) id =
      idealProlongator Aff Afc := by
  ext (f | c) c' <;> simp

/-- Reindexing `cfBlockMatrix Aff Afc Acf Acc` along `(cfSumEquiv F C).symm` yields the
coarse-first block matrix `Matrix.fromBlocks Acc Acf Afc Aff`. -/
theorem cfBlockMatrix_submatrix_cfSumEquiv_symm {F C R : Type*} (Aff : Matrix F F R)
    (Afc : Matrix F C R) (Acf : Matrix C F R) (Acc : Matrix C C R) :
    (cfBlockMatrix Aff Afc Acf Acc).submatrix (cfSumEquiv F C).symm (cfSumEquiv F C).symm =
      Matrix.fromBlocks Acc Acf Afc Aff := by
  ext (c | f) (c' | f') <;> rfl

private lemma idealRestrictor_mul_cfBlockMatrix {F C R : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [CommRing R] {Aff : Matrix F F R} (Afc : Matrix F C R)
    (Acf : Matrix C F R) (Acc : Matrix C C R) (hAff : IsUnit Aff) :
    idealRestrictor Acf Aff * cfBlockMatrix Aff Afc Acf Acc =
      Matrix.fromCols (0 : Matrix C F R) (Matrix.genSchurComplement₂₂ Acc Acf Afc Aff⁻¹) := by
  have hdet : IsUnit Aff.det := Aff.isUnit_iff_isUnit_det.mp hAff
  rw [idealRestrictor_def, cfBlockMatrix_def, Matrix.fromCols_mul_fromBlocks]
  congr 1
  · rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul Aff hdet, Matrix.mul_one,
      Matrix.one_mul, neg_add_cancel]
  · rw [Matrix.one_mul, Matrix.neg_mul, neg_add_eq_sub, ← Matrix.genSchurComplement₂₂_def]

/-- **Ideal-restriction coarse-grid invariance**: when `Aff` is invertible, for any fine-block
prolongation weights `W : Matrix F C R` (including both `idealProlongator` and
`onePointProlongator`), the Petrov–Galerkin coarse operator equals the Schur complement
`Matrix.genSchurComplement₂₂ Acc Acf Afc Aff⁻¹`. -/
theorem idealRestrictor_mul_cfBlockMatrix_mul_fromRows {F C R : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [CommRing R] {Aff : Matrix F F R} (Afc : Matrix F C R)
    (Acf : Matrix C F R) (Acc : Matrix C C R) (hAff : IsUnit Aff) (W : Matrix F C R) :
    Matrix.amgCoarseMatrix (idealRestrictor Acf Aff) (cfBlockMatrix Aff Afc Acf Acc)
        (Matrix.fromRows W 1) =
      Matrix.genSchurComplement₂₂ Acc Acf Afc Aff⁻¹ := by
  rw [Matrix.amgCoarseMatrix_def, idealRestrictor_mul_cfBlockMatrix Afc Acf Acc hAff,
    Matrix.fromCols_mul_fromRows, Matrix.zero_mul, Matrix.mul_one, zero_add]

/-- Specialization of `idealRestrictor_mul_cfBlockMatrix_mul_fromRows` to `idealProlongator`. -/
theorem idealRestrictor_mul_cfBlockMatrix_mul_idealProlongator {F C R : Type*} [Fintype F]
    [Fintype C] [DecidableEq F] [DecidableEq C] [CommRing R] {Aff : Matrix F F R}
    (Afc : Matrix F C R) (Acf : Matrix C F R) (Acc : Matrix C C R) (hAff : IsUnit Aff) :
    Matrix.amgCoarseMatrix (idealRestrictor Acf Aff) (cfBlockMatrix Aff Afc Acf Acc)
        (idealProlongator Aff Afc) =
      Matrix.genSchurComplement₂₂ Acc Acf Afc Aff⁻¹ :=
  idealRestrictor_mul_cfBlockMatrix_mul_fromRows Afc Acf Acc hAff (-(Aff⁻¹ * Afc))

/-- Specialization of `idealRestrictor_mul_cfBlockMatrix_mul_fromRows` to `onePointProlongator`. -/
theorem idealRestrictor_mul_cfBlockMatrix_mul_onePoint {F C R : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [CommRing R] {Aff : Matrix F F R} (Afc : Matrix F C R)
    (Acf : Matrix C F R) (Acc : Matrix C C R) (hAff : IsUnit Aff) :
    Matrix.amgCoarseMatrix (idealRestrictor Acf Aff) (cfBlockMatrix Aff Afc Acf Acc)
        (onePointProlongator F C R) =
      Matrix.genSchurComplement₂₂ Acc Acf Afc Aff⁻¹ :=
  idealRestrictor_mul_cfBlockMatrix_mul_fromRows Afc Acf Acc hAff 0

/-- **Approximate-restriction coarse-grid operator**: with approximate ideal restriction
`approxRestrictor Acf AffInv` and one-point prolongation `onePointProlongator F C R`, the
Petrov–Galerkin coarse matrix equals `Acc - Acf * AffInv * Afc`. -/
theorem approxRestrictor_mul_cfBlockMatrix_mul_onePoint {F C R : Type*} [Fintype F] [Fintype C]
    [DecidableEq C] [Ring R] (Aff : Matrix F F R) (Afc : Matrix F C R) (Acf : Matrix C F R)
    (Acc : Matrix C C R) (AffInv : Matrix F F R) :
    Matrix.amgCoarseMatrix (approxRestrictor Acf AffInv) (cfBlockMatrix Aff Afc Acf Acc)
        (onePointProlongator F C R) =
      Acc - Acf * AffInv * Afc := by
  rw [Matrix.amgCoarseMatrix_def, Matrix.mul_assoc, approxRestrictor_def, cfBlockMatrix_def,
    onePointProlongator_def, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero,
    Matrix.mul_one, Matrix.mul_one, zero_add, zero_add, Matrix.fromCols_mul_fromRows,
    Matrix.one_mul, Matrix.neg_mul, neg_add_eq_sub]

/-- F-point post-smoother `1 - Matrix.fromBlocks AffInv 0 0 0 * A` on `F ⊕ C`. -/
def fPointSmoother {F C R : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
    [Ring R] (A : Matrix (F ⊕ C) (F ⊕ C) R) (AffInv : Matrix F F R) :
    Matrix (F ⊕ C) (F ⊕ C) R :=
  1 - Matrix.fromBlocks AffInv 0 0 0 * A

/-- Definitional formula for `fPointSmoother`. -/
theorem fPointSmoother_def {F C R : Type*} [Fintype F] [Fintype C] [DecidableEq F]
    [DecidableEq C] [Ring R] (A : Matrix (F ⊕ C) (F ⊕ C) R) (AffInv : Matrix F F R) :
    fPointSmoother A AffInv = 1 - Matrix.fromBlocks AffInv 0 0 0 * A := rfl

/-- Explicit `2 × 2` block representation of `fPointSmoother` on `cfBlockMatrix Aff Afc Acf Acc`. -/
theorem fPointSmoother_cfBlockMatrix {F C R : Type*} [Fintype F] [Fintype C] [DecidableEq F]
    [DecidableEq C] [Ring R] (Aff : Matrix F F R) (Afc : Matrix F C R) (Acf : Matrix C F R)
    (Acc : Matrix C C R) (AffInv : Matrix F F R) :
    fPointSmoother (cfBlockMatrix Aff Afc Acf Acc) AffInv =
      Matrix.fromBlocks (1 - AffInv * Aff) (-(AffInv * Afc)) 0 1 := by
  rw [fPointSmoother_def, cfBlockMatrix_def, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.zero_mul, add_zero, add_zero, ← Matrix.fromBlocks_one, fromBlocks_sub]
  simp [zero_sub, sub_zero]

@[simp, grind =] theorem fPointSmoother_apply₁₁ {F C R : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [Ring R] (Aff : Matrix F F R) (Afc : Matrix F C R)
    (Acf : Matrix C F R) (Acc : Matrix C C R) (AffInv : Matrix F F R) (f f' : F) :
    fPointSmoother (cfBlockMatrix Aff Afc Acf Acc) AffInv (Sum.inl f) (Sum.inl f') =
      (1 - AffInv * Aff) f f' := by
  rw [fPointSmoother_cfBlockMatrix, Matrix.fromBlocks_apply₁₁]

@[simp, grind =] theorem fPointSmoother_apply₁₂ {F C R : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [Ring R] (Aff : Matrix F F R) (Afc : Matrix F C R)
    (Acf : Matrix C F R) (Acc : Matrix C C R) (AffInv : Matrix F F R) (f : F) (c : C) :
    fPointSmoother (cfBlockMatrix Aff Afc Acf Acc) AffInv (Sum.inl f) (Sum.inr c) =
      -(AffInv * Afc) f c := by
  rw [fPointSmoother_cfBlockMatrix, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]

@[simp, grind =] theorem fPointSmoother_apply₂₁ {F C R : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [Ring R] (Aff : Matrix F F R) (Afc : Matrix F C R)
    (Acf : Matrix C F R) (Acc : Matrix C C R) (AffInv : Matrix F F R) (c : C) (f : F) :
    fPointSmoother (cfBlockMatrix Aff Afc Acf Acc) AffInv (Sum.inr c) (Sum.inl f) = 0 := by
  rw [fPointSmoother_cfBlockMatrix, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

@[simp, grind =] theorem fPointSmoother_apply₂₂ {F C R : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [Ring R] (Aff : Matrix F F R) (Afc : Matrix F C R)
    (Acf : Matrix C F R) (Acc : Matrix C C R) (AffInv : Matrix F F R) (c c' : C) :
    fPointSmoother (cfBlockMatrix Aff Afc Acf Acc) AffInv (Sum.inr c) (Sum.inr c') =
      (1 : Matrix C C R) c c' := by
  rw [fPointSmoother_cfBlockMatrix, Matrix.fromBlocks_apply₂₂]

private lemma fromRows_mul_matrix {F C R : Type*} [Fintype C] [Ring R]
    (X : Matrix F C R) (Y : Matrix C C R) (Z : Matrix C C R) :
    Matrix.fromRows X Y * Z = Matrix.fromRows (X * Z) (Y * Z) := by
  ext (f | c) c' <;> simp [Matrix.mul_apply]

/-- **Exact two-grid reduction-multigrid error annihilation**: when `Aff` and its Schur
complement `S := Matrix.genSchurComplement₂₂ Acc Acf Afc Aff⁻¹` are invertible, one ideal
coarse-grid correction with arbitrary prolongation `Matrix.fromRows W 1` (in particular
`onePointProlongator`) followed by one exact F-point post-smooth annihilates the two-grid error
identically. -/
theorem fPointSmoother_mul_amgErrorPropagation_ideal {F C R : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [CommRing R] {Aff : Matrix F F R} (Afc : Matrix F C R)
    (Acf : Matrix C F R) (Acc : Matrix C C R) (hAff : IsUnit Aff)
    (hS : IsUnit (Matrix.genSchurComplement₂₂ Acc Acf Afc Aff⁻¹)) (W : Matrix F C R) :
    fPointSmoother (cfBlockMatrix Aff Afc Acf Acc) Aff⁻¹ *
        Matrix.amgErrorPropagation (idealRestrictor Acf Aff)
          (cfBlockMatrix Aff Afc Acf Acc) (Matrix.fromRows W 1) =
      0 := by
  set A := cfBlockMatrix Aff Afc Acf Acc
  set S := Matrix.genSchurComplement₂₂ Acc Acf Afc Aff⁻¹
  have hAff_inv : Aff⁻¹ * Aff = 1 :=
    Matrix.nonsing_inv_mul Aff (Aff.isUnit_iff_isUnit_det.mp hAff)
  have hS_inv : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS)
  have hRA : idealRestrictor Acf Aff * A =
      Matrix.fromCols (0 : Matrix C F R) S :=
    idealRestrictor_mul_cfBlockMatrix Afc Acf Acc hAff
  have hEc : Matrix.amgErrorPropagation (idealRestrictor Acf Aff) A (Matrix.fromRows W 1) =
      Matrix.fromBlocks 1 (-W) 0 0 := by
    rw [Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def,
      idealRestrictor_mul_cfBlockMatrix_mul_fromRows Afc Acf Acc hAff W, Matrix.mul_assoc,
      Matrix.mul_assoc, hRA, ← Matrix.mul_assoc (Matrix.fromRows W 1), fromRows_mul_matrix,
      Matrix.one_mul, Matrix.fromRows_mul_fromCols, Matrix.mul_zero, Matrix.mul_zero,
      Matrix.mul_assoc W S⁻¹ S, hS_inv, Matrix.mul_one,
      ← Matrix.fromBlocks_one, fromBlocks_sub, sub_self, zero_sub, sub_zero, sub_self]
  have hSm : fPointSmoother A Aff⁻¹ = Matrix.fromBlocks 0 (-(Aff⁻¹ * Afc)) 0 1 := by
    rw [fPointSmoother_cfBlockMatrix, hAff_inv, sub_self]
  rw [hSm, hEc, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_zero]

/-- **Exact two-grid approximate error propagation block decomposition**: expresses
`fPointSmoother A AffInv * Matrix.amgErrorPropagation (approxRestrictor Acf AffInv) A
(onePointProlongator F C R)` explicitly in terms of the F-smoother residual
`E_ff = 1 - AffInv * Aff` and the coarse-solve residual `E_cc = 1 - S_approx⁻¹ * S_approx`. -/
theorem fPointSmoother_mul_amgErrorPropagation_approx {F C R : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [CommRing R] (Aff : Matrix F F R) (Afc : Matrix F C R)
    (Acf : Matrix C F R) (Acc : Matrix C C R) (AffInv : Matrix F F R) :
    let A := cfBlockMatrix Aff Afc Acf Acc
    let S_approx := Acc - Acf * AffInv * Afc
    let E_ff := 1 - AffInv * Aff
    let E_cc := 1 - S_approx⁻¹ * S_approx
    fPointSmoother A AffInv *
        Matrix.amgErrorPropagation (approxRestrictor Acf AffInv) A (onePointProlongator F C R) =
      Matrix.fromBlocks ((1 + AffInv * Afc * S_approx⁻¹ * Acf) * E_ff)
        (-(AffInv * Afc * E_cc)) (-(S_approx⁻¹ * Acf * E_ff)) E_cc := by
  dsimp only
  set A := cfBlockMatrix Aff Afc Acf Acc
  set S_approx := Acc - Acf * AffInv * Afc
  set E_ff := 1 - AffInv * Aff
  set E_cc := 1 - S_approx⁻¹ * S_approx
  have hRA : approxRestrictor Acf AffInv * A = Matrix.fromCols (Acf * E_ff) S_approx := by
    rw [approxRestrictor_def, show A = Matrix.fromBlocks Aff Afc Acf Acc from rfl,
      Matrix.fromCols_mul_fromBlocks]
    congr 1
    · rw [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, neg_add_eq_sub,
        show E_ff = 1 - AffInv * Aff from rfl, Matrix.mul_sub, Matrix.mul_one]
    · rw [Matrix.one_mul, Matrix.neg_mul, neg_add_eq_sub]
  have hEc : Matrix.amgErrorPropagation (approxRestrictor Acf AffInv) A
      (onePointProlongator F C R) =
      Matrix.fromBlocks 1 0 (-(S_approx⁻¹ * Acf * E_ff)) E_cc := by
    rw [Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def,
      approxRestrictor_mul_cfBlockMatrix_mul_onePoint Aff Afc Acf Acc AffInv, Matrix.mul_assoc,
      Matrix.mul_assoc, hRA, onePointProlongator_def,
      ← Matrix.mul_assoc (Matrix.fromRows (0 : Matrix F C R) 1), fromRows_mul_matrix,
      Matrix.zero_mul, Matrix.one_mul, Matrix.fromRows_mul_fromCols, Matrix.zero_mul,
      Matrix.zero_mul, ← Matrix.mul_assoc, ← Matrix.fromBlocks_one, fromBlocks_sub, sub_zero,
      sub_zero, zero_sub]
  rw [fPointSmoother_cfBlockMatrix, show (1 : Matrix F F R) - AffInv * Aff = E_ff from rfl,
    hEc, Matrix.fromBlocks_multiply]
  congr 1
  · rw [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.add_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_zero, zero_add, Matrix.neg_mul, Matrix.mul_assoc]
  · rw [Matrix.zero_mul, Matrix.one_mul, zero_add]
  · rw [Matrix.zero_mul, Matrix.one_mul, zero_add]

/-- Specialization of `fPointSmoother_mul_amgErrorPropagation_approx` when the approximate Schur
complement `S_approx = Acc - Acf * AffInv * Afc` is invertible (`E_cc = 0`), showing every entry
of the two-grid error propagator has `E_ff = 1 - AffInv * Aff` as a right factor. -/
theorem fPointSmoother_mul_amgErrorPropagation_approx_of_isUnit {F C R : Type*} [Fintype F]
    [Fintype C] [DecidableEq F] [DecidableEq C] [CommRing R] (Aff : Matrix F F R)
    (Afc : Matrix F C R) (Acf : Matrix C F R) (Acc : Matrix C C R) (AffInv : Matrix F F R)
    (hS : IsUnit (Acc - Acf * AffInv * Afc)) :
    let A := cfBlockMatrix Aff Afc Acf Acc
    let S_approx := Acc - Acf * AffInv * Afc
    let E_ff := 1 - AffInv * Aff
    fPointSmoother A AffInv *
        Matrix.amgErrorPropagation (approxRestrictor Acf AffInv) A (onePointProlongator F C R) =
      Matrix.fromBlocks ((1 + AffInv * Afc * S_approx⁻¹ * Acf) * E_ff) 0
        (-(S_approx⁻¹ * Acf * E_ff)) 0 := by
  dsimp only
  set S_approx := Acc - Acf * AffInv * Afc
  have hEcc : 1 - S_approx⁻¹ * S_approx = 0 := by
    rw [Matrix.nonsing_inv_mul S_approx (S_approx.isUnit_iff_isUnit_det.mp hS), sub_self]
  have h := fPointSmoother_mul_amgErrorPropagation_approx Aff Afc Acf Acc AffInv
  dsimp only at h
  rw [h, hEcc, Matrix.mul_zero, neg_zero]

end CFBlockAndOperators

/-! ### 2. GMRES polynomials and tall-skinny QR least-squares formulation -/

section GMRESPolyAndQR

/-- Matrix polynomial `∑ k : Fin m, α k • A ^ (k : ℕ)` representing the degree `m - 1` GMRES
polynomial approximate inverse (equal to `0` for `m = 0`). -/
def gmresMatrixPoly {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R] {m : ℕ}
    (A : Matrix I I R) (α : Fin m → R) : Matrix I I R :=
  ∑ k : Fin m, α k • A ^ (k : ℕ)

/-- Definitional formula for `gmresMatrixPoly`. -/
theorem gmresMatrixPoly_def {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R] {m : ℕ}
    (A : Matrix I I R) (α : Fin m → R) :
    gmresMatrixPoly A α = ∑ k : Fin m, α k • A ^ (k : ℕ) := rfl

@[simp, grind =] theorem gmresMatrixPoly_apply {I R : Type*} [Fintype I] [DecidableEq I]
    [Semiring R] {m : ℕ} (A : Matrix I I R) (α : Fin m → R) (i j : I) :
    gmresMatrixPoly A α i j = ∑ k : Fin m, α k * (A ^ (k : ℕ)) i j := by
  rw [gmresMatrixPoly_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

@[simp, grind =] theorem gmresMatrixPoly_zero {I R : Type*} [Fintype I] [DecidableEq I]
    [Semiring R] (A : Matrix I I R) (α : Fin 0 → R) :
    gmresMatrixPoly A α = 0 := by
  simp [gmresMatrixPoly]

/-- Action of `gmresMatrixPoly A α` on a vector `b` as a linear combination of Krylov vectors. -/
theorem gmresMatrixPoly_mulVec {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R] {m : ℕ}
    (A : Matrix I I R) (α : Fin m → R) (b : I → R) :
    gmresMatrixPoly A α *ᵥ b = ∑ k : Fin m, α k • (A ^ (k : ℕ) *ᵥ b) := by
  rw [gmresMatrixPoly_def, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun k _ ↦ Matrix.smul_mulVec (α k) (A ^ (k : ℕ)) b

/-- Krylov power-basis matrix `K_{m+1}` of size `I × Fin (m + 1)` with `j`-th column
`A ^ (j : ℕ) *ᵥ b`. -/
def krylovPowerMatrix {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (A : Matrix I I R) (b : I → R) (m : ℕ) : Matrix I (Fin (m + 1)) R :=
  Matrix.of fun i (j : Fin (m + 1)) ↦ (A ^ (j : ℕ) *ᵥ b) i

/-- Definitional formula for `krylovPowerMatrix`. -/
theorem krylovPowerMatrix_def {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (A : Matrix I I R) (b : I → R) (m : ℕ) :
    krylovPowerMatrix A b m = Matrix.of fun i (j : Fin (m + 1)) ↦ (A ^ (j : ℕ) *ᵥ b) i := rfl

@[simp, grind =] theorem krylovPowerMatrix_apply {I R : Type*} [Fintype I] [DecidableEq I]
    [Semiring R] (A : Matrix I I R) (b : I → R) (m : ℕ) (i : I) (j : Fin (m + 1)) :
    krylovPowerMatrix A b m i j = (A ^ (j : ℕ) *ᵥ b) i := rfl

/-- Multiplying `krylovPowerMatrix A b m` by standard basis vector `Pi.single j 1` extracts
`A ^ (j : ℕ) *ᵥ b`. -/
theorem krylovPowerMatrix_mulVec_single {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R]
    (A : Matrix I I R) (b : I → R) (m : ℕ) (j : Fin (m + 1)) :
    krylovPowerMatrix A b m *ᵥ Pi.single j 1 = A ^ (j : ℕ) *ᵥ b := by
  ext i
  rw [Matrix.mulVec_single_one]
  rfl

/-- Right `m` columns `R(:, 1..m)` of an `(m + 1) × (m + 1)` QR factor `R`. -/
def qrUpperRight {m : ℕ} {𝕜 : Type*} (R : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) :
    Matrix (Fin (m + 1)) (Fin m) 𝕜 :=
  Matrix.of fun (i : Fin (m + 1)) (j : Fin m) ↦ R i j.succ

/-- Definitional formula for `qrUpperRight`. -/
theorem qrUpperRight_def {m : ℕ} {𝕜 : Type*} (R : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) :
    qrUpperRight R = Matrix.of fun (i : Fin (m + 1)) (j : Fin m) ↦ R i j.succ := rfl

@[simp, grind =] theorem qrUpperRight_apply {m : ℕ} {𝕜 : Type*}
    (R : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (i : Fin (m + 1)) (j : Fin m) :
    qrUpperRight R i j = R i j.succ := rfl

/-- **Tall-skinny QR residual reduction**: if `krylovPowerMatrix A b m = Q * R` with upper
triangular `R` (`(j : ℕ) < (i : ℕ) → R i j = 0`), then for every coefficient vector `y : Fin m → ℝ`,
`b - A *ᵥ (gmresMatrixPoly A y *ᵥ b) = Q *ᵥ (R 0 0 • Pi.single 0 1 - qrUpperRight R *ᵥ y)`. -/
theorem krylovResidual_eq_qr_mulVec {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {A : Matrix I I ℝ} {b : I → ℝ} {Q : Matrix I (Fin (m + 1)) ℝ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQR : krylovPowerMatrix A b m = Q * R)
    (hTri : ∀ (i : Fin (m + 1)) (j : Fin (m + 1)), (j : ℕ) < (i : ℕ) → R i j = 0)
    (y : Fin m → ℝ) :
    b - A *ᵥ (gmresMatrixPoly A y *ᵥ b) =
      Q *ᵥ (R 0 0 • Pi.single 0 1 - qrUpperRight R *ᵥ y) := by
  have hcol : ∀ j : Fin (m + 1), A ^ (j : ℕ) *ᵥ b = Q *ᵥ (R *ᵥ Pi.single j 1) := fun j ↦ by
    rw [← krylovPowerMatrix_mulVec_single A b m j, hQR, Matrix.mulVec_mulVec]
  have hb : b = Q *ᵥ (R 0 0 • Pi.single 0 1) := by
    have h0 := hcol 0
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Matrix.one_mulVec] at h0
    have hR0 : R *ᵥ Pi.single 0 1 = R 0 0 • Pi.single 0 1 := by
      ext i
      rw [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [Matrix.col_apply]
      · rw [Pi.single_eq_of_ne hi0, mul_zero]
        exact hTri i 0 (Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h)))
    rwa [hR0] at h0
  have hAy : A *ᵥ (gmresMatrixPoly A y *ᵥ b) = Q *ᵥ (qrUpperRight R *ᵥ y) := by
    rw [gmresMatrixPoly_mulVec, Matrix.mulVec_sum]
    have hterm : ∀ k : Fin m,
        A *ᵥ (y k • (A ^ (k : ℕ) *ᵥ b)) = Q *ᵥ (y k • (R *ᵥ Pi.single k.succ 1)) := fun k ↦ by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ',
        show (k : ℕ) + 1 = ((k.succ : Fin (m + 1)) : ℕ) from rfl, hcol k.succ,
        Matrix.mulVec_smul]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Matrix.mulVec_sum]
    congr 1
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one,
      Matrix.mulVec, dotProduct, qrUpperRight_apply, Matrix.col_apply, mul_comm (R i _)]
  rw [hAy, hb, Matrix.mulVec_sub]

/-- **Euclidean norm equivalence of QR least-squares GMRES residual**: when additionally `Q` has
orthonormal columns (`Qᵀ * Q = 1`), minimizing
`‖WithLp.toLp 2 (b - A *ᵥ (gmresMatrixPoly A y *ᵥ b))‖` is equivalent to minimizing
`‖WithLp.toLp 2 (R 0 0 • Pi.single 0 1 - qrUpperRight R *ᵥ y)‖`. -/
theorem norm_krylovResidual_eq_qr {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {A : Matrix I I ℝ} {b : I → ℝ} {Q : Matrix I (Fin (m + 1)) ℝ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hQR : krylovPowerMatrix A b m = Q * R)
    (hTri : ∀ (i : Fin (m + 1)) (j : Fin (m + 1)), (j : ℕ) < (i : ℕ) → R i j = 0)
    (hQ : Qᵀ * Q = 1) (y : Fin m → ℝ) :
    ‖WithLp.toLp 2 (b - A *ᵥ (gmresMatrixPoly A y *ᵥ b))‖ =
      ‖WithLp.toLp 2 (R 0 0 • Pi.single 0 1 - qrUpperRight R *ᵥ y)‖ := by
  rw [krylovResidual_eq_qr_mulVec hQR hTri y]
  set z : Fin (m + 1) → ℝ := R 0 0 • Pi.single 0 1 - qrUpperRight R *ᵥ y
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hdot : (Q *ᵥ z) ⬝ᵥ (Q *ᵥ z) = z ⬝ᵥ z := by
    have hQT : (Q *ᵥ z) ᵥ* Q = Qᵀ *ᵥ (Q *ᵥ z) := by
      rw [← Matrix.vecMul_transpose Qᵀ (Q *ᵥ z), Matrix.transpose_transpose]
    calc (Q *ᵥ z) ⬝ᵥ (Q *ᵥ z)
      _ = (Q *ᵥ z) ᵥ* Q ⬝ᵥ z := Matrix.dotProduct_mulVec (Q *ᵥ z) Q z
      _ = z ⬝ᵥ ((Q *ᵥ z) ᵥ* Q) := dotProduct_comm _ _
      _ = z ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ z)) := by rw [hQT]
      _ = z ⬝ᵥ ((Qᵀ * Q) *ᵥ z) := by rw [Matrix.mulVec_mulVec]
      _ = z ⬝ᵥ z := by rw [hQ, Matrix.one_mulVec]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs, sq_abs, dotProduct, sq] using hdot

/-- **GMRES iterate polynomial representation**: when `IsUnit A`, the `m`-th GMRES iterate from
zero initial guess `A.gmresIterate b 0 m` is realized by `gmresMatrixPoly A y` for some
coefficient vector `y : Fin m → ℝ`. -/
theorem gmresIterate_zero_eq_gmresMatrixPoly {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ I) (m : ℕ) :
    ∃ y : Fin m → ℝ,
      A.gmresIterate b 0 m = WithLp.toLp 2 (gmresMatrixPoly A y *ᵥ b.ofLp) := by
  have hmem := Matrix.gmresIterate_sub_mem_krylovSubspace hA b 0 m
  rw [sub_zero, map_zero, sub_zero] at hmem
  obtain ⟨q, hq, hqb⟩ := Module.End.mem_krylovSubspace_iff_exists_degreeLT.mp hmem
  refine ⟨fun k : Fin m ↦ q.coeff k, ?_⟩
  have hq_eq : q = ∑ k : Fin m, Polynomial.C (q.coeff k) * Polynomial.X ^ (k : ℕ) := by
    have hsupp : q.support ⊆ Finset.range m := fun k hk ↦
      Finset.mem_range.mpr (WithBot.coe_lt_coe.mp
        ((Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hk)).trans_lt
          (Polynomial.mem_degreeLT.mp hq)))
    conv_lhs =>
      rw [Polynomial.as_sum_support_C_mul_X_pow q, Finset.sum_subset hsupp (fun k _ hk ↦ by
        simp [Polynomial.notMem_support_iff.mp hk])]
    exact Finset.sum_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.mk.inj h)
      (fun k _ ↦ ⟨k.1, Finset.mem_range.mpr k.2, Fin.eta k k.2⟩) (fun _ _ ↦ rfl)
  have haeval : Polynomial.aeval A q = gmresMatrixPoly A (fun k : Fin m ↦ q.coeff k) := by
    conv_lhs => rw [hq_eq]
    simp [gmresMatrixPoly_def, Algebra.algebraMap_eq_smul_one]
  rw [← hqb, Matrix.aeval_toEuclideanLin_eq, haeval]
  rfl

private lemma nonempty_of_matrix_ne_zero {I R : Type*} [Zero R] {A : Matrix I I R} (hA : A ≠ 0) :
    Nonempty I := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hA (Subsingleton.elim A 0)

private lemma isUnit_of_re_inner_ge {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    {c : ℝ} (hc : 0 < c)
    (hacc : ∀ v : EuclideanSpace ℝ I, c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ) :
    IsUnit A := by
  refine Matrix.mulVec_injective_iff_isUnit.mp
    ((injective_iff_map_eq_zero (f := A.mulVecLin)).mpr fun x hx ↦ ?_)
  let v : EuclideanSpace ℝ I := WithLp.toLp 2 x
  have hAv : A.toEuclideanLin v = 0 := WithLp.ofLp_injective 2 hx
  have hle : c * ‖v‖ ^ 2 ≤ 0 := by simpa [hAv] using hacc v
  have hv0 : ‖v‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hc) (sq_nonneg _)
  have hv : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv0)
  exact congr_arg WithLp.ofLp hv

/-- **Elman accretive GMRES polynomial residual bound**: if `A ≠ 0` satisfies
`c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ` for all `v` with `c > 0`, then for every `b` and `m`,
there exist polynomial coefficients `y : Fin m → ℝ` such that
`‖b - A.toEuclideanLin (WithLp.toLp 2 (gmresMatrixPoly A y *ᵥ b.ofLp))‖ ≤
(1 - c ^ 2 / ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2) ^ ((m : ℝ) / 2) * ‖b‖`. -/
theorem gmresMatrixPoly_residual_bound_of_re_inner_ge {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hAne : A ≠ 0) {c : ℝ} (hc : 0 < c)
    (hacc : ∀ v : EuclideanSpace ℝ I, c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ)
    (b : EuclideanSpace ℝ I) (m : ℕ) :
    ∃ y : Fin m → ℝ,
      ‖b - A.toEuclideanLin (WithLp.toLp 2 (gmresMatrixPoly A y *ᵥ b.ofLp))‖ ≤
        (1 - c ^ 2 / ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2) ^ ((m : ℝ) / 2) * ‖b‖ := by
  have : Nonempty I := nonempty_of_matrix_ne_zero hAne
  have hA : IsUnit A := isUnit_of_re_inner_ge hc hacc
  obtain ⟨y, hy⟩ := gmresIterate_zero_eq_gmresMatrixPoly hA b m
  refine ⟨y, ?_⟩
  rw [← hy]
  simpa [Matrix.l2_opNorm_def] using
    Matrix.norm_sub_gmresIterate_le_rpow_of_re_inner_ge hA hc hacc b 0 m

/-- Function-space version of `gmresMatrixPoly_residual_bound_of_re_inner_ge` for `b : I → ℝ`. -/
theorem gmresMatrixPoly_residual_bound_pi_of_re_inner_ge {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hAne : A ≠ 0) {c : ℝ} (hc : 0 < c)
    (hacc : ∀ v : EuclideanSpace ℝ I, c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ)
    (b : I → ℝ) (m : ℕ) :
    ∃ y : Fin m → ℝ,
      ‖WithLp.toLp 2 (b - A *ᵥ (gmresMatrixPoly A y *ᵥ b))‖ ≤
        (1 - c ^ 2 / ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2) ^ ((m : ℝ) / 2) *
          ‖WithLp.toLp 2 b‖ :=
  gmresMatrixPoly_residual_bound_of_re_inner_ge hAne hc hacc (WithLp.toLp 2 b) m

end GMRESPolyAndQR

/-! ### 3. Fixed-sparsity matrix power polynomials and stencil locality -/

section FixedSparsityPowers

private lemma sparsityProj_congr_decidable {m n R : Type*} [Zero R] (S : Set (m × n))
    (d₁ d₂ : DecidablePred (· ∈ S)) (M : Matrix m n R) :
    @Matrix.sparsityProj m n R _ S d₁ M = @Matrix.sparsityProj m n R _ S d₂ M := by
  obtain rfl := Subsingleton.elim d₁ d₂
  rfl

/-- `s`-th order fixed sparsity pattern `Matrix.supportPattern (A ^ s)` of `A`. -/
def fixedSparsityPattern {F R : Type*} [Fintype F] [DecidableEq F] [Semiring R]
    (A : Matrix F F R) (s : ℕ) : Set (F × F) :=
  Matrix.supportPattern (A ^ s)

/-- Definitional formula for `fixedSparsityPattern`. -/
theorem fixedSparsityPattern_def {F R : Type*} [Fintype F] [DecidableEq F] [Semiring R]
    (A : Matrix F F R) (s : ℕ) :
    fixedSparsityPattern A s = Matrix.supportPattern (A ^ s) := rfl

@[simp, grind =] theorem mem_fixedSparsityPattern_iff {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] (A : Matrix F F R) (s : ℕ) (p : F × F) :
    p ∈ fixedSparsityPattern A s ↔ (A ^ s) p.1 p.2 ≠ 0 :=
  Matrix.mem_supportPattern_iff

@[grind =] theorem mem_fixedSparsityPattern_one_iff {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] (A : Matrix F F R) (p : F × F) :
    p ∈ fixedSparsityPattern A 1 ↔ A p.1 p.2 ≠ 0 := by
  simp [fixedSparsityPattern_def]

/-- `k`-th fixed-sparsity matrix power of `A` relative to `fixedSparsityPattern A s`, equal to
`A ^ k` for `k ≤ 1` and `Matrix.sparsityProj (fixedSparsityPattern A s) (A ^ k)` for `k ≥ 2`. -/
noncomputable def fixedSparsityPower {F R : Type*} [Fintype F] [DecidableEq F] [Semiring R]
    (A : Matrix F F R) (s k : ℕ) : Matrix F F R := by
  classical
  exact if k ≤ 1 then A ^ k else Matrix.sparsityProj (fixedSparsityPattern A s) (A ^ k)

/-- Definitional formula for `fixedSparsityPower`. -/
theorem fixedSparsityPower_def {F R : Type*} [Fintype F] [DecidableEq F] [Semiring R]
    (A : Matrix F F R) (s k : ℕ) [DecidablePred (· ∈ fixedSparsityPattern A s)] :
    fixedSparsityPower A s k =
      if k ≤ 1 then A ^ k else Matrix.sparsityProj (fixedSparsityPattern A s) (A ^ k) := by
  classical
  unfold fixedSparsityPower
  split_ifs
  · rfl
  · exact sparsityProj_congr_decidable _ _ _ _

@[simp, grind =] theorem fixedSparsityPower_zero {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] (A : Matrix F F R) (s : ℕ) :
    fixedSparsityPower A s 0 = 1 := by
  classical
  simp [fixedSparsityPower]

@[simp, grind =] theorem fixedSparsityPower_one {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] (A : Matrix F F R) (s : ℕ) :
    fixedSparsityPower A s 1 = A := by
  classical
  simp [fixedSparsityPower]

/-- For `k ≤ 1`, `fixedSparsityPower A s k` equals the unprojected power `A ^ k`. -/
theorem fixedSparsityPower_of_le_one {F R : Type*} [Fintype F] [DecidableEq F] [Semiring R]
    (A : Matrix F F R) (s : ℕ) {k : ℕ} (hk : k ≤ 1) :
    fixedSparsityPower A s k = A ^ k := by
  classical
  simp [fixedSparsityPower, hk]

/-- For `k ≥ 2`, `fixedSparsityPower A s k` equals
`Matrix.sparsityProj (fixedSparsityPattern A s) (A ^ k)`. -/
theorem fixedSparsityPower_of_two_le {F R : Type*} [Fintype F] [DecidableEq F] [Semiring R]
    (A : Matrix F F R) (s : ℕ) {k : ℕ} (hk : 2 ≤ k)
    [DecidablePred (· ∈ fixedSparsityPattern A s)] :
    fixedSparsityPower A s k = Matrix.sparsityProj (fixedSparsityPattern A s) (A ^ k) := by
  rw [fixedSparsityPower_def, ite_eq_right (by omega)]

@[simp, grind =] theorem fixedSparsityPower_apply {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] (A : Matrix F F R) (s k : ℕ) [DecidablePred (· ∈ fixedSparsityPattern A s)]
    (i j : F) :
    fixedSparsityPower A s k i j =
      if k ≤ 1 then (A ^ k) i j
      else if (i, j) ∈ fixedSparsityPattern A s then (A ^ k) i j else 0 := by
  rw [fixedSparsityPower_def]
  split_ifs with hk hij
  · rfl
  · rw [Matrix.sparsityProj_apply, ite_eq_left hij]
  · rw [Matrix.sparsityProj_apply, ite_eq_right hij]

/-- On entries inside `fixedSparsityPattern A s`, `fixedSparsityPower A s k i j = (A ^ k) i j`
for every `k : ℕ`. -/
theorem fixedSparsityPower_apply_of_mem {F R : Type*} [Fintype F] [DecidableEq F] [Semiring R]
    (A : Matrix F F R) (s k : ℕ) {i j : F} (hij : (i, j) ∈ fixedSparsityPattern A s) :
    fixedSparsityPower A s k i j = (A ^ k) i j := by
  classical
  simp [hij]

/-- On entries outside `fixedSparsityPattern A s`, `fixedSparsityPower A s k i j` vanishes for all
`k ≥ 2`. -/
theorem fixedSparsityPower_apply_of_notMem {F R : Type*} [Fintype F] [DecidableEq F] [Semiring R]
    (A : Matrix F F R) (s : ℕ) {k : ℕ} (hk : 2 ≤ k) {i j : F}
    (hij : (i, j) ∉ fixedSparsityPattern A s) :
    fixedSparsityPower A s k i j = 0 := by
  classical
  rw [fixedSparsityPower_apply, ite_eq_right (by omega), ite_eq_right hij]

/-- Fixed-sparsity GMRES matrix polynomial `∑ k : Fin m, α k • fixedSparsityPower A s k`. -/
noncomputable def fixedSparsityGmresPoly {F R : Type*} [Fintype F] [DecidableEq F] [Semiring R]
    {m : ℕ} (A : Matrix F F R) (s : ℕ) (α : Fin m → R) : Matrix F F R :=
  ∑ k : Fin m, α k • fixedSparsityPower A s k

/-- Definitional formula for `fixedSparsityGmresPoly`. -/
theorem fixedSparsityGmresPoly_def {F R : Type*} [Fintype F] [DecidableEq F] [Semiring R]
    {m : ℕ} (A : Matrix F F R) (s : ℕ) (α : Fin m → R) :
    fixedSparsityGmresPoly A s α = ∑ k : Fin m, α k • fixedSparsityPower A s k := rfl

@[simp, grind =] theorem fixedSparsityGmresPoly_apply {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] {m : ℕ} (A : Matrix F F R) (s : ℕ) (α : Fin m → R) (i j : F) :
    fixedSparsityGmresPoly A s α i j = ∑ k : Fin m, α k * fixedSparsityPower A s k i j := by
  rw [fixedSparsityGmresPoly_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

@[simp, grind =] theorem fixedSparsityGmresPoly_zero {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] (A : Matrix F F R) (s : ℕ) (α : Fin 0 → R) :
    fixedSparsityGmresPoly A s α = 0 := by
  simp [fixedSparsityGmresPoly]

/-- **Sparsity support containment**: for every `k ≥ 2`, the support pattern of
`fixedSparsityPower A s k` is contained in `fixedSparsityPattern A s`. -/
theorem supportPattern_fixedSparsityPower_subset {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] (A : Matrix F F R) (s : ℕ) {k : ℕ} (hk : k ≥ 2) :
    Matrix.supportPattern (fixedSparsityPower A s k) ⊆ fixedSparsityPattern A s := by
  intro ⟨i, j⟩ hij
  rw [Matrix.mem_supportPattern_iff] at hij
  by_contra hnot
  exact hij (fixedSparsityPower_apply_of_notMem A s hk hnot)

/-- **Distance-2 restrictor locality**: for first-order fixed sparsity (`s = 1`), any nonzero
fine-column entry `(c, Sum.inl f)` of `approxRestrictor Acf (fixedSparsityGmresPoly Aff 1 α)`
corresponds either to a direct coupling `Acf c f ≠ 0` or to a length-2 path
`Acf c f' ≠ 0 ∧ Aff f' f ≠ 0`. -/
theorem distanceTwoRestrictor_locality {F C R : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq C] [Ring R] {m : ℕ} (Acf : Matrix C F R) (Aff : Matrix F F R)
    (α : Fin m → R) (c : C) (f : F) :
    approxRestrictor Acf (fixedSparsityGmresPoly Aff 1 α) c (Sum.inl f) ≠ 0 →
      Acf c f ≠ 0 ∨ ∃ f' : F, Acf c f' ≠ 0 ∧ Aff f' f ≠ 0 := by
  simp only [approxRestrictor_apply_inl, neg_ne_zero, Matrix.mul_apply]
  intro hsum
  obtain ⟨f', -, hf'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hAcf : Acf c f' ≠ 0 := left_ne_zero_of_mul hf'
  have hM : fixedSparsityGmresPoly Aff 1 α f' f ≠ 0 := right_ne_zero_of_mul hf'
  rw [fixedSparsityGmresPoly_apply] at hM
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  have hpow : fixedSparsityPower Aff 1 k f' f ≠ 0 := right_ne_zero_of_mul hk
  rcases Nat.lt_trichotomy (k : ℕ) 1 with hk0 | hk1 | hk2
  · have hk0' : (k : ℕ) = 0 := Nat.lt_one_iff.mp hk0
    rw [hk0', fixedSparsityPower_zero] at hpow
    rcases eq_or_ne f' f with rfl | hne
    · exact Or.inl hAcf
    · exact False.elim (hpow (Matrix.one_apply_ne hne))
  · rw [hk1, fixedSparsityPower_one] at hpow
    exact Or.inr ⟨f', hAcf, hpow⟩
  · have hmem : (f', f) ∈ fixedSparsityPattern Aff 1 :=
      supportPattern_fixedSparsityPower_subset Aff 1 hk2 hpow
    exact Or.inr ⟨f', hAcf, (mem_fixedSparsityPattern_one_iff Aff (f', f)).mp hmem⟩

/-- **1-ring halo row independence for low-order fixed-sparsity powers (`k ≤ 2`)**: if `A` and
`B` agree on row `i` and on every row `j` with `A i j ≠ 0`, then row `i` of
`fixedSparsityPower A 1 k` equals row `i` of `fixedSparsityPower B 1 k` for all `k ≤ 2`. -/
theorem fixedSparsityPower_one_row_eq_of_eq_on_nbrs {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] {A B : Matrix F F R} {i : F}
    (hrow : ∀ l : F, A i l = B i l)
    (hnbr : ∀ j : F, A i j ≠ 0 → ∀ l : F, A j l = B j l)
    {k : ℕ} (hk : k ≤ 2) :
    fixedSparsityPower A 1 k i = fixedSparsityPower B 1 k i := by
  ext l
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
    simp
  · simp [hrow l]
  · obtain rfl : k = 2 := by omega
    by_cases hil : A i l = 0
    · have hBl : B i l = 0 := (hrow l).symm.trans hil
      rw [fixedSparsityPower_apply_of_notMem A 1 le_rfl (by simp [hil]),
        fixedSparsityPower_apply_of_notMem B 1 le_rfl (by simp [hBl])]
    · have hBl : B i l ≠ 0 := (hrow l) ▸ hil
      rw [fixedSparsityPower_apply_of_mem A 1 2 (by simp [hil]),
        fixedSparsityPower_apply_of_mem B 1 2 (by simp [hBl]),
        sq, sq, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : A i j = 0
      · have hBj : B i j = 0 := (hrow j).symm.trans hij
        rw [hij, hBj, zero_mul, zero_mul]
      · rw [hrow j, hnbr j hij l]

/-- **1-ring halo row independence for quadratic (`m ≤ 3`) fixed-sparsity GMRES polynomials**:
if `A` and `B` agree on row `i` and on every row `j` with `A i j ≠ 0`, then row `i` of
`fixedSparsityGmresPoly A 1 α` equals row `i` of `fixedSparsityGmresPoly B 1 α`. -/
theorem fixedSparsityGmresPoly_one_row_eq_of_eq_on_nbrs {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] {m : ℕ} (hm : m ≤ 3) {A B : Matrix F F R} {i : F}
    (hrow : ∀ l : F, A i l = B i l)
    (hnbr : ∀ j : F, A i j ≠ 0 → ∀ l : F, A j l = B j l)
    (α : Fin m → R) :
    fixedSparsityGmresPoly A 1 α i = fixedSparsityGmresPoly B 1 α i := by
  ext l
  simp only [fixedSparsityGmresPoly_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [congr_fun (fixedSparsityPower_one_row_eq_of_eq_on_nbrs hrow hnbr (by omega : (k : ℕ) ≤ 2)) l]

/-- **Degree-2 sharpness counterexample for post-projected powers**: for `k = 3`, two `3 × 3`
matrices `A` and `B` can agree on row `0` and on every row `j` with `A 0 j ≠ 0` while differing in
row `0` of `fixedSparsityPower _ 1 3`. -/
theorem exists_fixedSparsityPower_one_three_row_ne_of_eq_on_nbrs :
    ∃ (A B : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3),
      (∀ l : Fin 3, A i l = B i l) ∧
      (∀ j : Fin 3, A i j ≠ 0 → ∀ l : Fin 3, A j l = B j l) ∧
      fixedSparsityPower A 1 3 i ≠ fixedSparsityPower B 1 3 i := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  refine ⟨A, B, 0, fun l ↦ by fin_cases l <;> rfl, fun j hj l ↦ ?_, fun hEq ↦ ?_⟩
  · fin_cases j
    · fin_cases l <;> rfl
    · fin_cases l <;> rfl
    · simp [A] at hj
  · have h00 : fixedSparsityPower A 1 3 0 0 = fixedSparsityPower B 1 3 0 0 := congr_fun hEq 0
    have hA00 : fixedSparsityPower A 1 3 0 0 = 2 := by
      rw [fixedSparsityPower_apply_of_mem A 1 3 (by simp [A])]
      simp [A, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    have hB00 : fixedSparsityPower B 1 3 0 0 = 1 := by
      rw [fixedSparsityPower_apply_of_mem B 1 3 (by simp [B])]
      simp [B, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    linarith

/-- Iterated step-by-step fixed-sparsity matrix power `P_k`, projecting onto
`fixedSparsityPattern A s` after each multiplication step `P_{k+1} * A`. -/
noncomputable def iteratedFixedSparsityPower {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] (A : Matrix F F R) (s : ℕ) : ℕ → Matrix F F R
  | 0 => 1
  | 1 => A
  | k + 2 => by
    classical
    exact Matrix.sparsityProj (fixedSparsityPattern A s)
      (iteratedFixedSparsityPower A s (k + 1) * A)

@[simp, grind =] theorem iteratedFixedSparsityPower_zero {F R : Type*} [Fintype F]
    [DecidableEq F] [Semiring R] (A : Matrix F F R) (s : ℕ) :
    iteratedFixedSparsityPower A s 0 = 1 := rfl

@[simp, grind =] theorem iteratedFixedSparsityPower_one {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] (A : Matrix F F R) (s : ℕ) :
    iteratedFixedSparsityPower A s 1 = A := rfl

/-- Recursive step equation for `iteratedFixedSparsityPower A s (k + 2)`. -/
theorem iteratedFixedSparsityPower_add_two {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] (A : Matrix F F R) (s k : ℕ) [DecidablePred (· ∈ fixedSparsityPattern A s)] :
    iteratedFixedSparsityPower A s (k + 2) =
      Matrix.sparsityProj (fixedSparsityPattern A s)
        (iteratedFixedSparsityPower A s (k + 1) * A) := by
  classical
  exact sparsityProj_congr_decidable _ _ _ _

@[simp, grind =] theorem iteratedFixedSparsityPower_add_two_apply {F R : Type*} [Fintype F]
    [DecidableEq F] [Semiring R] (A : Matrix F F R) (s k : ℕ)
    [DecidablePred (· ∈ fixedSparsityPattern A s)] (i j : F) :
    iteratedFixedSparsityPower A s (k + 2) i j =
      if (i, j) ∈ fixedSparsityPattern A s
      then (iteratedFixedSparsityPower A s (k + 1) * A) i j else 0 := by
  rw [iteratedFixedSparsityPower_add_two, Matrix.sparsityProj_apply]

/-- For `k ≤ 2`, `iteratedFixedSparsityPower A s k` agrees with `fixedSparsityPower A s k`. -/
theorem iteratedFixedSparsityPower_eq_fixedSparsityPower_of_le_two {F R : Type*} [Fintype F]
    [DecidableEq F] [Semiring R] (A : Matrix F F R) (s : ℕ) {k : ℕ} (hk : k ≤ 2) :
    iteratedFixedSparsityPower A s k = fixedSparsityPower A s k := by
  classical
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
    simp
  · simp
  · obtain rfl : k = 2 := by omega
    rw [iteratedFixedSparsityPower_add_two, iteratedFixedSparsityPower_one, ← sq,
      fixedSparsityPower_of_two_le A s le_rfl]

/-- For every `k ≥ 2`, the support pattern of `iteratedFixedSparsityPower A s k` is contained in
`fixedSparsityPattern A s`. -/
theorem supportPattern_iteratedFixedSparsityPower_subset {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] (A : Matrix F F R) (s : ℕ) {k : ℕ} (hk : k ≥ 2) :
    Matrix.supportPattern (iteratedFixedSparsityPower A s k) ⊆ fixedSparsityPattern A s := by
  classical
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedFixedSparsityPower_add_two]
  exact Matrix.mem_sparsitySubmodule_iff_supportPattern_subset.mp
    (Matrix.sparsityProj_mem_sparsitySubmodule _ _)

private lemma iteratedFixedSparsityPower_one_row_invariant {F R : Type*} [Fintype F]
    [DecidableEq F] [Semiring R] {A B : Matrix F F R} {i : F}
    (hrow : ∀ l : F, A i l = B i l)
    (hnbr : ∀ j : F, A i j ≠ 0 → ∀ l : F, A j l = B j l) :
    ∀ k : ℕ, (iteratedFixedSparsityPower A 1 k i = iteratedFixedSparsityPower B 1 k i) ∧
      (1 ≤ k → ∀ j : F, iteratedFixedSparsityPower A 1 k i j ≠ 0 → A i j ≠ 0)
  | 0 => ⟨rfl, fun h ↦ absurd h (by decide)⟩
  | 1 => ⟨funext hrow, fun _ _ hj ↦ hj⟩
  | k + 2 => by
    classical
    obtain ⟨ih_row, ih_supp⟩ := iteratedFixedSparsityPower_one_row_invariant hrow hnbr (k + 1)
    have ih_supp' := ih_supp (by omega)
    have hmul : ∀ l : F,
        (iteratedFixedSparsityPower A 1 (k + 1) * A) i l =
          (iteratedFixedSparsityPower B 1 (k + 1) * B) i l := fun l ↦ by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : iteratedFixedSparsityPower A 1 (k + 1) i j = 0
      · have hBj : iteratedFixedSparsityPower B 1 (k + 1) i j = 0 :=
          (congr_fun ih_row j).symm.trans hij
        rw [hij, hBj, zero_mul, zero_mul]
      · rw [congr_fun ih_row j, hnbr j (ih_supp' j hij) l]
    refine ⟨funext fun l ↦ ?_, fun _ j hj ↦ ?_⟩
    · rw [iteratedFixedSparsityPower_add_two, iteratedFixedSparsityPower_add_two,
        Matrix.sparsityProj_apply, Matrix.sparsityProj_apply]
      by_cases hil : A i l = 0
      · have hBl : B i l = 0 := (hrow l).symm.trans hil
        simp [hil, hBl]
      · have hBl : B i l ≠ 0 := (hrow l) ▸ hil
        simp [hil, hBl, hmul l]
    · have hsub := supportPattern_iteratedFixedSparsityPower_subset A 1 (k := k + 2) (by omega)
      exact (mem_fixedSparsityPattern_one_iff A (i, j)).mp (hsub hj)

/-- **Arbitrary-degree 1-ring halo row independence for iterated fixed-sparsity powers**: if `A`
and `B` agree on row `i` and on every row `j` with `A i j ≠ 0`, then row `i` of
`iteratedFixedSparsityPower A 1 k` equals row `i` of `iteratedFixedSparsityPower B 1 k` for all
`k : ℕ`. -/
theorem iteratedFixedSparsityPower_one_row_eq_of_eq_on_nbrs {F R : Type*} [Fintype F]
    [DecidableEq F] [Semiring R] {A B : Matrix F F R} {i : F}
    (hrow : ∀ l : F, A i l = B i l)
    (hnbr : ∀ j : F, A i j ≠ 0 → ∀ l : F, A j l = B j l)
    (k : ℕ) :
    iteratedFixedSparsityPower A 1 k i = iteratedFixedSparsityPower B 1 k i :=
  (iteratedFixedSparsityPower_one_row_invariant hrow hnbr k).1

/-- Iterated fixed-sparsity GMRES matrix polynomial
`∑ k : Fin m, α k • iteratedFixedSparsityPower A s k`. -/
noncomputable def iteratedFixedSparsityGmresPoly {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] {m : ℕ} (A : Matrix F F R) (s : ℕ) (α : Fin m → R) : Matrix F F R :=
  ∑ k : Fin m, α k • iteratedFixedSparsityPower A s k

/-- Definitional formula for `iteratedFixedSparsityGmresPoly`. -/
theorem iteratedFixedSparsityGmresPoly_def {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] {m : ℕ} (A : Matrix F F R) (s : ℕ) (α : Fin m → R) :
    iteratedFixedSparsityGmresPoly A s α =
      ∑ k : Fin m, α k • iteratedFixedSparsityPower A s k := rfl

@[simp, grind =] theorem iteratedFixedSparsityGmresPoly_apply {F R : Type*} [Fintype F]
    [DecidableEq F] [Semiring R] {m : ℕ} (A : Matrix F F R) (s : ℕ) (α : Fin m → R)
    (i j : F) :
    iteratedFixedSparsityGmresPoly A s α i j =
      ∑ k : Fin m, α k * iteratedFixedSparsityPower A s k i j := by
  rw [iteratedFixedSparsityGmresPoly_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

@[simp, grind =] theorem iteratedFixedSparsityGmresPoly_zero {F R : Type*} [Fintype F]
    [DecidableEq F] [Semiring R] (A : Matrix F F R) (s : ℕ) (α : Fin 0 → R) :
    iteratedFixedSparsityGmresPoly A s α = 0 := by
  simp [iteratedFixedSparsityGmresPoly]

/-- **Arbitrary-degree 1-ring halo row independence for iterated fixed-sparsity GMRES
polynomials**: if `A` and `B` agree on row `i` and on every row `j` with `A i j ≠ 0`, then row
`i` of `iteratedFixedSparsityGmresPoly A 1 α` equals row `i` of
`iteratedFixedSparsityGmresPoly B 1 α` for every degree `m : ℕ`. -/
theorem iteratedFixedSparsityGmresPoly_one_row_eq_of_eq_on_nbrs {F R : Type*} [Fintype F]
    [DecidableEq F] [Semiring R] {m : ℕ} {A B : Matrix F F R} {i : F}
    (hrow : ∀ l : F, A i l = B i l)
    (hnbr : ∀ j : F, A i j ≠ 0 → ∀ l : F, A j l = B j l)
    (α : Fin m → R) :
    iteratedFixedSparsityGmresPoly A 1 α i = iteratedFixedSparsityGmresPoly B 1 α i := by
  ext l
  simp only [iteratedFixedSparsityGmresPoly_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [congr_fun (iteratedFixedSparsityPower_one_row_eq_of_eq_on_nbrs hrow hnbr k) l]

private lemma isDiag_pow {F R : Type*} [Fintype F] [DecidableEq F] [Semiring R]
    {A : Matrix F F R} (hA : A.IsDiag) : ∀ k : ℕ, (A ^ k).IsDiag
  | 0 => Matrix.isDiag_one
  | k + 1 => fun i j hij ↦ by
    dsimp only
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases eq_or_ne m j with rfl | hmj
    · rw [isDiag_pow hA k hij, zero_mul]
    · rw [hA hmj, mul_zero]

/-- If `A` is diagonal, then `fixedSparsityPower A s k` is diagonal for all `s, k : ℕ`. -/
theorem isDiag_fixedSparsityPower_of_isDiag {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] {A : Matrix F F R} (hA : A.IsDiag) (s k : ℕ) :
    (fixedSparsityPower A s k).IsDiag := by
  classical
  intro i j hij
  have hpow : (A ^ k) i j = 0 := isDiag_pow hA k hij
  rw [fixedSparsityPower_apply]
  split_ifs <;> simp [hpow]

/-- **Diagonal preservation for fixed-sparsity GMRES polynomials**: if `A` is diagonal (as when
F-points form an independent set in the adjacency graph), then `fixedSparsityGmresPoly A s α` is
diagonal for all `m, s, α`. -/
theorem isDiag_fixedSparsityGmresPoly_of_isDiag {F R : Type*} [Fintype F] [DecidableEq F]
    [Semiring R] {m : ℕ} {A : Matrix F F R} (hA : A.IsDiag) (s : ℕ) (α : Fin m → R) :
    (fixedSparsityGmresPoly A s α).IsDiag := by
  intro i j hij
  simp only [fixedSparsityGmresPoly_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [isDiag_fixedSparsityPower_of_isDiag hA s k hij, mul_zero]

end FixedSparsityPowers

/-! ### 4. Concrete two-grid reduction-multigrid and fixed-sparsity witnesses -/

section Witnesses

/-- **Active two-grid reduction-multigrid witness on `Fin 2 ⊕ Fin 1`**: verifies exact Schur
complement `[5 / 3]` under one-point prolongation and exact two-grid error annihilation
`fPointSmoother A Aff⁻¹ * amgErrorPropagation (idealRestrictor Acf Aff) A`
on a non-symmetric strictly diagonally dominant block system. -/
theorem exists_reductionMultigrid_twoGrid_exact_witness :
    let Aff : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![0, 3]]
    let Afc : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-1], ![-1]]
    let Acf : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, -1]]
    let Acc : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let A := cfBlockMatrix Aff Afc Acf Acc
    IsUnit Aff ∧
      Matrix.genSchurComplement₂₂ Acc Acf Afc Aff⁻¹ = Matrix.of ![![(5 / 3 : ℝ)]] ∧
      Matrix.amgCoarseMatrix (idealRestrictor Acf Aff) A (onePointProlongator (Fin 2) (Fin 1) ℝ) =
        Matrix.of ![![(5 / 3 : ℝ)]] ∧
      fPointSmoother A Aff⁻¹ *
        Matrix.amgErrorPropagation (idealRestrictor Acf Aff) A
          (onePointProlongator (Fin 2) (Fin 1) ℝ) = 0 := by
  intro Aff Afc Acf Acc A
  let AffInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2⁻¹, 6⁻¹], ![0, 3⁻¹]]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hAff_mul : Aff * AffInv = 1 := by
    ext i j
    revert i j
    rw [Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [Aff, AffInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne h01]
    norm_num
  have hAff : IsUnit Aff := isUnit_iff_exists_inv.mpr ⟨AffInv, hAff_mul⟩
  have hAff_inv : Aff⁻¹ = AffInv := Matrix.inv_eq_right_inv hAff_mul
  have hS : Matrix.genSchurComplement₂₂ Acc Acf Afc Aff⁻¹ = Matrix.of ![![(5 / 3 : ℝ)]] := by
    rw [Matrix.genSchurComplement₂₂_def, hAff_inv]
    ext i j
    revert i j
    rw [Fin.forall_fin_one, Fin.forall_fin_one]
    simp only [Acc, Acf, Afc, AffInv, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hS_unit : IsUnit (Matrix.genSchurComplement₂₂ Acc Acf Afc Aff⁻¹) := by
    rw [hS]
    refine isUnit_iff_exists_inv.mpr ⟨Matrix.of ![![(3 / 5 : ℝ)]], ?_⟩
    ext i j
    revert i j
    rw [Fin.forall_fin_one, Fin.forall_fin_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.one_apply_eq]
    norm_num
  refine ⟨hAff, hS, ?_, fPointSmoother_mul_amgErrorPropagation_ideal Afc Acf Acc hAff hS_unit 0⟩
  rw [idealRestrictor_mul_cfBlockMatrix_mul_onePoint Afc Acf Acc hAff, hS]

/-- **Active distance-2 restrictor locality and diagonal preservation witness**: verifies
`distanceTwoRestrictor_locality` on a `Fin 3` path matrix and diagonal preservation
`isDiag_fixedSparsityGmresPoly_of_isDiag` on an independent-set `Fin 2` fine block. -/
theorem exists_distanceTwoRestrictor_and_isDiag_witness :
    let Aff : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![2, -1, 0], ![-1, 2, -1], ![0, -1, 2]]
    let Acf : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]
    let α : Fin 2 → ℝ := ![1, 2⁻¹]
    approxRestrictor Acf (fixedSparsityGmresPoly Aff 1 α) 0 (Sum.inl 2) = 0 ∧
      (Acf 0 1 ≠ 0 ∨ ∃ f' : Fin 3, Acf 0 f' ≠ 0 ∧ Aff f' 1 ≠ 0) ∧
      (fixedSparsityGmresPoly (Matrix.diagonal ![(2 : ℝ), 3]) 1 α).IsDiag := by
  intro Aff Acf α
  have h02 : approxRestrictor Acf (fixedSparsityGmresPoly Aff 1 α) 0 (Sum.inl 2) = 0 := by
    simp [approxRestrictor_apply_inl, fixedSparsityGmresPoly_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, Acf, Aff, α]
  have hloc : Acf 0 1 ≠ 0 ∨ ∃ f' : Fin 3, Acf 0 f' ≠ 0 ∧ Aff f' 1 ≠ 0 :=
    Or.inr ⟨0, by simp [Acf], by simp [Aff]⟩
  exact ⟨h02, hloc, isDiag_fixedSparsityGmresPoly_of_isDiag (Matrix.isDiag_diagonal _) 1 α⟩

end Witnesses

end Papers.arxiv_2408_08262
