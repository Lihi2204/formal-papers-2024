module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Macedo, "Advanced Algebraic
   Manipulation Techniques in Quadratic Programming for Fuzzy Clustering with Generalized
   Capacity Constraints", arXiv:2411.07257 (v1), https://arxiv.org/abs/2411.07257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07257/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Papers.arxiv_2411_07257.ConstraintMatrix
public import Papers.arxiv_2411_07257.Defs

/-!
# Reduced KKT Linear System, Block Decomposition, and Schur-Complement Solver

Linear-algebraic reduction of the equality-constrained simplified membership subproblem for Roger
Macêdo, *Advanced Algebraic Manipulation Techniques in Quadratic Programming for Fuzzy Clustering
with Generalized Capacity Constraints* (`arXiv:2411.07257v1`), proved under standard Lean axioms.

## Main declarations

- **Diagonal distance Hessian and KKT saddle-point matrices**: `diagDistSq`, `invDiagDistSq`,
  `posDef_diagDistSq`, `posDef_invDiagDistSq`, `diagDistSq_inv_eq`, `posDef_two_smul_diagDistSq`,
  `two_smul_diagDistSq_inv_eq`, `kktBlockMat`, `reducedKKTBlockMat`.
- **Full-rank `(g + n - 1) × (g + n - 1)` reduced normal system**: `normalMat`,
  `reducedNormalMat`, `posDef_reducedNormalMat`, `isUnit_reducedNormalMat`,
  `isUnit_reducedKKTBlockMat`, `existsUnique_reducedKKT_mulVec`, `reducedKKT_mulVec_iff`,
  `reducedKKT_primal_eq_weightedMinNormSol`, `simplifiedMinimizer_eq_reducedNormal`,
  `posSemidef_normalMat`, `normalMat_mulVec_redundantRowVec`, `not_isUnit_normalMat`.
- **Explicit block decomposition of `H Q⁻¹ Hᵀ`**: `pointDiagBlock`, `clusterDiagBlock`,
  `crossBlock`, `reducedClusterDiagBlock`, `reducedCrossBlock`, `normalMat_eq_fromBlocks`,
  `reducedNormalMat_eq_fromBlocks`, `posDef_pointDiagBlock`, `pointDiagBlock_inv_eq`.
- **`n`-independent `(g - 1) × (g - 1)` Schur-complement system**: `clusterSchurMat`,
  `clusterSchurRhs`, `posDef_clusterSchurMat`, `isUnit_clusterSchurMat`, `schurBeta`,
  `schurAlpha`, `schurSimplifiedSol`, `reducedNormalMat_mulVec_schur`,
  `schurSimplifiedSol_eq_reducedNormalSol`, `schurSimplifiedSol_isUniqueMin`,
  `isMinOn_quadObj_simplifiedFeasibleSet_iff_eq_schurSimplifiedSol`.

## Source correspondence

Anchored to `algebric_fuzzy__5_.tex` (`arXiv:2411.07257v1`):
- Section 3.4.4, eq. `\eqref{eq:KKT_system}`: `diagDistSq`, `invDiagDistSq`, `kktBlockMat`,
  `reducedKKTBlockMat`.
- Section 3.4.4, Theorem 3.3 and eq. `\eqref{eq:reduced_system}` (repaired):
  `reducedNormalMat`, `posDef_reducedNormalMat`, `isUnit_reducedKKTBlockMat`,
  `reducedKKT_mulVec_iff`, `simplifiedMinimizer_eq_reducedNormal`, `not_isUnit_normalMat`, and the
  `(g - 1) × (g - 1)` Schur-complement reduction `clusterSchurMat`, `posDef_clusterSchurMat`,
  `reducedNormalMat_mulVec_schur`, `schurSimplifiedSol_isUniqueMin`.
- Section 3.5.1, Lemma 3.4 (Block Decomposition): `pointDiagBlock`, `clusterDiagBlock`,
  `crossBlock`, `reducedClusterDiagBlock`, `reducedCrossBlock`, `normalMat_eq_fromBlocks`,
  `reducedNormalMat_eq_fromBlocks`, `posDef_pointDiagBlock`, `pointDiagBlock_inv_eq`.

## Formalization Notes

In `algebric_fuzzy__5_.tex` (Section 3.4.4, Theorem 3.3 and eq. `\eqref{eq:reduced_system}`),
eliminating `v*` from `2 Q v* + Hᵀ λ* = 0` and `H v* = h` yields `H Q⁻¹ Hᵀ λ* = -2 h` rather than
`H Q⁻¹ Hᵀ λ* = h`, and the full `(n + g) × (n + g)` matrix `H Q⁻¹ Hᵀ` is singular with
`redundantRowVec g z` in its kernel. Dropping the redundant last capacity equation produces the
symmetric positive-definite `(g + n - 1) × (g + n - 1)` system `reducedNormalMat d z *ᵥ lam =
(-2) • reducedRhsVec n μ`, and taking the Schur complement with respect to the diagonal block
`pointDiagBlock d` produces the genuinely `n`-independent `(g - 1) × (g - 1)` symmetric
positive-definite system `clusterSchurMat d z *ᵥ β = clusterSchurRhs d z μ`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2411_07257

/-! ### Diagonal Distance Matrix and KKT Block Matrices -/

section DiagAndKKT

variable {g n : ℕ}

/-- Diagonal matrix `Q = diag(d_{ij}²)` indexed by row-major pairs `(i, j) : Fin g × Fin n`. -/
def diagDistSq (d : Matrix (Fin g) (Fin n) ℝ) : Matrix (Fin g × Fin n) (Fin g × Fin n) ℝ :=
  Matrix.diagonal fun p ↦ (d p.1 p.2) ^ 2

lemma diagDistSq_def (d : Matrix (Fin g) (Fin n) ℝ) :
    diagDistSq d = Matrix.diagonal fun p ↦ (d p.1 p.2) ^ 2 := by rfl

@[simp]
lemma diagDistSq_apply (d : Matrix (Fin g) (Fin n) ℝ) (p q : Fin g × Fin n) :
    diagDistSq d p q = if p = q then (d p.1 p.2) ^ 2 else 0 := by
  rw [diagDistSq_def, Matrix.diagonal_apply]

/-- Explicit diagonal inverse matrix `diag((d_{ij}²)⁻¹)` for `diagDistSq d`. -/
noncomputable def invDiagDistSq (d : Matrix (Fin g) (Fin n) ℝ) :
    Matrix (Fin g × Fin n) (Fin g × Fin n) ℝ :=
  Matrix.diagonal fun p ↦ ((d p.1 p.2) ^ 2)⁻¹

lemma invDiagDistSq_def (d : Matrix (Fin g) (Fin n) ℝ) :
    invDiagDistSq d = Matrix.diagonal fun p ↦ ((d p.1 p.2) ^ 2)⁻¹ := by rfl

@[simp]
lemma invDiagDistSq_apply (d : Matrix (Fin g) (Fin n) ℝ) (p q : Fin g × Fin n) :
    invDiagDistSq d p q = if p = q then ((d p.1 p.2) ^ 2)⁻¹ else 0 := by
  rw [invDiagDistSq_def, Matrix.diagonal_apply]

/-- When all squared distances are strictly positive, `diagDistSq d` is positive definite. -/
theorem posDef_diagDistSq {d : Matrix (Fin g) (Fin n) ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) :
    (diagDistSq d).PosDef := by
  rw [diagDistSq_def, Matrix.posDef_diagonal_iff]
  exact fun p ↦ hd p.1 p.2

/-- When all squared distances are strictly positive, `invDiagDistSq d` is positive definite. -/
theorem posDef_invDiagDistSq {d : Matrix (Fin g) (Fin n) ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) :
    (invDiagDistSq d).PosDef := by
  rw [invDiagDistSq_def, Matrix.posDef_diagonal_iff]
  exact fun p ↦ inv_pos.mpr (hd p.1 p.2)

/-- Right-inverse identity `diagDistSq d * invDiagDistSq d = 1` under positive squared
distances. -/
theorem diagDistSq_mul_invDiagDistSq {d : Matrix (Fin g) (Fin n) ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) :
    diagDistSq d * invDiagDistSq d = 1 := by
  rw [diagDistSq_def, invDiagDistSq_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext p
  exact mul_inv_cancel₀ (ne_of_gt (hd p.1 p.2))

/-- Under positive squared distances, the nonsingular inverse `(diagDistSq d)⁻¹` equals
`invDiagDistSq d`. -/
theorem diagDistSq_inv_eq {d : Matrix (Fin g) (Fin n) ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) :
    (diagDistSq d)⁻¹ = invDiagDistSq d :=
  Matrix.inv_eq_right_inv (diagDistSq_mul_invDiagDistSq hd)

/-- Entrywise diagonal representation of `(2 : ℝ) • diagDistSq d`. -/
theorem two_smul_diagDistSq_eq (d : Matrix (Fin g) (Fin n) ℝ) :
    (2 : ℝ) • diagDistSq d = Matrix.diagonal fun p ↦ 2 * (d p.1 p.2) ^ 2 := by
  ext p q
  by_cases h : p = q <;> simp [h]

/-- When all squared distances are strictly positive, `(2 : ℝ) • diagDistSq d` is positive
definite. -/
theorem posDef_two_smul_diagDistSq {d : Matrix (Fin g) (Fin n) ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) :
    ((2 : ℝ) • diagDistSq d).PosDef := by
  rw [two_smul_diagDistSq_eq, Matrix.posDef_diagonal_iff]
  exact fun p ↦ mul_pos two_pos (hd p.1 p.2)

/-- Under positive squared distances,
`((2 : ℝ) • diagDistSq d)⁻¹ = (1 / 2 : ℝ) • invDiagDistSq d`. -/
theorem two_smul_diagDistSq_inv_eq {d : Matrix (Fin g) (Fin n) ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) :
    ((2 : ℝ) • diagDistSq d)⁻¹ = (1 / 2 : ℝ) • invDiagDistSq d := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, diagDistSq_mul_invDiagDistSq hd]
  norm_num

/-- Full KKT saddle-point block matrix `[2 Q, Hᵀ; H, 0]` for the simplified membership subproblem.
-/
def kktBlockMat (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix ((Fin g × Fin n) ⊕ (Fin n ⊕ Fin g)) ((Fin g × Fin n) ⊕ (Fin n ⊕ Fin g)) ℝ :=
  Matrix.fromBlocks ((2 : ℝ) • diagDistSq d) (constraintMat g z)ᵀ (constraintMat g z) 0

lemma kktBlockMat_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    kktBlockMat d z =
      Matrix.fromBlocks ((2 : ℝ) • diagDistSq d) (constraintMat g z)ᵀ (constraintMat g z) 0 := by
  rfl

/-- Action of `kktBlockMat d z` on a block vector `Sum.elim v lam`. -/
@[simp]
lemma kktBlockMat_mulVec_elim (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ)
    (v : Fin g × Fin n → ℝ) (lam : Fin n ⊕ Fin g → ℝ) :
    kktBlockMat d z *ᵥ Sum.elim v lam =
      Sum.elim (((2 : ℝ) • diagDistSq d) *ᵥ v + (constraintMat g z)ᵀ *ᵥ lam)
        (constraintMat g z *ᵥ v) := by
  rw [kktBlockMat_def, Matrix.fromBlocks_mulVec]
  simp

/-- Reduced KKT saddle-point block matrix `[2 Q, H_redᵀ; H_red, 0]` obtained by dropping the
redundant last capacity equation. -/
def reducedKKTBlockMat (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix ((Fin g × Fin n) ⊕ (Fin n ⊕ Fin (g - 1)))
      ((Fin g × Fin n) ⊕ (Fin n ⊕ Fin (g - 1))) ℝ :=
  Matrix.fromBlocks ((2 : ℝ) • diagDistSq d) (reducedConstraintMat g z)ᵀ
    (reducedConstraintMat g z) 0

lemma reducedKKTBlockMat_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    reducedKKTBlockMat d z =
      Matrix.fromBlocks ((2 : ℝ) • diagDistSq d) (reducedConstraintMat g z)ᵀ
        (reducedConstraintMat g z) 0 := by
  rfl

/-- Action of `reducedKKTBlockMat d z` on a block vector `Sum.elim v lam`. -/
@[simp]
lemma reducedKKTBlockMat_mulVec_elim (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ)
    (v : Fin g × Fin n → ℝ) (lam : Fin n ⊕ Fin (g - 1) → ℝ) :
    reducedKKTBlockMat d z *ᵥ Sum.elim v lam =
      Sum.elim (((2 : ℝ) • diagDistSq d) *ᵥ v + (reducedConstraintMat g z)ᵀ *ᵥ lam)
        (reducedConstraintMat g z *ᵥ v) := by
  rw [reducedKKTBlockMat_def, Matrix.fromBlocks_mulVec]
  simp

end DiagAndKKT

/-! ### Full and Reduced Normal Systems -/

section ReducedNormalSystem

variable {g n : ℕ}

/-- Full `(n + g) × (n + g)` normal matrix `H Q⁻¹ Hᵀ`. -/
noncomputable def normalMat (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin g) (Fin n ⊕ Fin g) ℝ :=
  constraintMat g z * (diagDistSq d)⁻¹ * (constraintMat g z)ᵀ

lemma normalMat_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    normalMat d z = constraintMat g z * (diagDistSq d)⁻¹ * (constraintMat g z)ᵀ := by rfl

/-- Reduced `(n + (g - 1)) × (n + (g - 1))` normal matrix `H_red Q⁻¹ H_redᵀ`. -/
noncomputable def reducedNormalMat (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix (Fin n ⊕ Fin (g - 1)) (Fin n ⊕ Fin (g - 1)) ℝ :=
  reducedConstraintMat g z * (diagDistSq d)⁻¹ * (reducedConstraintMat g z)ᵀ

lemma reducedNormalMat_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    reducedNormalMat d z =
      reducedConstraintMat g z * (diagDistSq d)⁻¹ * (reducedConstraintMat g z)ᵀ := by rfl

/-- Whenever `g ≠ 0`, `d_{ij}² > 0`, and some weight `z j₀` is nonzero, the reduced normal matrix
`reducedNormalMat d z` is symmetric positive definite. -/
theorem posDef_reducedNormalMat [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    (reducedNormalMat d z).PosDef := by
  rw [reducedNormalMat_def, ← Matrix.schurComplement1_def]
  exact (posDef_diagDistSq hd).posDef_schurComplement1 (hasFullRowRank_reducedConstraintMat hz)

/-- Whenever `g ≠ 0`, `d_{ij}² > 0`, and some weight `z j₀` is nonzero, `reducedNormalMat d z` is
invertible. -/
theorem isUnit_reducedNormalMat [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    IsUnit (reducedNormalMat d z) :=
  (posDef_reducedNormalMat hd hz).isUnit

private lemma two_smul_diagDistSq_inv_inv {d : Matrix (Fin g) (Fin n) ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) :
    (((2 : ℝ) • diagDistSq d)⁻¹)⁻¹ = (2 : ℝ) • diagDistSq d := by
  have hdet : IsUnit ((2 : ℝ) • diagDistSq d).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_two_smul_diagDistSq hd).isUnit
  exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hdet)

private lemma reducedConstraintMat_mul_two_smul_inv_mul_transpose
    {d : Matrix (Fin g) (Fin n) ℝ} (z : Fin n → ℝ) (hd : ∀ i j, 0 < (d i j) ^ 2) :
    reducedConstraintMat g z * ((2 : ℝ) • diagDistSq d)⁻¹ * (reducedConstraintMat g z)ᵀ =
      (1 / 2 : ℝ) • reducedNormalMat d z := by
  rw [two_smul_diagDistSq_inv_eq hd, ← diagDistSq_inv_eq hd, Matrix.mul_smul, Matrix.smul_mul,
    reducedNormalMat_def]

private lemma inv_half_smul_reducedNormalMat [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ}
    {z : Fin n → ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    ((1 / 2 : ℝ) • reducedNormalMat d z)⁻¹ = (2 : ℝ) • (reducedNormalMat d z)⁻¹ := by
  have hdet : IsUnit (reducedNormalMat d z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_reducedNormalMat hd hz)
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv _ hdet]
  norm_num

private lemma weightedMinNormSol_two_smul_inv_eq [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ}
    {z : Fin n → ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0)
    (b : Fin n ⊕ Fin (g - 1) → ℝ) :
    Matrix.weightedMinNormSol ((2 : ℝ) • diagDistSq d)⁻¹ (reducedConstraintMat g z) b =
      Matrix.weightedMinNormSol (diagDistSq d)⁻¹ (reducedConstraintMat g z) b := by
  rw [Matrix.weightedMinNormSol_def, Matrix.weightedMinNormSol_def,
    reducedConstraintMat_mul_two_smul_inv_mul_transpose z hd,
    inv_half_smul_reducedNormalMat hd hz, two_smul_diagDistSq_inv_eq hd, ← diagDistSq_inv_eq hd,
    ← reducedNormalMat_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  norm_num

private lemma isUnit_reducedConstraint_two_smul_inv [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ}
    {z : Fin n → ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    IsUnit (reducedConstraintMat g z * ((2 : ℝ) • diagDistSq d)⁻¹ *
      (reducedConstraintMat g z)ᵀ) :=
  ((hasFullRowRank_reducedConstraintMat hz).posDef_mul_mul_transpose
    (posDef_two_smul_diagDistSq hd).inv).isUnit

/-- Whenever `g ≠ 0`, `d_{ij}² > 0`, and some weight `z j₀` is nonzero, the reduced KKT block
matrix `reducedKKTBlockMat d z` is invertible. -/
theorem isUnit_reducedKKTBlockMat [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    IsUnit (reducedKKTBlockMat d z) := by
  have hkkt := Matrix.isUnit_kktMatrix (posDef_two_smul_diagDistSq hd).inv
    (isUnit_reducedConstraint_two_smul_inv hd hz)
  rwa [two_smul_diagDistSq_inv_inv hd, ← reducedKKTBlockMat_def] at hkkt

/-- Whenever `g ≠ 0`, `d_{ij}² > 0`, and some weight `z j₀` is nonzero, the reduced KKT block
system admits a unique solution for every right-hand side `μ`. -/
theorem existsUnique_reducedKKT_mulVec [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) (μ : Fin g → ℝ) :
    ∃! w : (Fin g × Fin n) ⊕ (Fin n ⊕ Fin (g - 1)) → ℝ,
      reducedKKTBlockMat d z *ᵥ w = Sum.elim (0 : Fin g × Fin n → ℝ) (reducedRhsVec n μ) := by
  have hu := Matrix.existsUnique_kkt_mulVec (posDef_two_smul_diagDistSq hd).inv
    (isUnit_reducedConstraint_two_smul_inv hd hz) (0 : Fin g × Fin n → ℝ) (reducedRhsVec n μ)
  rwa [two_smul_diagDistSq_inv_inv hd, ← reducedKKTBlockMat_def] at hu

/-- Exact elimination of the primal variable `v` from the reduced KKT block system yields the
normal equation `reducedNormalMat d z *ᵥ lam = (-2) • reducedRhsVec n μ` with the factor `-2`. -/
theorem reducedKKT_mulVec_iff [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) (μ : Fin g → ℝ)
    (v : Fin g × Fin n → ℝ) (lam : Fin n ⊕ Fin (g - 1) → ℝ) :
    reducedKKTBlockMat d z *ᵥ Sum.elim v lam =
        Sum.elim (0 : Fin g × Fin n → ℝ) (reducedRhsVec n μ) ↔
      reducedNormalMat d z *ᵥ lam = (-2 : ℝ) • reducedRhsVec n μ ∧
        v = (-(1 / 2 : ℝ)) •
          ((diagDistSq d)⁻¹ *ᵥ ((reducedConstraintMat g z)ᵀ *ᵥ lam)) := by
  have hRN_det : IsUnit (reducedNormalMat d z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_reducedNormalMat hd hz)
  have hkkt := Matrix.kkt_mulVec_iff (posDef_two_smul_diagDistSq hd).inv
    (isUnit_reducedConstraint_two_smul_inv hd hz)
    (0 : Fin g × Fin n → ℝ) (reducedRhsVec n μ) v lam
  rw [two_smul_diagDistSq_inv_inv hd, ← reducedKKTBlockMat_def] at hkkt
  simp only [Matrix.mulVec_zero, add_zero, sub_zero, zero_sub] at hkkt
  rw [hkkt, weightedMinNormSol_two_smul_inv_eq hd hz,
    reducedConstraintMat_mul_two_smul_inv_mul_transpose z hd,
    inv_half_smul_reducedNormalMat hd hz]
  have hlam_rhs :
      ((2 : ℝ) • (reducedNormalMat d z)⁻¹) *ᵥ (-reducedRhsVec n μ) =
        (reducedNormalMat d z)⁻¹ *ᵥ ((-2 : ℝ) • reducedRhsVec n μ) := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_neg, neg_smul]
  rw [hlam_rhs]
  have hlam_iff :
      lam = (reducedNormalMat d z)⁻¹ *ᵥ ((-2 : ℝ) • reducedRhsVec n μ) ↔
        reducedNormalMat d z *ᵥ lam = (-2 : ℝ) • reducedRhsVec n μ := by
    constructor
    · intro h
      rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRN_det, Matrix.one_mulVec]
    · intro h
      have hmul := congrArg ((reducedNormalMat d z)⁻¹ *ᵥ ·) h
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hRN_det, Matrix.one_mulVec] using hmul
  have hv_eq (hlam : lam = (reducedNormalMat d z)⁻¹ *ᵥ ((-2 : ℝ) • reducedRhsVec n μ)) :
      (-(1 / 2 : ℝ)) • ((diagDistSq d)⁻¹ *ᵥ ((reducedConstraintMat g z)ᵀ *ᵥ lam)) =
        Matrix.weightedMinNormSol (diagDistSq d)⁻¹ (reducedConstraintMat g z)
          (reducedRhsVec n μ) := by
    rw [hlam, Matrix.weightedMinNormSol_def, ← reducedNormalMat_def]
    simp only [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    norm_num
  constructor
  · rintro ⟨hv, hlam⟩
    exact ⟨hlam_iff.mp hlam, by rw [hv, hv_eq hlam]⟩
  · rintro ⟨hlam, hv⟩
    have hlam' := hlam_iff.mpr hlam
    exact ⟨by rw [hv, hv_eq hlam'], hlam'⟩

/-- The primal component of any solution to the reduced KKT block system equals the weighted
minimum-norm solution `Matrix.weightedMinNormSol (diagDistSq d)⁻¹ (reducedConstraintMat g z)
(reducedRhsVec n μ)`. -/
theorem reducedKKT_primal_eq_weightedMinNormSol [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ}
    {z : Fin n → ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0)
    {μ : Fin g → ℝ} {v : Fin g × Fin n → ℝ} {lam : Fin n ⊕ Fin (g - 1) → ℝ}
    (hkkt : reducedKKTBlockMat d z *ᵥ Sum.elim v lam =
      Sum.elim (0 : Fin g × Fin n → ℝ) (reducedRhsVec n μ)) :
    v = Matrix.weightedMinNormSol (diagDistSq d)⁻¹ (reducedConstraintMat g z)
      (reducedRhsVec n μ) := by
  have hkkt' : Matrix.fromBlocks (((2 : ℝ) • diagDistSq d)⁻¹)⁻¹ (reducedConstraintMat g z)ᵀ
      (reducedConstraintMat g z) 0 *ᵥ Sum.elim v lam =
      Sum.elim (0 : Fin g × Fin n → ℝ) (reducedRhsVec n μ) := by
    rwa [two_smul_diagDistSq_inv_inv hd, ← reducedKKTBlockMat_def]
  rw [Matrix.kkt_primal_eq_weightedMinNormSol_of_zero (posDef_two_smul_diagDistSq hd).inv
    (isUnit_reducedConstraint_two_smul_inv hd hz) hkkt',
    weightedMinNormSol_two_smul_inv_eq hd hz]

/-- Closed-form optimal multipliers from the reduced normal system. -/
noncomputable def reducedNormalLam (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ)
    (μ : Fin g → ℝ) : Fin n ⊕ Fin (g - 1) → ℝ :=
  (reducedNormalMat d z)⁻¹ *ᵥ ((-2 : ℝ) • reducedRhsVec n μ)

lemma reducedNormalLam_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    reducedNormalLam d z μ = (reducedNormalMat d z)⁻¹ *ᵥ ((-2 : ℝ) • reducedRhsVec n μ) := by rfl

/-- Closed-form membership matrix reconstructed from `reducedNormalLam`. -/
noncomputable def reducedNormalSol (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ)
    (μ : Fin g → ℝ) : Matrix (Fin g) (Fin n) ℝ :=
  vecRow.symm ((-(1 / 2 : ℝ)) •
    ((diagDistSq d)⁻¹ *ᵥ ((reducedConstraintMat g z)ᵀ *ᵥ reducedNormalLam d z μ)))

lemma reducedNormalSol_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    reducedNormalSol d z μ =
      vecRow.symm ((-(1 / 2 : ℝ)) •
        ((diagDistSq d)⁻¹ *ᵥ ((reducedConstraintMat g z)ᵀ *ᵥ reducedNormalLam d z μ))) := by rfl

/-- Characterization of global optimality for the simplified quadratic subproblem by equality with
`reducedNormalSol d z μ`. -/
theorem isMinOn_quadObj_simplifiedFeasibleSet_iff_eq_reducedNormalSol [NeZero g]
    {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0)
    (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) (U : Matrix (Fin g) (Fin n) ℝ) :
    (U ∈ simplifiedFeasibleSet z μ ∧ IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U) ↔
      U = reducedNormalSol d z μ := by
  have hRN_det : IsUnit (reducedNormalMat d z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_reducedNormalMat hd hz)
  rw [isMinOn_quadObj_simplifiedFeasibleSet_iff_exists_reduced_kkt d hbal U]
  have hstep :
      (∃ lam : Fin n ⊕ Fin (g - 1) → ℝ,
        ((2 : ℝ) • Matrix.diagonal (fun p : Fin g × Fin n ↦ (d p.1 p.2) ^ 2)) *ᵥ vecRow U +
            (reducedConstraintMat g z)ᵀ *ᵥ lam = 0 ∧
          reducedConstraintMat g z *ᵥ vecRow U = reducedRhsVec n μ) ↔
        ∃ lam : Fin n ⊕ Fin (g - 1) → ℝ,
          reducedKKTBlockMat d z *ᵥ Sum.elim (vecRow U) lam =
            Sum.elim (0 : Fin g × Fin n → ℝ) (reducedRhsVec n μ) := by
    refine exists_congr fun lam ↦ ?_
    rw [reducedKKTBlockMat_mulVec_elim, ← diagDistSq_def]
    constructor
    · rintro ⟨h1, h2⟩
      ext (p | r) <;> simp [h1, h2]
    · intro h
      exact ⟨congrArg (fun f ↦ f ∘ Sum.inl) h, congrArg (fun f ↦ f ∘ Sum.inr) h⟩
  rw [hstep]
  constructor
  · rintro ⟨lam, hkkt⟩
    obtain ⟨hnorm, hv⟩ := (reducedKKT_mulVec_iff hd hz μ (vecRow U) lam).mp hkkt
    have hlam : lam = reducedNormalLam d z μ := by
      rw [reducedNormalLam_def]
      have hmul := congrArg ((reducedNormalMat d z)⁻¹ *ᵥ ·) hnorm
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hRN_det, Matrix.one_mulVec] using hmul
    apply vecRow.injective
    rw [hv, hlam, reducedNormalSol_def, LinearEquiv.apply_symm_apply]
  · intro hU
    subst hU
    refine ⟨reducedNormalLam d z μ, (reducedKKT_mulVec_iff hd hz μ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [reducedNormalLam_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRN_det,
        Matrix.one_mulVec]
    · rw [reducedNormalSol_def, LinearEquiv.apply_symm_apply]

/-- The unique global minimizer of the simplified quadratic membership subproblem is given by the
full-rank `(g + n - 1) × (g + n - 1)` reduced normal system with factor `-2`, and its
vectorization equals the weighted minimum-norm solution `Matrix.weightedMinNormSol`. -/
theorem simplifiedMinimizer_eq_reducedNormal [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ}
    {z : Fin n → ℝ} {μ : Fin g → ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2)
    (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    let lamStar := (reducedNormalMat d z)⁻¹ *ᵥ ((-2 : ℝ) • reducedRhsVec n μ)
    let UStar := vecRow.symm
      ((-(1 / 2 : ℝ)) • ((diagDistSq d)⁻¹ *ᵥ ((reducedConstraintMat g z)ᵀ *ᵥ lamStar)))
    (UStar ∈ simplifiedFeasibleSet z μ ∧
      IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) UStar) ∧
    (∀ U, U ∈ simplifiedFeasibleSet z μ ∧
      IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U → U = UStar) ∧
    vecRow UStar = Matrix.weightedMinNormSol (diagDistSq d)⁻¹
      (reducedConstraintMat g z) (reducedRhsVec n μ) := by
  intro lamStar UStar
  have hUStar : UStar = reducedNormalSol d z μ := by
    rw [reducedNormalSol_def, reducedNormalLam_def]
  have hRN_det : IsUnit (reducedNormalMat d z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_reducedNormalMat hd hz)
  have hkkt :
      reducedKKTBlockMat d z *ᵥ Sum.elim (vecRow UStar) lamStar =
        Sum.elim (0 : Fin g × Fin n → ℝ) (reducedRhsVec n μ) := by
    refine (reducedKKT_mulVec_iff hd hz μ (vecRow UStar) lamStar).mpr ⟨?_, ?_⟩
    · simp only [lamStar, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRN_det,
        Matrix.one_mulVec]
    · simp only [UStar, LinearEquiv.apply_symm_apply]
  refine ⟨?_, ?_, reducedKKT_primal_eq_weightedMinNormSol hd hz hkkt⟩
  · rw [hUStar]
    exact (isMinOn_quadObj_simplifiedFeasibleSet_iff_eq_reducedNormalSol hd hz hbal _).mpr rfl
  · intro U hU
    rw [hUStar]
    exact (isMinOn_quadObj_simplifiedFeasibleSet_iff_eq_reducedNormalSol hd hz hbal U).mp hU

/-- The full `(n + g) × (n + g)` normal matrix `normalMat d z` is always positive semidefinite. -/
theorem posSemidef_normalMat (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    (normalMat d z).PosSemidef := by
  have hinv : ((diagDistSq d)⁻¹).PosSemidef := by
    by_cases hdet : IsUnit (diagDistSq d).det
    · have hpos : ∀ i j, 0 < (d i j) ^ 2 := by
        intro i j
        have hdet_ne : (diagDistSq d).det ≠ 0 := hdet.ne_zero
        rw [diagDistSq_def, Matrix.det_diagonal] at hdet_ne
        have hne : (d i j) ^ 2 ≠ 0 := by
          intro h0
          exact hdet_ne (Finset.prod_eq_zero (Finset.mem_univ (i, j)) h0)
        exact lt_of_le_of_ne (sq_nonneg _) hne.symm
      exact (posDef_diagDistSq hpos).inv.posSemidef
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet]
      exact Matrix.PosSemidef.zero
  rw [normalMat_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hinv.mul_mul_conjTranspose_same (constraintMat g z)

/-- The redundant row-combination vector `redundantRowVec g z` lies in the kernel of
`normalMat d z`. -/
theorem normalMat_mulVec_redundantRowVec (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    normalMat d z *ᵥ redundantRowVec g z = 0 := by
  rw [normalMat_def, ← Matrix.mulVec_mulVec, transpose_constraintMat_mulVec_redundantRowVec,
    Matrix.mulVec_zero]

/-- Whenever `g ≠ 0`, the full `(n + g) × (n + g)` normal matrix `normalMat d z` is singular. -/
theorem not_isUnit_normalMat [NeZero g] (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    ¬ IsUnit (normalMat d z) := by
  intro hunit
  have hdet : IsUnit (normalMat d z).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hzero : redundantRowVec g z = 0 := by
    calc
      redundantRowVec g z
          = ((normalMat d z)⁻¹ * normalMat d z) *ᵥ redundantRowVec g z := by
              rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (normalMat d z)⁻¹ *ᵥ (normalMat d z *ᵥ redundantRowVec g z) := by
              rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [normalMat_mulVec_redundantRowVec, Matrix.mulVec_zero]
  exact redundantRowVec_ne_zero z hzero

end ReducedNormalSystem

/-! ### Block Decomposition of `H Q⁻¹ Hᵀ` -/

section BlockDecomposition

variable {g n : ℕ}

/-- Data-point diagonal block `D₁ = diag(∑_i (d_{ij}²)⁻¹)` of `H Q⁻¹ Hᵀ`. -/
noncomputable def pointDiagBlock (d : Matrix (Fin g) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j ↦ ∑ i : Fin g, ((d i j) ^ 2)⁻¹

lemma pointDiagBlock_def (d : Matrix (Fin g) (Fin n) ℝ) :
    pointDiagBlock d = Matrix.diagonal fun j ↦ ∑ i : Fin g, ((d i j) ^ 2)⁻¹ := by rfl

@[simp]
lemma pointDiagBlock_apply (d : Matrix (Fin g) (Fin n) ℝ) (j₁ j₂ : Fin n) :
    pointDiagBlock d j₁ j₂ = if j₁ = j₂ then ∑ i : Fin g, ((d i j₁) ^ 2)⁻¹ else 0 := by
  rw [pointDiagBlock_def, Matrix.diagonal_apply]

/-- Cluster diagonal block `D₂ = diag(∑_j z_j² (d_{ij}²)⁻¹)` of `H Q⁻¹ Hᵀ`. -/
noncomputable def clusterDiagBlock (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix (Fin g) (Fin g) ℝ :=
  Matrix.diagonal fun i ↦ ∑ j : Fin n, (z j) ^ 2 * ((d i j) ^ 2)⁻¹

lemma clusterDiagBlock_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    clusterDiagBlock d z = Matrix.diagonal fun i ↦ ∑ j : Fin n, (z j) ^ 2 * ((d i j) ^ 2)⁻¹ := by
  rfl

@[simp]
lemma clusterDiagBlock_apply (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (i₁ i₂ : Fin g) :
    clusterDiagBlock d z i₁ i₂ =
      if i₁ = i₂ then ∑ j : Fin n, (z j) ^ 2 * ((d i₁ j) ^ 2)⁻¹ else 0 := by
  rw [clusterDiagBlock_def, Matrix.diagonal_apply]

/-- Cross block `W_{ji} = z_j (d_{ij}²)⁻¹` coupling data points and clusters in `H Q⁻¹ Hᵀ`. -/
noncomputable def crossBlock (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix (Fin n) (Fin g) ℝ :=
  Matrix.of fun j i ↦ z j * ((d i j) ^ 2)⁻¹

lemma crossBlock_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    crossBlock d z = Matrix.of fun j i ↦ z j * ((d i j) ^ 2)⁻¹ := by rfl

@[simp]
lemma crossBlock_apply (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (j : Fin n) (i : Fin g) :
    crossBlock d z j i = z j * ((d i j) ^ 2)⁻¹ := by rfl

/-- Reduced cluster diagonal block obtained by restricting `clusterDiagBlock d z` to the first
`g - 1` clusters. -/
noncomputable def reducedClusterDiagBlock (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ :=
  Matrix.diagonal fun i ↦ ∑ j : Fin n, (z j) ^ 2 * ((d (Fin.castLE (Nat.sub_le g 1) i) j) ^ 2)⁻¹

lemma reducedClusterDiagBlock_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    reducedClusterDiagBlock d z =
      Matrix.diagonal fun i ↦
        ∑ j : Fin n, (z j) ^ 2 * ((d (Fin.castLE (Nat.sub_le g 1) i) j) ^ 2)⁻¹ := by rfl

@[simp]
lemma reducedClusterDiagBlock_apply (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ)
    (i₁ i₂ : Fin (g - 1)) :
    reducedClusterDiagBlock d z i₁ i₂ =
      if i₁ = i₂ then
        ∑ j : Fin n, (z j) ^ 2 * ((d (Fin.castLE (Nat.sub_le g 1) i₁) j) ^ 2)⁻¹
      else 0 := by
  rw [reducedClusterDiagBlock_def, Matrix.diagonal_apply]

/-- Reduced cross block obtained by restricting `crossBlock d z` to the first `g - 1` clusters. -/
noncomputable def reducedCrossBlock (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix (Fin n) (Fin (g - 1)) ℝ :=
  Matrix.of fun j i ↦ z j * ((d (Fin.castLE (Nat.sub_le g 1) i) j) ^ 2)⁻¹

lemma reducedCrossBlock_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    reducedCrossBlock d z =
      Matrix.of fun j i ↦ z j * ((d (Fin.castLE (Nat.sub_le g 1) i) j) ^ 2)⁻¹ := by rfl

@[simp]
lemma reducedCrossBlock_apply (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ)
    (j : Fin n) (i : Fin (g - 1)) :
    reducedCrossBlock d z j i = z j * ((d (Fin.castLE (Nat.sub_le g 1) i) j) ^ 2)⁻¹ := by rfl

/-- Explicit `2 × 2` block decomposition of `normalMat d z` into data-point diagonal, cross, and
cluster diagonal blocks. -/
theorem normalMat_eq_fromBlocks {d : Matrix (Fin g) (Fin n) ℝ} (z : Fin n → ℝ)
    (hd : ∀ i j, 0 < (d i j) ^ 2) :
    normalMat d z = Matrix.fromBlocks (pointDiagBlock d) (crossBlock d z)
      (crossBlock d z)ᵀ (clusterDiagBlock d z) := by
  rw [normalMat_def, diagDistSq_inv_eq hd, invDiagDistSq_def]
  ext r₁ r₂
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fintype.sum_prod_type]
  cases r₁ with
  | inl j₁ =>
    cases r₂ with
    | inl j₂ =>
      simp only [constraintMat_apply_inl, Matrix.fromBlocks_apply₁₁, pointDiagBlock_apply]
      by_cases h : j₁ = j₂
      · subst h
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j₁ = j
        · subst hj; simp [Ne.symm h]
        · simp [hj]
    | inr i₂ =>
      simp only [constraintMat_apply_inl, constraintMat_apply_inr, Matrix.fromBlocks_apply₁₂,
        crossBlock_apply]
      have h1 : ∀ i : Fin g,
          ∑ j : Fin n,
            (if j₁ = j then (1 : ℝ) else 0) * ((d i j) ^ 2)⁻¹ * (if i₂ = i then z j else 0) =
          ((d i j₁) ^ 2)⁻¹ * (if i₂ = i then z j₁ else 0) := fun i ↦ by simp
      simp_rw [h1]
      simp [mul_comm]
  | inr i₁ =>
    cases r₂ with
    | inl j₂ =>
      simp only [constraintMat_apply_inl, constraintMat_apply_inr, Matrix.fromBlocks_apply₂₁]
      have h1 : ∀ i : Fin g,
          ∑ j : Fin n,
            (if i₁ = i then z j else 0) * ((d i j) ^ 2)⁻¹ * (if j₂ = j then (1 : ℝ) else 0) =
          (if i₁ = i then z j₂ else 0) * ((d i j₂) ^ 2)⁻¹ := fun i ↦ by simp
      simp_rw [h1]
      simp
    | inr i₂ =>
      simp only [constraintMat_apply_inr, Matrix.fromBlocks_apply₂₂, clusterDiagBlock_apply]
      by_cases h : i₁ = i₂
      · subst h
        simp only [↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        ring
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hi : i₁ = i
        · subst hi; simp [Ne.symm h]
        · simp [hi]

/-- Explicit `2 × 2` block decomposition of `reducedNormalMat d z`. -/
theorem reducedNormalMat_eq_fromBlocks {d : Matrix (Fin g) (Fin n) ℝ} (z : Fin n → ℝ)
    (hd : ∀ i j, 0 < (d i j) ^ 2) :
    reducedNormalMat d z = Matrix.fromBlocks (pointDiagBlock d) (reducedCrossBlock d z)
      (reducedCrossBlock d z)ᵀ (reducedClusterDiagBlock d z) := by
  have hsub :
      reducedNormalMat d z =
        (normalMat d z).submatrix (Sum.map id (Fin.castLE (Nat.sub_le g 1)))
          (Sum.map id (Fin.castLE (Nat.sub_le g 1))) := by
    ext r₁ r₂
    simp only [reducedNormalMat_def, normalMat_def, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    cases r₁ <;> cases r₂ <;> simp
  rw [hsub, normalMat_eq_fromBlocks z hd]
  ext (j₁ | i₁) (j₂ | i₂) <;>
    simp [(Fin.castLE_injective (Nat.sub_le g 1)).eq_iff]

/-- Whenever `g ≠ 0` and all squared distances are positive, the data-point diagonal block
`pointDiagBlock d` is positive definite. -/
theorem posDef_pointDiagBlock [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) :
    (pointDiagBlock d).PosDef := by
  rw [pointDiagBlock_def, Matrix.posDef_diagonal_iff]
  intro j
  exact Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hd i j)) Finset.univ_nonempty

/-- Explicit diagonal inverse of `pointDiagBlock d` when `g ≠ 0` and `d_{ij}² > 0`. -/
theorem pointDiagBlock_inv_eq [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) :
    (pointDiagBlock d)⁻¹ = Matrix.diagonal fun j ↦ (∑ i : Fin g, ((d i j) ^ 2)⁻¹)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [pointDiagBlock_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  have hpos : 0 < ∑ i : Fin g, ((d i j) ^ 2)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hd i j)) Finset.univ_nonempty
  exact mul_inv_cancel₀ (ne_of_gt hpos)

end BlockDecomposition

/-! ### `(g - 1) × (g - 1)` Schur-Complement Reduced System -/

section SchurComplementSystem

variable {g n : ℕ}

/-- Cluster-only `(g - 1) × (g - 1)` Schur complement of `pointDiagBlock d` in
`reducedNormalMat d z`. -/
noncomputable def clusterSchurMat (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    Matrix (Fin (g - 1)) (Fin (g - 1)) ℝ :=
  reducedClusterDiagBlock d z -
    (reducedCrossBlock d z)ᵀ * (pointDiagBlock d)⁻¹ * reducedCrossBlock d z

lemma clusterSchurMat_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) :
    clusterSchurMat d z =
      reducedClusterDiagBlock d z -
        (reducedCrossBlock d z)ᵀ * (pointDiagBlock d)⁻¹ * reducedCrossBlock d z := by rfl

/-- Right-hand side of the `(g - 1) × (g - 1)` Schur-complement system. -/
noncomputable def clusterSchurRhs (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ)
    (μ : Fin g → ℝ) : Fin (g - 1) → ℝ :=
  (-2 : ℝ) • (fun i : Fin (g - 1) ↦ μ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le g 1)⟩) +
    (2 : ℝ) • ((reducedCrossBlock d z)ᵀ *ᵥ ((pointDiagBlock d)⁻¹ *ᵥ (fun _ : Fin n ↦ (1 : ℝ))))

lemma clusterSchurRhs_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    clusterSchurRhs d z μ =
      (-2 : ℝ) • (fun i : Fin (g - 1) ↦ μ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le g 1)⟩) +
        (2 : ℝ) •
          ((reducedCrossBlock d z)ᵀ *ᵥ ((pointDiagBlock d)⁻¹ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)))) := by
  rfl

/-- Whenever `g ≠ 0`, `d_{ij}² > 0`, and some weight `z j₀` is nonzero, the `(g - 1) × (g - 1)`
Schur complement `clusterSchurMat d z` is symmetric positive definite. -/
theorem posDef_clusterSchurMat [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    (clusterSchurMat d z).PosDef := by
  have hD1 : (pointDiagBlock d).PosDef := posDef_pointDiagBlock hd
  have hD1_det : IsUnit (pointDiagBlock d).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hD1.isUnit
  have hD1_inv_symm : ((pointDiagBlock d)⁻¹)ᵀ = (pointDiagBlock d)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD1.inv.isHermitian.eq
  have hHerm : (clusterSchurMat d z).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, clusterSchurMat_def,
      Matrix.transpose_sub, reducedClusterDiagBlock_def, Matrix.diagonal_transpose,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD1_inv_symm,
      Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun y hy ↦ ?_⟩
  let x : Fin n → ℝ := -((pointDiagBlock d)⁻¹ *ᵥ (reducedCrossBlock d z *ᵥ y))
  have hxy_ne : Sum.elim x y ≠ 0 := by
    intro h0
    apply hy
    funext i
    simpa using congr_fun h0 (Sum.inr i)
  have hpos :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_reducedNormalMat hd hz)).2 hxy_ne
  have hfirst : pointDiagBlock d *ᵥ x + reducedCrossBlock d z *ᵥ y = 0 := by
    simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hD1_det, Matrix.one_mul, neg_add_cancel]
  have hsecond :
      (reducedCrossBlock d z)ᵀ *ᵥ x + reducedClusterDiagBlock d z *ᵥ y =
        clusterSchurMat d z *ᵥ y := by
    rw [clusterSchurMat_def, Matrix.sub_mulVec]
    simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  have hquad :
      star (Sum.elim x y) ⬝ᵥ (reducedNormalMat d z *ᵥ Sum.elim x y) =
        star y ⬝ᵥ (clusterSchurMat d z *ᵥ y) := by
    rw [reducedNormalMat_eq_fromBlocks z hd, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hfirst, hsecond]
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rwa [hquad] at hpos

/-- Whenever `g ≠ 0`, `d_{ij}² > 0`, and some weight `z j₀` is nonzero, `clusterSchurMat d z` is
invertible. -/
theorem isUnit_clusterSchurMat [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) :
    IsUnit (clusterSchurMat d z) :=
  (posDef_clusterSchurMat hd hz).isUnit

/-- Cluster multipliers `β* ∈ ℝ^{g - 1}` solved from the `(g - 1) × (g - 1)` Schur complement. -/
noncomputable def schurBeta (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    Fin (g - 1) → ℝ :=
  (clusterSchurMat d z)⁻¹ *ᵥ clusterSchurRhs d z μ

lemma schurBeta_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    schurBeta d z μ = (clusterSchurMat d z)⁻¹ *ᵥ clusterSchurRhs d z μ := by rfl

/-- Data-point multipliers `α* ∈ ℝ^n` recovered diagonally from `schurBeta`. -/
noncomputable def schurAlpha (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    Fin n → ℝ :=
  (pointDiagBlock d)⁻¹ *ᵥ
    ((-2 : ℝ) • (fun _ : Fin n ↦ (1 : ℝ)) - reducedCrossBlock d z *ᵥ schurBeta d z μ)

lemma schurAlpha_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    schurAlpha d z μ =
      (pointDiagBlock d)⁻¹ *ᵥ
        ((-2 : ℝ) • (fun _ : Fin n ↦ (1 : ℝ)) - reducedCrossBlock d z *ᵥ schurBeta d z μ) := by
  rfl

/-- Closed-form membership matrix computed via the `(g - 1) × (g - 1)` Schur-complement solver. -/
noncomputable def schurSimplifiedSol (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ)
    (μ : Fin g → ℝ) : Matrix (Fin g) (Fin n) ℝ :=
  vecRow.symm ((-(1 / 2 : ℝ)) •
    ((diagDistSq d)⁻¹ *ᵥ
      ((reducedConstraintMat g z)ᵀ *ᵥ Sum.elim (schurAlpha d z μ) (schurBeta d z μ))))

lemma schurSimplifiedSol_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    schurSimplifiedSol d z μ =
      vecRow.symm ((-(1 / 2 : ℝ)) •
        ((diagDistSq d)⁻¹ *ᵥ
          ((reducedConstraintMat g z)ᵀ *ᵥ Sum.elim (schurAlpha d z μ) (schurBeta d z μ)))) := by
  rfl

/-- The Schur-complement multipliers `(schurAlpha, schurBeta)` satisfy the full-rank reduced
normal equation `reducedNormalMat d z *ᵥ Sum.elim α β = (-2) • reducedRhsVec n μ`. -/
theorem reducedNormalMat_mulVec_schur [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) (μ : Fin g → ℝ) :
    reducedNormalMat d z *ᵥ Sum.elim (schurAlpha d z μ) (schurBeta d z μ) =
      (-2 : ℝ) • reducedRhsVec n μ := by
  have hD1_det : IsUnit (pointDiagBlock d).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_pointDiagBlock hd).isUnit
  have hS_det : IsUnit (clusterSchurMat d z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_clusterSchurMat hd hz)
  rw [reducedNormalMat_eq_fromBlocks z hd, Matrix.fromBlocks_mulVec]
  have h1 :
      pointDiagBlock d *ᵥ schurAlpha d z μ + reducedCrossBlock d z *ᵥ schurBeta d z μ =
        (-2 : ℝ) • (fun _ : Fin n ↦ (1 : ℝ)) := by
    rw [schurAlpha_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD1_det, Matrix.one_mulVec,
      sub_add_cancel]
  have h2 :
      (reducedCrossBlock d z)ᵀ *ᵥ schurAlpha d z μ +
          reducedClusterDiagBlock d z *ᵥ schurBeta d z μ =
        (-2 : ℝ) • (fun i : Fin (g - 1) ↦ μ (Fin.castLE (Nat.sub_le g 1) i)) := by
    have hbeta : clusterSchurMat d z *ᵥ schurBeta d z μ = clusterSchurRhs d z μ := by
      rw [schurBeta_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mulVec]
    have hrewrite :
        (reducedCrossBlock d z)ᵀ *ᵥ schurAlpha d z μ +
            reducedClusterDiagBlock d z *ᵥ schurBeta d z μ =
          (-2 : ℝ) • ((reducedCrossBlock d z)ᵀ *ᵥ
              ((pointDiagBlock d)⁻¹ *ᵥ (fun _ : Fin n ↦ (1 : ℝ)))) +
            clusterSchurMat d z *ᵥ schurBeta d z μ := by
      rw [schurAlpha_def, clusterSchurMat_def, Matrix.mulVec_sub, Matrix.mulVec_sub,
        Matrix.sub_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    rw [hrewrite, hbeta, clusterSchurRhs_def]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.castLE]
    ring
  ext r
  cases r with
  | inl j =>
    have hj := congr_fun h1 j
    simpa [reducedRhsVec_inl] using hj
  | inr i =>
    have hi := congr_fun h2 i
    simpa [reducedRhsVec_inr] using hi

/-- The Schur-complement multipliers equal `reducedNormalLam d z μ`. -/
theorem schur_multipliers_eq_reducedNormalLam [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ}
    {z : Fin n → ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) (μ : Fin g → ℝ) :
    Sum.elim (schurAlpha d z μ) (schurBeta d z μ) = reducedNormalLam d z μ := by
  have hRN_det : IsUnit (reducedNormalMat d z).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_reducedNormalMat hd hz)
  rw [reducedNormalLam_def, ← reducedNormalMat_mulVec_schur hd hz μ, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hRN_det, Matrix.one_mulVec]

/-- The Schur-complement solution coincides with `reducedNormalSol d z μ`. -/
theorem schurSimplifiedSol_eq_reducedNormalSol [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ}
    {z : Fin n → ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) (μ : Fin g → ℝ) :
    schurSimplifiedSol d z μ = reducedNormalSol d z μ := by
  rw [schurSimplifiedSol_def, reducedNormalSol_def, schur_multipliers_eq_reducedNormalLam hd hz μ]

/-- Characterization of global optimality for the simplified quadratic membership subproblem via
the `(g - 1) × (g - 1)` Schur-complement solver `schurSimplifiedSol`. -/
theorem isMinOn_quadObj_simplifiedFeasibleSet_iff_eq_schurSimplifiedSol [NeZero g]
    {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hd : ∀ i j, 0 < (d i j) ^ 2) (hz : ∃ j₀ : Fin n, z j₀ ≠ 0)
    (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) (U : Matrix (Fin g) (Fin n) ℝ) :
    (U ∈ simplifiedFeasibleSet z μ ∧ IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U) ↔
      U = schurSimplifiedSol d z μ := by
  rw [isMinOn_quadObj_simplifiedFeasibleSet_iff_eq_reducedNormalSol hd hz hbal U,
    schurSimplifiedSol_eq_reducedNormalSol hd hz μ]

/-- Under `g ≠ 0`, `d_{ij}² > 0`, a nonzero weight `z j₀`, and total capacity balance
`∑ i, μ i = ∑ j, z j`, `schurSimplifiedSol d z μ` is the unique global minimizer of `quadObj d` on
`simplifiedFeasibleSet z μ`. -/
theorem schurSimplifiedSol_isUniqueMin [NeZero g] {d : Matrix (Fin g) (Fin n) ℝ}
    {z : Fin n → ℝ} {μ : Fin g → ℝ} (hd : ∀ i j, 0 < (d i j) ^ 2)
    (hz : ∃ j₀ : Fin n, z j₀ ≠ 0) (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    (schurSimplifiedSol d z μ ∈ simplifiedFeasibleSet z μ ∧
      IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) (schurSimplifiedSol d z μ)) ∧
    ∀ U, (U ∈ simplifiedFeasibleSet z μ ∧
      IsMinOn (quadObj d) (simplifiedFeasibleSet z μ) U) ↔ U = schurSimplifiedSol d z μ :=
  ⟨(isMinOn_quadObj_simplifiedFeasibleSet_iff_eq_schurSimplifiedSol hd hz hbal _).mpr rfl,
    isMinOn_quadObj_simplifiedFeasibleSet_iff_eq_schurSimplifiedSol hd hz hbal⟩

end SchurComplementSystem

end Papers.arxiv_2411_07257
