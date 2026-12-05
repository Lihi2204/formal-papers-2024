module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelei Lin, Jiamei Dong, Sean Hon, "A
   single-sided all-at-once preconditioning for linear system from a non-local evolutionary
   equation with weakly singular kernels", arXiv:2404.13974 (v1),
   https://arxiv.org/abs/2404.13974. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13974.ResidualBound
public import Papers.arxiv_2404_13974.SpatialSpectral

/-!
# Fast DST-I Eigenvalue Computation and Block-Diagonal ILTT Implementation

This module formalizes the fast discrete-sine-transform (DST-I) eigenvalue recovery formula from
Section 3 and the fast matrix-vector product algorithm for $\mathbf{P}^{-1} \mathbf{A} \mathbf{v}$
from Section 4 of Xuelei Lin, Jiamei Dong, and Sean Hon, *A single-sided all-at-once preconditioning
for linear system from a non-local evolutionary equation with weakly singular kernels*,
`arXiv:2404.13974v1`, under standard Lean axioms.

## Main declarations

- **DST-I eigenvalue extraction (Section 3)**:
  `Papers.arxiv_2404_13974.sineTransform_mulVec_single_zero_pos`,
  `Papers.arxiv_2404_13974.tauEigenvalues_eq_diag_inv_mulVec_sineTransform`.
- **Fast DST-I / ILTT implementation (Section 4)**:
  `Papers.arxiv_2404_13974.tildeLambdaMatrix_eq_diagonal`,
  `Papers.arxiv_2404_13974.tildeEigenvalue_pos`,
  `Papers.arxiv_2404_13974.posDef_tildeLambdaMatrix`,
  `Papers.arxiv_2404_13974.tauSpatialMatrix_eq_sine_tildeLambda_sine`,
  `Papers.arxiv_2404_13974.one_kronecker_temporal_add_tildeLambda_eq_reindex_blockDiagonal`,
  `Papers.arxiv_2404_13974.shiftedTemporalBlock_isLowerTriangular`,
  `Papers.arxiv_2404_13974.isUnit_shiftedTemporalBlock`,
  `Papers.arxiv_2404_13974.tauPreconditioner_inv_eq_sine_kronecker`,
  `Papers.arxiv_2404_13974.tauPreconditioner_inv_mulVec_eq_fast_steps`,
  `Papers.arxiv_2404_13974.singleSidedMatrix_mulVec_eq_fast_steps`.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2404.13974v1`):
  - Section 3 (lines 262–265): `sineTransform_mulVec_single_zero_pos`,
    `tauEigenvalues_eq_diag_inv_mulVec_sineTransform`.
  - Section 4 (`\label{implementsection}`, lines 684–740): `tildeLambdaMatrix_eq_diagonal`,
    `tildeEigenvalue_pos`, `posDef_tildeLambdaMatrix`, `tauSpatialMatrix_eq_sine_tildeLambda_sine`,
    `one_kronecker_temporal_add_tildeLambda_eq_reindex_blockDiagonal`,
    `shiftedTemporalBlock_isLowerTriangular`, `isUnit_shiftedTemporalBlock`,
    `tauPreconditioner_inv_eq_sine_kronecker`, `tauPreconditioner_inv_mulVec_eq_fast_steps`,
    `singleSidedMatrix_mulVec_eq_fast_steps`.
- Formalization notes: None.
-/

public section

open scoped Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2404_13974

/-! ### 1. Fast Computation of 1D $\tau$-Eigenvalues via DST-I on $e_{m,1}$ -/

section EigenvalueExtraction

/-- Every entry of $\mathbf{S}_m \mathbf{e}_{m,1}$ is strictly positive for $m \ge 1$. -/
theorem sineTransform_mulVec_single_zero_pos (m : ℕ) [NeZero m] (i : Fin m) :
    0 < (Matrix.sineTransform m *ᵥ Pi.single (0 : Fin m) (1 : ℝ)) i := by
  have hi_lt : (i.1 + 1 : ℝ) < (m + 1 : ℝ) := by exact_mod_cast Nat.succ_lt_succ i.isLt
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin m)]
  · simp only [Pi.single_eq_same, mul_one, Matrix.sineTransform_apply]
    refine mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · have := Real.pi_pos; positivity
    · simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one, mul_div_assoc]
      exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one (by positivity)).mpr hi_lt)
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim

/-- Fast DST-I computation of $\tau$-eigenvalues:
$\mathbf{q} = \mathrm{diag}(\mathbf{S}_m \mathbf{e}_{m,1})^{-1}
[\mathbf{S}_m \tau(\mathbf{T}_m) \mathbf{e}_{m,1}]$ for $m \ge 1$. -/
theorem tauEigenvalues_eq_diag_inv_mulVec_sineTransform (m : ℕ) [NeZero m] (w : ℕ → ℝ) :
    Matrix.tauEigenvalues m w =
      (Matrix.diagonal (Matrix.sineTransform m *ᵥ Pi.single (0 : Fin m) (1 : ℝ)))⁻¹ *ᵥ
        (Matrix.sineTransform m *ᵥ
          (Matrix.tauMatrix m w *ᵥ Pi.single (0 : Fin m) (1 : ℝ))) := by
  let e0 : Fin m → ℝ := Pi.single (0 : Fin m) (1 : ℝ)
  let s0 : Fin m → ℝ := Matrix.sineTransform m *ᵥ e0
  have hcomm : Matrix.sineTransform m * Matrix.tauMatrix m w =
      Matrix.diagonal (Matrix.tauEigenvalues m w) * Matrix.sineTransform m := by
    have htr := congrArg Matrix.transpose (Matrix.tauMatrix_mul_sineTransform m w)
    have hdiag_t : (Matrix.diagonal (Matrix.tauEigenvalues m w))ᵀ =
        Matrix.diagonal (Matrix.tauEigenvalues m w) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (Ne.symm hab)]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, (Matrix.isSymm_sineTransform m).eq,
      (Matrix.isSymm_tauMatrix m w).eq, hdiag_t] at htr
    exact htr
  have hmul : Matrix.sineTransform m *ᵥ (Matrix.tauMatrix m w *ᵥ e0) =
      Matrix.diagonal s0 *ᵥ Matrix.tauEigenvalues m w := by
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
    ext i; dsimp [s0]; rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, mul_comm]
  have hs0_ne : ∀ i : Fin m, s0 i ≠ 0 := fun i ↦ (sineTransform_mulVec_single_zero_pos m i).ne'
  have hdiag_det : IsUnit (Matrix.diagonal s0).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs0_ne i
  calc Matrix.tauEigenvalues m w
      = 1 *ᵥ Matrix.tauEigenvalues m w := (Matrix.one_mulVec _).symm
    _ = ((Matrix.diagonal s0)⁻¹ * Matrix.diagonal s0) *ᵥ Matrix.tauEigenvalues m w := by
          rw [Matrix.nonsing_inv_mul (Matrix.diagonal s0) hdiag_det]
    _ = (Matrix.diagonal s0)⁻¹ *ᵥ (Matrix.diagonal s0 *ᵥ Matrix.tauEigenvalues m w) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = (Matrix.diagonal s0)⁻¹ *ᵥ (Matrix.sineTransform m *ᵥ (Matrix.tauMatrix m w *ᵥ e0)) := by
          rw [hmul]

end EigenvalueExtraction

/-! ### 2. Fast DST-I and Block-Diagonal ILTT Implementation Identities -/

section FastImplementation

/-- Matrix diagonal representation $\tilde{\mathbf{\Lambda}} = \mathrm{diag}(\tilde{\lambda}_x)$. -/
theorem tildeLambdaMatrix_eq_diagonal {d : ℕ} (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (m : Fin d → ℕ) :
    tildeLambdaMatrix c a_lo a_hi β w m =
      Matrix.diagonal (tildeEigenvalue c a_lo a_hi β w m) := by
  ext x y
  rw [tildeLambdaMatrix_def, tauLambdaMatrix_def, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.diagonal_apply, tildeEigenvalue_def, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hxy h).elim, Finset.sum_eq_zero fun i _ ↦ by
      rw [kroneckerInsert_diagonal, Matrix.diagonal_apply_ne _ hxy], mul_zero]

/-- Strict positivity $\tilde{\lambda}_x > 0$ of every diagonal entry of $\tilde{\mathbf{\Lambda}}$
under `[NeZero d]`, $c_i > 0$, $a_{\mathrm{lo}, i} < a_{\mathrm{hi}, i}$, and
`IsSpatialSchemeWeights`. -/
theorem tildeEigenvalue_pos {d : ℕ} [NeZero d] {c a_lo a_hi β : Fin d → ℝ}
    {w : Fin d → ℕ → ℝ} (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) (x : GridIndex m) :
    0 < tildeEigenvalue c a_lo a_hi β w m x := by
  rw [tildeEigenvalue_def]
  refine mul_pos (by positivity) (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
  rw [tauDirEigenvalue_apply]
  exact mul_pos (spatialScale_pos (hc i) (ha i) (m i))
    ((Matrix.posDef_tauMatrix_iff (m i) (w i)).mp
      (posDef_tauMatrix (hw i) (m i)) (x i))

/-- Positive definiteness $\tilde{\mathbf{\Lambda}} \succ \mathbf{O}$ of `tildeLambdaMatrix`. -/
theorem posDef_tildeLambdaMatrix {d : ℕ} [NeZero d] {c a_lo a_hi β : Fin d → ℝ}
    {w : Fin d → ℕ → ℝ} (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    (tildeLambdaMatrix c a_lo a_hi β w m).PosDef := by
  rw [tildeLambdaMatrix_eq_diagonal]
  exact Matrix.posDef_diagonal_iff.mpr fun x ↦ tildeEigenvalue_pos hw hc ha m x

/-- Multidimensional discrete sine diagonalization $\mathbf{B}_\tau = \mathbf{S}
\tilde{\mathbf{\Lambda}} \mathbf{S}$. -/
theorem tauSpatialMatrix_eq_sine_tildeLambda_sine {d : ℕ} (c a_lo a_hi β : Fin d → ℝ)
    (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    tauSpatialMatrix c a_lo a_hi β w m =
      multiSineTransform m * tildeLambdaMatrix c a_lo a_hi β w m * multiSineTransform m := by
  rw [tauSpatialMatrix_def, tauSpatialMatrixEta_def, tildeLambdaMatrix_def, tauLambdaMatrix_def,
    Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multiSineTransform_def, multiKronecker_mul_kroneckerInsert_mul i _ _ _
    (fun j _ ↦ Matrix.sineTransform_mul_self (m j))]
  have hdiag_smul : Matrix.diagonal (tauDirEigenvalue (c i) (a_lo i) (a_hi i) (β i) (w i) (m i)) =
      spatialScale (c i) (a_lo i) (a_hi i) (β i) (m i) •
        Matrix.diagonal (Matrix.tauEigenvalues (m i) (w i)) := by
    ext p q; by_cases hpq : p = q <;> simp [hpq]
  rw [hdiag_smul, Matrix.mul_smul, Matrix.smul_mul, kroneckerInsert_smul,
    ← Matrix.tauMatrix_eq_sineTransform_mul_diagonal]

/-- Reindexed block-diagonal identity $\mathbf{I}_J \otimes \mathbf{T} + \tilde{\mathbf{\Lambda}}
\otimes \mathbf{I}_N = \mathrm{reindex}(\mathrm{prodComm})
(\mathrm{blockDiagonal}(\tilde{\mathbf{T}}))$. -/
theorem one_kronecker_temporal_add_tildeLambda_eq_reindex_blockDiagonal {d : ℕ} (α T : ℝ) (N : ℕ)
    (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) :
    (1 : Matrix (GridIndex m) (GridIndex m) ℝ) ⊗ₖ temporalToeplitz α T N +
        tildeLambdaMatrix c a_lo a_hi β w m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ) =
      Matrix.reindex (Equiv.prodComm (Fin N) (GridIndex m))
        (Equiv.prodComm (Fin N) (GridIndex m))
        (Matrix.blockDiagonal (shiftedTemporalBlock α T N c a_lo a_hi β w m)) := by
  ext ⟨x, p⟩ ⟨y, q⟩
  rw [tildeLambdaMatrix_eq_diagonal, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.kroneckerMap_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Equiv.prodComm_apply, Matrix.blockDiagonal_apply',
    shiftedTemporalBlock_def]
  by_cases hxy : x = y
  · subst hxy; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  · simp [Matrix.one_apply_ne hxy, hxy]

/-- Every shifted temporal block $\tilde{\mathbf{T}}_x = \mathbf{T} + \tilde{\lambda}_x
\mathbf{I}_N$ is lower triangular. -/
theorem shiftedTemporalBlock_isLowerTriangular {d : ℕ} (α T : ℝ) (N : ℕ)
    (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ) (m : Fin d → ℕ) (x : GridIndex m) :
    (shiftedTemporalBlock α T N c a_lo a_hi β w m x).IsLowerTriangular := fun i j hij ↦ by
  rw [shiftedTemporalBlock_def, Matrix.add_apply, Matrix.smul_apply,
    temporalToeplitz_isLowerTriangular α T N hij,
    Matrix.one_apply_ne (show i < j from hij).ne, smul_zero, add_zero]

/-- Nonsingularity (`IsUnit`) of every shifted temporal block $\tilde{\mathbf{T}}_x = \mathbf{T} +
\tilde{\lambda}_x \mathbf{I}_N$. -/
theorem isUnit_shiftedTemporalBlock {d : ℕ} [NeZero d] {α T : ℝ} {N : ℕ}
    (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) (x : GridIndex m) :
    IsUnit (shiftedTemporalBlock α T N c a_lo a_hi β w m x) := by
  have hlam : 0 < tildeEigenvalue c a_lo a_hi β w m x :=
    tildeEigenvalue_pos hw hc ha m x
  refine Matrix.posDef_add_transpose_isUnit ?_
  rw [shiftedTemporalBlock_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    show (temporalToeplitz α T N +
        tildeEigenvalue c a_lo a_hi β w m x • (1 : Matrix (Fin N) (Fin N) ℝ)) +
      ((temporalToeplitz α T N)ᵀ +
        tildeEigenvalue c a_lo a_hi β w m x • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      (temporalToeplitz α T N + (temporalToeplitz α T N)ᵀ) +
        (2 * tildeEigenvalue c a_lo a_hi β w m x) • (1 : Matrix (Fin N) (Fin N) ℝ) by
      rw [two_mul, add_smul]; abel_nf]
  exact (temporalToeplitz_posDef_add_transpose hα hT hN).2.add
    (Matrix.PosDef.one.smul (by positivity))

private lemma one_kronecker_temporal_add_tildeLambda_mul_block_inv
    {d : ℕ} [NeZero d] {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    ((1 : Matrix (GridIndex m) (GridIndex m) ℝ) ⊗ₖ temporalToeplitz α T N +
        tildeLambdaMatrix c a_lo a_hi β w m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
      Matrix.reindex (Equiv.prodComm (Fin N) (GridIndex m))
        (Equiv.prodComm (Fin N) (GridIndex m))
        (Matrix.blockDiagonal fun x ↦ (shiftedTemporalBlock α T N c a_lo a_hi β w m x)⁻¹) = 1 := by
  rw [one_kronecker_temporal_add_tildeLambda_eq_reindex_blockDiagonal, Matrix.reindex_apply,
    Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm (Fin N) (GridIndex m)).symm,
    ← Matrix.blockDiagonal_mul]
  have hblk : (fun x ↦ shiftedTemporalBlock α T N c a_lo a_hi β w m x *
      (shiftedTemporalBlock α T N c a_lo a_hi β w m x)⁻¹) = 1 := funext fun x ↦
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_shiftedTemporalBlock hα hT hN hw hc ha m x))
  rw [hblk, Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

private lemma one_kronecker_temporal_add_tildeLambda_inv_eq_reindex_blockDiagonal
    {d : ℕ} [NeZero d] {α T : ℝ} {N : ℕ} (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    (c a_lo a_hi β : Fin d → ℝ) (w : Fin d → ℕ → ℝ)
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    ((1 : Matrix (GridIndex m) (GridIndex m) ℝ) ⊗ₖ temporalToeplitz α T N +
      tildeLambdaMatrix c a_lo a_hi β w m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      Matrix.reindex (Equiv.prodComm (Fin N) (GridIndex m))
        (Equiv.prodComm (Fin N) (GridIndex m))
        (Matrix.blockDiagonal fun x ↦ (shiftedTemporalBlock α T N c a_lo a_hi β w m x)⁻¹) :=
  Matrix.inv_eq_right_inv
    (one_kronecker_temporal_add_tildeLambda_mul_block_inv
      hα hT hN c a_lo a_hi β w hw hc ha m)

/-- Explicit sine-transform Kronecker factorization of the inverse preconditioner:
$\mathbf{P}^{-1} = (\mathbf{S} \otimes \mathbf{I}_N) (\mathbf{I}_J \otimes \mathbf{T} +
\tilde{\mathbf{\Lambda}} \otimes \mathbf{I}_N)^{-1} (\mathbf{S} \otimes \mathbf{I}_N)$. -/
theorem tauPreconditioner_inv_eq_sine_kronecker {d : ℕ} [NeZero d] {α T : ℝ} {N : ℕ}
    (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ) :
    (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹ =
      (multiSineTransform m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *
        ((1 : Matrix (GridIndex m) (GridIndex m) ℝ) ⊗ₖ temporalToeplitz α T N +
          tildeLambdaMatrix c a_lo a_hi β w m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *
        (multiSineTransform m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  let Q := multiSineTransform m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)
  let D_T := (1 : Matrix (GridIndex m) (GridIndex m) ℝ) ⊗ₖ temporalToeplitz α T N +
    tildeLambdaMatrix c a_lo a_hi β w m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)
  have hQQ : Q * Q = 1 := by
    simp only [Q, ← Matrix.mul_kronecker_mul, multiSineTransform_mul_self, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hP_eq : tauPreconditioner α T N c a_lo a_hi β w m = Q * D_T * Q := by
    rw [tauPreconditioner_def, tauPreconditionerEta_def, ← tauSpatialMatrix_def,
      tauSpatialMatrix_eq_sine_tildeLambda_sine]
    simp only [Q, D_T, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      multiSineTransform_mul_self, Matrix.mul_one, Matrix.one_mul]
  have hDT : D_T * D_T⁻¹ = 1 := by
    rw [show D_T⁻¹ = _ from one_kronecker_temporal_add_tildeLambda_inv_eq_reindex_blockDiagonal
      hα hT hN c a_lo a_hi β w hw hc ha m]
    exact one_kronecker_temporal_add_tildeLambda_mul_block_inv
      hα hT hN c a_lo a_hi β w hw hc ha m
  refine Matrix.inv_eq_right_inv ?_
  calc tauPreconditioner α T N c a_lo a_hi β w m * (Q * D_T⁻¹ * Q)
      = Q * D_T * (Q * Q) * D_T⁻¹ * Q := by rw [hP_eq]; simp only [Matrix.mul_assoc]
    _ = Q * (D_T * D_T⁻¹) * Q := by rw [hQQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hDT, Matrix.mul_one, hQQ]

/-- Fast three-substep evaluation of $\mathbf{P}^{-1} \dot{\mathbf{v}}$ via multidimensional DST-I
and decoupled block-diagonal lower-triangular Toeplitz solves $\tilde{\mathbf{T}}_x^{-1}$. -/
theorem tauPreconditioner_inv_mulVec_eq_fast_steps {d : ℕ} [NeZero d] {α T : ℝ} {N : ℕ}
    (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ)
    (dotV : GridIndex m × Fin N → ℝ) :
    let ddotV : GridIndex m × Fin N → ℝ :=
      (multiSineTransform m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ dotV
    let dddotV : GridIndex m × Fin N → ℝ := fun xp ↦
      ((shiftedTemporalBlock α T N c a_lo a_hi β w m xp.1)⁻¹ *ᵥ fun q ↦ ddotV (xp.1, q)) xp.2
    let hatV : GridIndex m × Fin N → ℝ :=
      (multiSineTransform m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ dddotV
    (tauPreconditioner α T N c a_lo a_hi β w m)⁻¹ *ᵥ dotV = hatV := by
  intro ddotV dddotV hatV
  rw [tauPreconditioner_inv_eq_sine_kronecker hα hT hN hw hc ha m,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1; ext ⟨x, p⟩
  rw [one_kronecker_temporal_add_tildeLambda_inv_eq_reindex_blockDiagonal
    hα hT hN c a_lo a_hi β w hw hc ha m, Matrix.mulVec, dotProduct]
  change (∑ yq : GridIndex m × Fin N,
    Matrix.blockDiagonal (fun z ↦ (shiftedTemporalBlock α T N c a_lo a_hi β w m z)⁻¹)
      (p, x) (yq.2, yq.1) * ddotV yq) =
    ∑ q : Fin N, (shiftedTemporalBlock α T N c a_lo a_hi β w m x)⁻¹ p q * ddotV (x, q)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · exact Finset.sum_congr rfl fun q _ ↦ by rw [Matrix.blockDiagonal_apply_eq]
  · intro y _ hyx
    exact Finset.sum_eq_zero fun q _ ↦ by
      rw [Matrix.blockDiagonal_apply_ne _ _ _ hyx.symm, zero_mul]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- Complete four-step fast matrix-vector product algorithm for $\mathbf{P}^{-1} \mathbf{A}
\mathbf{v}$. -/
theorem singleSidedMatrix_mulVec_eq_fast_steps {d : ℕ} [NeZero d] {α T : ℝ} {N : ℕ}
    (hα : α ∈ Set.Ioo 0 1) (hT : 0 < T) (hN : 0 < N)
    {c a_lo a_hi β : Fin d → ℝ} {w : Fin d → ℕ → ℝ}
    (hw : ∀ i, IsSpatialSchemeWeights (β i) (w i))
    (hc : ∀ i, 0 < c i) (ha : ∀ i, a_lo i < a_hi i) (m : Fin d → ℕ)
    (v : GridIndex m × Fin N → ℝ) :
    let dotV : GridIndex m × Fin N → ℝ := allAtOnceMatrix α T N c a_lo a_hi β w m *ᵥ v
    let ddotV : GridIndex m × Fin N → ℝ :=
      (multiSineTransform m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ dotV
    let dddotV : GridIndex m × Fin N → ℝ := fun xp ↦
      ((shiftedTemporalBlock α T N c a_lo a_hi β w m xp.1)⁻¹ *ᵥ fun q ↦ ddotV (xp.1, q)) xp.2
    let hatV : GridIndex m × Fin N → ℝ :=
      (multiSineTransform m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ dddotV
    singleSidedMatrix α T N c a_lo a_hi β w m *ᵥ v = hatV := by
  intro dotV ddotV dddotV hatV
  rw [singleSidedMatrix_def, ← Matrix.mulVec_mulVec]
  exact tauPreconditioner_inv_mulVec_eq_fast_steps hα hT hN hw hc ha m dotV

end FastImplementation

end Papers.arxiv_2404_13974
