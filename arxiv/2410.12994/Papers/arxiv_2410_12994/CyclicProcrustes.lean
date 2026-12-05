module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Grey, Nicholas Fisher, Andrew
   Glaws, "Explainable Binary Classification of Separable Shape Ensembles", arXiv:2410.12994
   (v1), https://arxiv.org/abs/2410.12994v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_12994/README.md.
-/

public import Papers.arxiv_2410_12994.NystromSRQD
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic

/-!
# Separable Cyclic Procrustes Alignment (Section 3.3, Theorem 2)

Formalization of Section 3.3 and Theorem 2 (`\label{thm:cycl_Procrustes}`, lines 674–755) of
Zachary Grey, Nicholas Fisher, and Andrew Glaws, *"Explainable Binary Classification of Separable
Shape Ensembles"* (`arXiv:2410.12994v1`):

- **Cyclic Permutations**: `cyclicShiftPerm`, `cyclicShiftMatrix`, and `cyclicPermMatrix` (`C(p)`).
- **Umeyama Lagrangian & SVD-Free Polar Factor**: `procrustesCrossCov`, `umeyamaLagrangian`,
  `umeyamaPolarProj`, and `polarOrthogonalFactor L hL ∈ O(d)` (`L ∈ glMatrixSet d`), proved equal
  to `umeyamaPolarProj V ω L = U Vᵀ` for every positive SVD
  (`polarOrthogonalFactor_eq_umeyamaPolarProj`).
- **Theorem 2 & Full-Rank `4 × 2` Witness**: `separable_cyclic_procrustes_iff`,
  `separable_cyclic_procrustes_fin_iff`, `separable_cyclic_procrustes_gl_iff`,
  `separable_cyclic_procrustes_gl_fin_iff`, `separable_cyclic_procrustes_forall_gl_fin_iff`, and
  `cyclicProcrustes_fin4_fin2_witness` (`det L(p) ∈ {64, 84, 64, 44}`).
-/

public noncomputable section

open scoped Matrix MatrixOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2410_12994

private lemma orthGroup_mul_transpose {k : ℕ} (A : Matrix.orthogonalGroup (Fin k) ℝ) :
    A.1 * A.1ᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp A.2

private lemma orthGroup_transpose_mul {k : ℕ} (A : Matrix.orthogonalGroup (Fin k) ℝ) :
    A.1ᵀ * A.1 = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp A.2

private lemma mem_orthGroup_of_transpose_mul_self {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : Mᵀ * M = 1) : M ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hM

/-! ### 1. Cyclic Permutations and `p`-Cycle Matrices -/

section CyclicPermutations

/-- The elementary cyclic shift permutation `i ↦ (i + 1) mod n` on `Fin n`. -/
@[expose] def cyclicShiftPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨((i : ℕ) + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩
  invFun i := ⟨((i : ℕ) + n - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩
  left_inv i := by
    ext; dsimp; have hi : (i : ℕ) < n := i.isLt
    by_cases hlt : (i : ℕ) + 1 < n
    · rw [Nat.mod_eq_of_lt hlt, show (i : ℕ) + 1 + n - 1 = (i : ℕ) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rw [show (i : ℕ) + 1 = n by omega, Nat.mod_self, show 0 + n - 1 = (i : ℕ) by omega,
        Nat.mod_eq_of_lt hi]
  right_inv i := by
    ext; dsimp; have hi : (i : ℕ) < n := i.isLt
    by_cases h0 : (i : ℕ) = 0
    · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [show (i : ℕ) + n - 1 = ((i : ℕ) - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : (i : ℕ) - 1 < n), show (i : ℕ) - 1 + 1 = (i : ℕ) by omega,
        Nat.mod_eq_of_lt hi]

@[simp, grind =]
theorem cyclicShiftPerm_coe (n : ℕ) (i : Fin n) :
    ((cyclicShiftPerm n i : Fin n) : ℕ) = ((i : ℕ) + 1) % n := rfl

/-- The `p`-th power of `cyclicShiftPerm n` shifts indices by `(i + p) mod n`. -/
theorem cyclicShiftPerm_pow_coe (n p : ℕ) (i : Fin n) :
    (((cyclicShiftPerm n ^ p) i : Fin n) : ℕ) = ((i : ℕ) + p) % n := by
  induction p generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ p ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_coe, ih i, Nat.mod_add_mod, Nat.add_assoc]

/-- `cyclicShiftPerm n` has period dividing `n`: `(cyclicShiftPerm n) ^ n = 1`. -/
@[simp]
theorem cyclicShiftPerm_pow_self (n : ℕ) : cyclicShiftPerm n ^ n = 1 := by
  ext i
  rw [Equiv.Perm.one_apply, cyclicShiftPerm_pow_coe, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Elementary cyclic shift matrix `C_1 ∈ ℝ^{n × n}` with block form `[[0, I_{n-1}], [1, 0ᵀ]]`. -/
@[expose] def cyclicShiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ if ((i : ℕ) + 1) % n = (j : ℕ) then 1 else 0
/-- Definitional expansion of `cyclicShiftMatrix`. -/
theorem cyclicShiftMatrix_def (n : ℕ) :
    cyclicShiftMatrix n =
      Matrix.of fun (i j : Fin n) ↦ if ((i : ℕ) + 1) % n = (j : ℕ) then 1 else 0 := rfl
@[grind =]
theorem cyclicShiftMatrix_apply (n : ℕ) (i j : Fin n) :
    cyclicShiftMatrix n i j = if ((i : ℕ) + 1) % n = (j : ℕ) then 1 else 0 := rfl

/-- Block form of `cyclicShiftMatrix n` on the upper `n - 1` rows and on the last row. -/
theorem cyclicShiftMatrix_block_form (n : ℕ) (i j : Fin n) :
    ((i : ℕ) + 1 < n → cyclicShiftMatrix n i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) ∧
    ((i : ℕ) + 1 = n → cyclicShiftMatrix n i j = if (j : ℕ) = 0 then 1 else 0) :=
  ⟨fun hlt ↦ by simp [cyclicShiftMatrix, Nat.mod_eq_of_lt hlt, eq_comm],
    fun heq ↦ by simp [cyclicShiftMatrix, heq, eq_comm]⟩

/-- The `p`-cycle permutation matrix `C(p) = C_1^p ∈ ℝ^{n × n}`. -/
@[expose] def cyclicPermMatrix (n p : ℕ) : Matrix (Fin n) (Fin n) ℝ := cyclicShiftMatrix n ^ p
/-- Definitional expansion of `cyclicPermMatrix`. -/
theorem cyclicPermMatrix_def (n p : ℕ) : cyclicPermMatrix n p = cyclicShiftMatrix n ^ p := rfl
@[simp] theorem cyclicPermMatrix_zero (n : ℕ) : cyclicPermMatrix n 0 = 1 := pow_zero _
@[simp] theorem cyclicPermMatrix_one (n : ℕ) : cyclicPermMatrix n 1 = cyclicShiftMatrix n :=
  pow_one _
/-- Group law `C(p + q) = C(p) * C(q)`. -/
theorem cyclicPermMatrix_add (n p q : ℕ) :
    cyclicPermMatrix n (p + q) = cyclicPermMatrix n p * cyclicPermMatrix n q := pow_add _ p q

private def permRowMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ id
private lemma permRowMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permRowMatrix σ i j = if σ i = j then 1 else 0 := by simp [permRowMatrix, Matrix.one_apply]
private lemma permRowMatrix_mul_matrix {n d : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n) (Fin d) ℝ) : permRowMatrix σ * X = X.submatrix σ id := by
  ext i k; simp [permRowMatrix_apply, Matrix.mul_apply]
private lemma permRowMatrix_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permRowMatrix σ * permRowMatrix τ = permRowMatrix (τ * σ) := by
  rw [permRowMatrix_mul_matrix]; rfl
private lemma permRowMatrix_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permRowMatrix σ)ᵀ = permRowMatrix σ⁻¹ := by
  ext i j; simp only [Matrix.transpose_apply, permRowMatrix_apply, Equiv.Perm.inv_def]
  by_cases h : σ j = i
  · subst h; simp
  · simp [h, show σ.symm i ≠ j from fun he ↦ h (by rw [← he, Equiv.apply_symm_apply])]
private lemma cyclicShiftMatrix_eq_permRowMatrix (n : ℕ) :
    cyclicShiftMatrix n = permRowMatrix (cyclicShiftPerm n) := by
  ext i j; simp [cyclicShiftMatrix, permRowMatrix_apply, Fin.ext_iff]
private lemma cyclicPermMatrix_eq_permRowMatrix (n p : ℕ) :
    cyclicPermMatrix n p = permRowMatrix (cyclicShiftPerm n ^ p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [cyclicPermMatrix, pow_succ', ← cyclicPermMatrix, ih, cyclicShiftMatrix_eq_permRowMatrix,
      permRowMatrix_mul, ← pow_succ]

/-- Explicit entry formula `C(p)_{i, j} = 1` if `(i + p) mod n = j` else `0`. -/
@[simp, grind =] theorem cyclicPermMatrix_apply (n p : ℕ) (i j : Fin n) :
    cyclicPermMatrix n p i j = if ((i : ℕ) + p) % n = (j : ℕ) then 1 else 0 := by
  rw [cyclicPermMatrix_eq_permRowMatrix, permRowMatrix_apply]
  simp [Fin.ext_iff, cyclicShiftPerm_pow_coe]

/-- Left multiplication by `cyclicShiftMatrix n` cyclically shifts the rows of `X`. -/
theorem cyclicShiftMatrix_mul_apply {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) (k : Fin d) :
    (cyclicShiftMatrix n * X) i k = X (cyclicShiftPerm n i) k := by
  rw [cyclicShiftMatrix_eq_permRowMatrix, permRowMatrix_mul_matrix, Matrix.submatrix_apply, id_eq]
/-- Left multiplication by `C(p)` shifts the rows of `X` by `p` steps modulo `n`. -/
@[simp] theorem cyclicPermMatrix_mul_apply {n d : ℕ} (p : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (i : Fin n) (k : Fin d) :
    (cyclicPermMatrix n p * X) i k = X ((cyclicShiftPerm n ^ p) i) k := by
  rw [cyclicPermMatrix_eq_permRowMatrix, permRowMatrix_mul_matrix, Matrix.submatrix_apply, id_eq]
/-- Left multiplication by `C(p)` equals `X.submatrix (cyclicShiftPerm n ^ p) id`. -/
theorem cyclicPermMatrix_mul_eq_submatrix {n d : ℕ} (p : ℕ) (X : Matrix (Fin n) (Fin d) ℝ) :
    cyclicPermMatrix n p * X = X.submatrix (cyclicShiftPerm n ^ p) id := by
  rw [cyclicPermMatrix_eq_permRowMatrix, permRowMatrix_mul_matrix]

/-- Every `p`-cycle matrix satisfies `C(p)ᵀ * C(p) = I_n`. -/
@[simp] theorem cyclicPermMatrix_transpose_mul_self (n p : ℕ) :
    (cyclicPermMatrix n p)ᵀ * cyclicPermMatrix n p = 1 := by
  rw [cyclicPermMatrix_eq_permRowMatrix, permRowMatrix_transpose, permRowMatrix_mul,
    mul_inv_cancel]; rfl
/-- Every `p`-cycle matrix satisfies `C(p) * C(p)ᵀ = I_n`. -/
@[simp] theorem cyclicPermMatrix_mul_transpose_self (n p : ℕ) :
    cyclicPermMatrix n p * (cyclicPermMatrix n p)ᵀ = 1 := by
  rw [cyclicPermMatrix_eq_permRowMatrix, permRowMatrix_transpose, permRowMatrix_mul,
    inv_mul_cancel]; rfl
/-- Every `p`-cycle matrix belongs to `O(n)`. -/
theorem cyclicPermMatrix_mem_orthogonalGroup (n p : ℕ) :
    cyclicPermMatrix n p ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  mem_orthGroup_of_transpose_mul_self (cyclicPermMatrix_transpose_mul_self n p)
/-- `n`-periodicity `C(n) = I_n`. -/
@[simp] theorem cyclicPermMatrix_self (n : ℕ) : cyclicPermMatrix n n = 1 := by
  rw [cyclicPermMatrix_eq_permRowMatrix, cyclicShiftPerm_pow_self]; rfl
/-- Periodicity `C(p + n) = C(p)`. -/
theorem cyclicPermMatrix_add_self (n p : ℕ) :
    cyclicPermMatrix n (p + n) = cyclicPermMatrix n p := by
  rw [cyclicPermMatrix_add, cyclicPermMatrix_self, Matrix.mul_one]
/-- Left multiplication by `C(p)` preserves the Frobenius norm. -/
@[simp] theorem frobenius_norm_cyclicPermMatrix_mul {n d : ℕ} (p : ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) : ‖cyclicPermMatrix n p * X‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (cyclicPermMatrix n p)ᵀ,
    cyclicPermMatrix_transpose_mul_self, Matrix.one_mul]
/-- Right multiplication by `R ∈ O(d)` preserves the Frobenius norm. -/
private theorem frobenius_norm_mul_orthogonal {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) : ‖Y * R.1‖ = ‖Y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self,
    Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  calc ((Y * R.1)ᵀ * (Y * R.1)).trace
      = (R.1ᵀ * (Yᵀ * Y * R.1)).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Yᵀ * Y * (R.1 * R.1ᵀ)).trace := by rw [Matrix.trace_mul_comm R.1ᵀ, Matrix.mul_assoc]
    _ = (Yᵀ * Y).trace := by rw [orthGroup_mul_transpose R, Matrix.mul_one]

attribute [local simp] frobenius_norm_mul_orthogonal

end CyclicPermutations

/-! ### 2. Umeyama's Lagrangian and SVD-Free Polar Orthogonal Factor -/

section PolarProcrustes

/-- Cyclic Procrustes cross-covariance `L(p) = Yᵀ C(p) X ∈ ℝ^{d × d}`. -/
@[expose] def procrustesCrossCov {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) (p : ℕ) :
    Matrix (Fin d) (Fin d) ℝ := Yᵀ * cyclicPermMatrix n p * X
/-- Definitional expansion of `procrustesCrossCov`. -/
theorem procrustesCrossCov_def {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) (p : ℕ) :
    procrustesCrossCov X Y p = Yᵀ * cyclicPermMatrix n p * X := rfl
@[simp, grind =] theorem procrustesCrossCov_apply {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ)
    (p : ℕ) (j k : Fin d) :
    procrustesCrossCov X Y p j k = ∑ i : Fin n, Y i j * X ((cyclicShiftPerm n ^ p) i) k := by
  rw [show procrustesCrossCov X Y p = Yᵀ * (cyclicPermMatrix n p * X) by
    simp [procrustesCrossCov, Matrix.mul_assoc], Matrix.mul_apply]; simp
/-- Transpose identity `(C(p) X)ᵀ Y = (L(p))ᵀ`. -/
theorem transpose_cyclicPermMatrix_mul_mul {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) (p : ℕ) :
    (cyclicPermMatrix n p * X)ᵀ * Y = (procrustesCrossCov X Y p)ᵀ := by
  simp only [procrustesCrossCov, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
/-- Umeyama's Lagrangian `U(p) = ‖X‖_F^2 + ‖Y‖_F^2 - 2 ‖L(p)‖_1` at shift `p`. -/
@[expose] def umeyamaLagrangian {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) (p : ℕ) : ℝ :=
  ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * Matrix.nuclearNorm (procrustesCrossCov X Y p)
/-- Definitional expansion of `umeyamaLagrangian`. -/
theorem umeyamaLagrangian_def {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) (p : ℕ) :
    umeyamaLagrangian X Y p =
      ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * Matrix.nuclearNorm (procrustesCrossCov X Y p) := rfl
/-- Invariance of Umeyama's Lagrangian under `C(p)` and `R ∈ O(d)`. -/
theorem umeyamaLagrangian_eq_transformed {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) (p : ℕ)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    ‖cyclicPermMatrix n p * X‖ ^ 2 + ‖Y * R.1‖ ^ 2 -
        2 * Matrix.nuclearNorm (procrustesCrossCov X Y p) = umeyamaLagrangian X Y p := by
  rw [frobenius_norm_cyclicPermMatrix_mul, frobenius_norm_mul_orthogonal, umeyamaLagrangian]
/-- Quadratic expansion `‖C(p) X - Y R‖_F^2 = ‖X‖_F^2 + ‖Y‖_F^2 - 2 tr(Rᵀ L(p))`. -/
theorem cyclicProcrustes_frobenius_sq_eq {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) (p : ℕ)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    ‖cyclicPermMatrix n p * X - Y * R.1‖ ^ 2 =
      ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * (R.1ᵀ * procrustesCrossCov X Y p).trace := by
  rw [Matrix.frobenius_sub_mul_sq_eq (cyclicPermMatrix n p * X) Y (orthGroup_transpose_mul R),
    frobenius_norm_cyclicPermMatrix_mul, transpose_cyclicPermMatrix_mul_mul,
    show ((procrustesCrossCov X Y p)ᵀ * R.1).trace = (R.1ᵀ * procrustesCrossCov X Y p).trace by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]]
/-- Polar projection bijection `π_U(M) = M (V Ω⁻¹ Vᵀ)` associated with right singular factor `V`
and singular values `ω`. -/
@[expose] def umeyamaPolarProj {d : ℕ} (V : Matrix.orthogonalGroup (Fin d) ℝ) (ω : Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  M * (V.1 * (Matrix.diagonal fun j ↦ (ω j)⁻¹) * V.1ᵀ)
/-- Definitional expansion of `umeyamaPolarProj`. -/
theorem umeyamaPolarProj_def {d : ℕ} (V : Matrix.orthogonalGroup (Fin d) ℝ) (ω : Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    umeyamaPolarProj V ω M = M * (V.1 * (Matrix.diagonal fun j ↦ (ω j)⁻¹) * V.1ᵀ) := rfl
/-- When `∀ j, ω j ≠ 0`, `umeyamaPolarProj V ω` maps `U Ω Vᵀ` onto `U Vᵀ`. -/
theorem umeyamaPolarProj_svd {d : ℕ} (U V : Matrix.orthogonalGroup (Fin d) ℝ)
    {ω : Fin d → ℝ} (hω : ∀ j, ω j ≠ 0) :
    umeyamaPolarProj V ω (U.1 * Matrix.diagonal ω * V.1ᵀ) = U.1 * V.1ᵀ := by
  have hD : Matrix.diagonal ω * (Matrix.diagonal fun j ↦ (ω j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact mul_inv_cancel₀ (hω j)
  calc umeyamaPolarProj V ω (U.1 * Matrix.diagonal ω * V.1ᵀ)
      = U.1 * Matrix.diagonal ω * (V.1ᵀ * V.1) * (Matrix.diagonal fun j ↦ (ω j)⁻¹) * V.1ᵀ := by
        simp only [umeyamaPolarProj, Matrix.mul_assoc]
    _ = U.1 * (Matrix.diagonal ω * (Matrix.diagonal fun j ↦ (ω j)⁻¹)) * V.1ᵀ := by
        rw [orthGroup_transpose_mul V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U.1 * V.1ᵀ := by rw [hD, Matrix.mul_one]
/-- The polar factor `U Vᵀ` of `U, V ∈ O(d)` belongs to `O(d)`. -/
theorem mul_transpose_mem_orthogonalGroup {d : ℕ} (U V : Matrix.orthogonalGroup (Fin d) ℝ) :
    U.1 * V.1ᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  change U.1 * (V⁻¹ : Matrix.orthogonalGroup (Fin d) ℝ).1 ∈ _; exact (U * V⁻¹).2

/-- At the polar projection `U Vᵀ`, `tr((U Vᵀ)ᵀ (U Ω Vᵀ)) = tr(V Ω Vᵀ) = ‖U Ω Vᵀ‖_1`. -/
theorem trace_polarProj_svd_eq_nuclearNorm {d : ℕ} (U V : Matrix.orthogonalGroup (Fin d) ℝ)
    {ω : Fin d → ℝ} (hω : ∀ j, 0 ≤ ω j) :
    ((U.1 * V.1ᵀ)ᵀ * (U.1 * Matrix.diagonal ω * V.1ᵀ)).trace =
      (V.1 * Matrix.diagonal ω * V.1ᵀ).trace ∧
    (V.1 * Matrix.diagonal ω * V.1ᵀ).trace =
      Matrix.nuclearNorm (U.1 * Matrix.diagonal ω * V.1ᵀ) := by
  have hUtU := orthGroup_transpose_mul U; have hVtV := orthGroup_transpose_mul V
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      show V.1 * U.1ᵀ * (U.1 * Matrix.diagonal ω * V.1ᵀ) =
        V.1 * (U.1ᵀ * U.1) * Matrix.diagonal ω * V.1ᵀ by simp only [Matrix.mul_assoc],
      hUtU, Matrix.mul_one]
  · rw [Matrix.trace_mul_cycle, hVtV, Matrix.one_mul, Matrix.trace_diagonal,
      Matrix.nuclearNorm_of_svd hUtU hVtV hω]

/-- For any `R ∈ O(d)` and SVD `L = U Ω Vᵀ` (`ω ≥ 0`), `tr(Rᵀ L) ≤ ‖L‖_1`. -/
theorem trace_transpose_mul_le_nuclearNorm_of_svd {d : ℕ}
    (U V R : Matrix.orthogonalGroup (Fin d) ℝ) {ω : Fin d → ℝ} (hω : ∀ j, 0 ≤ ω j) :
    (R.1ᵀ * (U.1 * Matrix.diagonal ω * V.1ᵀ)).trace =
      ∑ j : Fin d, (U.1ᵀ * R.1 * V.1) j j * ω j ∧
    (R.1ᵀ * (U.1 * Matrix.diagonal ω * V.1ᵀ)).trace ≤
      Matrix.nuclearNorm (U.1 * Matrix.diagonal ω * V.1ᵀ) := by
  let Q : Matrix.orthogonalGroup (Fin d) ℝ := U⁻¹ * R * V
  have hQ_coe : Q.1 = U.1ᵀ * R.1 * V.1 := rfl
  have htr : (R.1ᵀ * (U.1 * Matrix.diagonal ω * V.1ᵀ)).trace = ∑ j : Fin d, Q.1 j j * ω j := by
    calc (R.1ᵀ * (U.1 * Matrix.diagonal ω * V.1ᵀ)).trace
        = ((R.1ᵀ * U.1 * Matrix.diagonal ω) * V.1ᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = ((V.1ᵀ * R.1ᵀ * U.1) * Matrix.diagonal ω).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Q.1ᵀ * Matrix.diagonal ω).trace := by
          simp only [hQ_coe, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = ∑ j : Fin d, Q.1 j j * ω j := by simp [Matrix.trace, Matrix.mul_diagonal]
  refine ⟨htr, ?_⟩
  rw [htr, Matrix.nuclearNorm_of_svd (orthGroup_transpose_mul U) (orthGroup_transpose_mul V) hω]
  exact Finset.sum_le_sum fun j _ ↦ by
    have hle1 : Q.1 j j ≤ 1 := by
      simpa using PaperLib.Matrix.re_diag_le_one_of_mem_unitaryGroup Q.2 j
    nlinarith [hω j]

/-- When `∀ j, 0 < ω j`, `R ∈ O(d)` achieves `tr(Rᵀ L) = ‖L‖_1` iff `R = U Vᵀ`. -/
theorem trace_transpose_mul_eq_nuclearNorm_iff_of_pos_svd {d : ℕ}
    (U V R : Matrix.orthogonalGroup (Fin d) ℝ) {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) :
    (R.1ᵀ * (U.1 * Matrix.diagonal ω * V.1ᵀ)).trace =
      Matrix.nuclearNorm (U.1 * Matrix.diagonal ω * V.1ᵀ) ↔ R.1 = U.1 * V.1ᵀ := by
  have hω_nn : ∀ j, 0 ≤ ω j := fun j ↦ (hω j).le
  constructor
  · intro heq
    let Q : Matrix.orthogonalGroup (Fin d) ℝ := U⁻¹ * R * V
    have hQ_coe : Q.1 = U.1ᵀ * R.1 * V.1 := rfl
    have htr := (trace_transpose_mul_le_nuclearNorm_of_svd U V R hω_nn).1
    rw [htr, Matrix.nuclearNorm_of_svd (orthGroup_transpose_mul U)
      (orthGroup_transpose_mul V) hω_nn, ← hQ_coe] at heq
    have hdiff : ∑ j : Fin d, (1 - Q.1 j j) * ω j = 0 := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, heq, sub_self]
    have hdiag : ∀ j : Fin d, Q.1 j j = 1 := fun j ↦ by
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ (1 - Q.1 k k) * ω k := fun k _ ↦
        mul_nonneg (sub_nonneg.mpr <| by
          simpa using PaperLib.Matrix.re_diag_le_one_of_mem_unitaryGroup Q.2 k) (hω_nn k)
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff j
        (Finset.mem_univ j)) with h1 | h2
      · linarith
      · exact absurd h2 (hω j).ne'
    have hQ1 : Q.1 = 1 :=
      PaperLib.Matrix.eq_one_of_forall_diag_eq_one_of_mem_unitaryGroup Q.2 hdiag
    calc R.1 = (U.1 * U.1ᵀ) * R.1 * (V.1 * V.1ᵀ) := by
          rw [orthGroup_mul_transpose U, orthGroup_mul_transpose V, Matrix.one_mul, Matrix.mul_one]
      _ = U.1 * Q.1 * V.1ᵀ := by rw [hQ_coe]; simp only [Matrix.mul_assoc]
      _ = U.1 * V.1ᵀ := by rw [hQ1, Matrix.mul_one]
  · intro hR; rw [hR]
    have h := trace_polarProj_svd_eq_nuclearNorm U V hω_nn; exact h.1.trans h.2

/-- Strict suboptimality `tr((R - U Vᵀ)ᵀ (U Ω Vᵀ)) < 0 ↔ R ≠ U Vᵀ` when `∀ j, 0 < ω j`. -/
theorem trace_sub_polarProj_lt_zero_iff_of_pos_svd {d : ℕ}
    (U V R : Matrix.orthogonalGroup (Fin d) ℝ) {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) :
    ((R.1 - U.1 * V.1ᵀ)ᵀ * (U.1 * Matrix.diagonal ω * V.1ᵀ)).trace < 0 ↔
      R.1 ≠ U.1 * V.1ᵀ := by
  have hω_nn : ∀ j, 0 ≤ ω j := fun j ↦ (hω j).le
  have hpol := trace_polarProj_svd_eq_nuclearNorm U V hω_nn
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub, hpol.1, hpol.2, sub_lt_zero,
    lt_iff_le_and_ne, and_iff_right (trace_transpose_mul_le_nuclearNorm_of_svd U V R hω_nn).2, Ne,
    trace_transpose_mul_eq_nuclearNorm_iff_of_pos_svd U V R hω]

/-- Every invertible `d × d` matrix `L ∈ glMatrixSet d` belongs to `noncompactStiefel d d`. -/
theorem glMatrixSet_subset_noncompactStiefel {d : ℕ} :
    glMatrixSet d ⊆ noncompactStiefel d d := fun _ hL ↦ by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ noncompactStiefel d d :=
    compactStiefel_subset_noncompactStiefel d d (mem_compactStiefel_iff.mpr (by simp))
  simpa only [Matrix.one_mul] using mul_mem_noncompactStiefel_of_mem_glMatrixSet h1 hL

/-- Canonical SVD-free orthogonal polar factor `polarOrthogonalFactor L hL ∈ O(d)` of an invertible
matrix `L ∈ glMatrixSet d`: the unique orthogonal matrix `R ∈ O(d)` maximizing `tr(Rᵀ L)`. -/
def polarOrthogonalFactor {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (hL : L ∈ glMatrixSet d) : Matrix (Fin d) (Fin d) ℝ :=
  let S := (exists_thinSVDData_of_mem_noncompactStiefel
    (glMatrixSet_subset_noncompactStiefel hL)).choose
  S.V * S.Uᵀ

/-- `polarOrthogonalFactor L hL` belongs to `O(d)`. -/
theorem polarOrthogonalFactor_mem_orthogonalGroup {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (hL : L ∈ glMatrixSet d) :
    polarOrthogonalFactor L hL ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  dsimp [polarOrthogonalFactor]
  set S := (exists_thinSVDData_of_mem_noncompactStiefel
    (glMatrixSet_subset_noncompactStiefel hL)).choose
  exact mul_transpose_mem_orthogonalGroup
    ⟨S.V, mem_orthGroup_of_transpose_mul_self (mem_compactStiefel_iff.mp S.V_mem_compactStiefel)⟩
    ⟨S.U, S.U_mem_orthogonal⟩
/-- For any invertible `L ∈ glMatrixSet d` and `R ∈ O(d)`, `tr(Rᵀ L) = ‖L‖_1` holds iff
`R = polarOrthogonalFactor L hL`. -/
theorem trace_transpose_mul_eq_nuclearNorm_iff_eq_polarOrthogonalFactor {d : ℕ}
    {L : Matrix (Fin d) (Fin d) ℝ} (hL : L ∈ glMatrixSet d)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (Rᵀ * L).trace = Matrix.nuclearNorm L ↔ R = polarOrthogonalFactor L hL := by
  set S := (exists_thinSVDData_of_mem_noncompactStiefel
    (glMatrixSet_subset_noncompactStiefel hL)).choose
  have hS := (exists_thinSVDData_of_mem_noncompactStiefel
    (glMatrixSet_subset_noncompactStiefel hL)).choose_spec
  have hV := mem_orthGroup_of_transpose_mul_self (mem_compactStiefel_iff.mp S.V_mem_compactStiefel)
  have hL_svd : L = S.V * Matrix.diagonal S.σ * S.Uᵀ := by
    have htr := congrArg Matrix.transpose S.transpose_eq
    rw [hS.1, Matrix.transpose_transpose] at htr
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using htr
  conv_lhs => rw [hL_svd]
  exact trace_transpose_mul_eq_nuclearNorm_iff_of_pos_svd
    ⟨S.V, hV⟩ ⟨S.U, S.U_mem_orthogonal⟩ ⟨R, hR⟩ S.σ_pos
/-- Independence of SVD choice: for *every* positive SVD `L = U Ω Vᵀ` (`U, V ∈ O(d)`, `ω > 0`),
`polarOrthogonalFactor L hL` coincides with `umeyamaPolarProj V ω L = U Vᵀ`. -/
theorem polarOrthogonalFactor_eq_umeyamaPolarProj {d : ℕ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hL : L ∈ glMatrixSet d) (U V : Matrix.orthogonalGroup (Fin d) ℝ)
    {ω : Fin d → ℝ} (hω : ∀ j, 0 < ω j) (hSVD : L = U.1 * Matrix.diagonal ω * V.1ᵀ) :
    polarOrthogonalFactor L hL = umeyamaPolarProj V ω L ∧
      umeyamaPolarProj V ω L = U.1 * V.1ᵀ := by
  have hum : umeyamaPolarProj V ω L = U.1 * V.1ᵀ := by
    rw [hSVD]; exact umeyamaPolarProj_svd U V fun j ↦ (hω j).ne'
  have hmem := mul_transpose_mem_orthogonalGroup U V
  have htr : ((U.1 * V.1ᵀ)ᵀ * L).trace = Matrix.nuclearNorm L := by
    rw [hSVD]
    exact (trace_transpose_mul_eq_nuclearNorm_iff_of_pos_svd U V ⟨U.1 * V.1ᵀ, hmem⟩ hω).mpr rfl
  have heq := (trace_transpose_mul_eq_nuclearNorm_iff_eq_polarOrthogonalFactor hL hmem).mp htr
  exact ⟨heq.symm.trans hum.symm, hum⟩
/-- For every shift `p`, the minimum of `‖C(p) X - Y R‖_F^2` over `R ∈ O(d)` is `U(p)` and is
attained on `O(d)`. -/
theorem exists_orthogonal_achieving_umeyamaLagrangian {n d : ℕ}
    (X Y : Matrix (Fin n) (Fin d) ℝ) (p : ℕ) :
    (∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      umeyamaLagrangian X Y p ≤ ‖cyclicPermMatrix n p * X - Y * R.1‖ ^ 2) ∧
    ∃ R_p : Matrix.orthogonalGroup (Fin d) ℝ,
      ‖cyclicPermMatrix n p * X - Y * R_p.1‖ ^ 2 = umeyamaLagrangian X Y p := by
  have hleast := Matrix.isLeast_frobenius_sub_sq_orthogonal (cyclicPermMatrix n p * X) Y
  rw [frobenius_norm_cyclicPermMatrix_mul, transpose_cyclicPermMatrix_mul_mul,
    Matrix.nuclearNorm_transpose, ← umeyamaLagrangian_def] at hleast
  refine ⟨fun R ↦ hleast.2 ⟨R.1, orthGroup_transpose_mul R, rfl⟩, ?_⟩
  rcases hleast.1 with ⟨Q, hQ, hQ_eq⟩
  exact ⟨⟨Q, mem_orthGroup_of_transpose_mul_self hQ⟩, hQ_eq⟩

end PolarProcrustes

/-! ### 3. Separable Cyclic Procrustes -/

section SeparableCyclicProcrustes

/-- Separable cyclic Procrustes characterization (SVD-explicit form over `mathcalN : Finset ℕ`). -/
theorem separable_cyclic_procrustes_iff {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ)
    (mathcalN : Finset ℕ) {p_star : ℕ} (hp_star : p_star ∈ mathcalN)
    (R_star U_star V_star : Matrix.orthogonalGroup (Fin d) ℝ) {ω_star : Fin d → ℝ}
    (hω_star : ∀ j, 0 < ω_star j)
    (hSVD : procrustesCrossCov X Y p_star = U_star.1 * Matrix.diagonal ω_star * V_star.1ᵀ) :
    (∀ p ∈ mathcalN, ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      ‖cyclicPermMatrix n p_star * X - Y * R_star.1‖ ≤
        ‖cyclicPermMatrix n p * X - Y * R.1‖) ↔
    (∀ p ∈ mathcalN,
      Matrix.nuclearNorm (procrustesCrossCov X Y p) ≤
        Matrix.nuclearNorm (procrustesCrossCov X Y p_star)) ∧
      R_star.1 = U_star.1 * V_star.1ᵀ := by
  have hω_nn : ∀ j, 0 ≤ ω_star j := fun j ↦ (hω_star j).le
  constructor
  · intro hmin
    have hsq_min (p : ℕ) (hp : p ∈ mathcalN) (R : Matrix.orthogonalGroup (Fin d) ℝ) :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin p hp R) 2
    have hR_star_eq : R_star.1 = U_star.1 * V_star.1ᵀ := by
      let R_opt : Matrix.orthogonalGroup (Fin d) ℝ :=
        ⟨U_star.1 * V_star.1ᵀ, mul_transpose_mem_orthogonalGroup U_star V_star⟩
      have h1 := hsq_min p_star hp_star R_opt
      rw [cyclicProcrustes_frobenius_sq_eq X Y p_star R_star,
        cyclicProcrustes_frobenius_sq_eq X Y p_star R_opt] at h1
      have hpol := trace_polarProj_svd_eq_nuclearNorm U_star V_star hω_nn
      have hopt_tr : (R_opt.1ᵀ * procrustesCrossCov X Y p_star).trace =
          Matrix.nuclearNorm (procrustesCrossCov X Y p_star) := by
        change ((U_star.1 * V_star.1ᵀ)ᵀ * procrustesCrossCov X Y p_star).trace = _
        rw [hSVD, hpol.1, hpol.2]
      have hle_tr := (trace_transpose_mul_le_nuclearNorm_of_svd U_star V_star R_star hω_nn).2
      rw [← hSVD] at hle_tr
      have heq_tr : (R_star.1ᵀ * procrustesCrossCov X Y p_star).trace =
          Matrix.nuclearNorm (procrustesCrossCov X Y p_star) := by linarith
      rw [hSVD] at heq_tr
      exact (trace_transpose_mul_eq_nuclearNorm_iff_of_pos_svd U_star V_star R_star hω_star).mp
        heq_tr
    refine ⟨fun p hp ↦ ?_, hR_star_eq⟩
    obtain ⟨R_p, hR_p⟩ := (exists_orthogonal_achieving_umeyamaLagrangian X Y p).2
    have hp_le := hsq_min p hp R_p
    rw [hR_p, cyclicProcrustes_frobenius_sq_eq X Y p_star R_star, hSVD,
      (trace_transpose_mul_eq_nuclearNorm_iff_of_pos_svd U_star V_star R_star hω_star).mpr
        hR_star_eq, ← hSVD, umeyamaLagrangian] at hp_le
    linarith
  · rintro ⟨hp_max, hR_star⟩ p hp R
    have hsq_star : ‖cyclicPermMatrix n p_star * X - Y * R_star.1‖ ^ 2 =
        umeyamaLagrangian X Y p_star := by
      rw [cyclicProcrustes_frobenius_sq_eq, hSVD,
        (trace_transpose_mul_eq_nuclearNorm_iff_of_pos_svd U_star V_star R_star hω_star).mpr
          hR_star, ← hSVD, umeyamaLagrangian]
    have hU_le : umeyamaLagrangian X Y p_star ≤ umeyamaLagrangian X Y p := by
      unfold umeyamaLagrangian; linarith [hp_max p hp]
    have hR_ge := (exists_orthogonal_achieving_umeyamaLagrangian X Y p).1 R
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- At an optimal solution `(p_star, R_star)`, `‖C(p_star) X - Y R_star‖_F^2 = U(p_star)`. -/
theorem cyclicProcrustes_optimal_sq_eq_umeyamaLagrangian {n d : ℕ}
    (X Y : Matrix (Fin n) (Fin d) ℝ) {p_star : ℕ}
    (R_star U_star V_star : Matrix.orthogonalGroup (Fin d) ℝ) {ω_star : Fin d → ℝ}
    (hω_star : ∀ j, 0 < ω_star j)
    (hSVD : procrustesCrossCov X Y p_star = U_star.1 * Matrix.diagonal ω_star * V_star.1ᵀ)
    (hR_star : R_star.1 = U_star.1 * V_star.1ᵀ) :
    ‖cyclicPermMatrix n p_star * X - Y * R_star.1‖ ^ 2 = umeyamaLagrangian X Y p_star := by
  rw [cyclicProcrustes_frobenius_sq_eq, umeyamaLagrangian, hSVD,
    (trace_transpose_mul_eq_nuclearNorm_iff_of_pos_svd U_star V_star R_star hω_star).mpr hR_star]

/-- SVD-explicit separable cyclic Procrustes characterization over `Fin n`. -/
theorem separable_cyclic_procrustes_fin_iff {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ)
    (p_star : Fin n) (R_star U_star V_star : Matrix.orthogonalGroup (Fin d) ℝ)
    {ω_star : Fin d → ℝ} (hω_star : ∀ j, 0 < ω_star j)
    (hSVD : procrustesCrossCov X Y (p_star : ℕ) =
      U_star.1 * Matrix.diagonal ω_star * V_star.1ᵀ) :
    (∀ p : Fin n, ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      ‖cyclicPermMatrix n (p_star : ℕ) * X - Y * R_star.1‖ ≤
        ‖cyclicPermMatrix n (p : ℕ) * X - Y * R.1‖) ↔
    (∀ p : Fin n, Matrix.nuclearNorm (procrustesCrossCov X Y (p : ℕ)) ≤
      Matrix.nuclearNorm (procrustesCrossCov X Y (p_star : ℕ))) ∧
      R_star.1 = U_star.1 * V_star.1ᵀ := by
  have hiff := separable_cyclic_procrustes_iff X Y
    (Finset.image (fun i : Fin n ↦ (i : ℕ)) Finset.univ)
    (Finset.mem_image.mpr ⟨p_star, Finset.mem_univ _, rfl⟩) R_star U_star V_star hω_star hSVD
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff] using hiff

/-- SVD-free separable cyclic Procrustes characterization over `mathcalN : Finset ℕ`. -/
theorem separable_cyclic_procrustes_gl_iff {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ)
    (mathcalN : Finset ℕ) {p_star : ℕ} (hp_star_mem : p_star ∈ mathcalN)
    (hp_star : ∀ p ∈ mathcalN, Matrix.nuclearNorm (procrustesCrossCov X Y p) ≤
      Matrix.nuclearNorm (procrustesCrossCov X Y p_star))
    (hL : ∀ p ∈ mathcalN, Matrix.nuclearNorm (procrustesCrossCov X Y p) =
      Matrix.nuclearNorm (procrustesCrossCov X Y p_star) → procrustesCrossCov X Y p ∈ glMatrixSet d)
    {p₀ : ℕ} (hp₀ : p₀ ∈ mathcalN) {R₀ : Matrix (Fin d) (Fin d) ℝ}
    (hR₀ : R₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (∀ p ∈ mathcalN, ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      ‖cyclicPermMatrix n p₀ * X - Y * R₀‖ ^ 2 ≤ ‖cyclicPermMatrix n p * X - Y * R‖ ^ 2) ↔
    Matrix.nuclearNorm (procrustesCrossCov X Y p₀) =
      Matrix.nuclearNorm (procrustesCrossCov X Y p_star) ∧
      ∃ h₀ : procrustesCrossCov X Y p₀ ∈ glMatrixSet d,
        R₀ = polarOrthogonalFactor (procrustesCrossCov X Y p₀) h₀ := by
  constructor
  · intro hmin
    obtain ⟨R_ps, hR_ps⟩ := (exists_orthogonal_achieving_umeyamaLagrangian X Y p_star).2
    have h1 := hmin p_star hp_star_mem R_ps.1 R_ps.2
    have hlow := (exists_orthogonal_achieving_umeyamaLagrangian X Y p₀).1 ⟨R₀, hR₀⟩
    have hsq₀ := cyclicProcrustes_frobenius_sq_eq X Y p₀ ⟨R₀, hR₀⟩
    change ‖cyclicPermMatrix n p₀ * X - Y * R₀‖ ^ 2 =
      ‖X‖ ^ 2 + ‖Y‖ ^ 2 - 2 * (R₀ᵀ * procrustesCrossCov X Y p₀).trace at hsq₀
    change umeyamaLagrangian X Y p₀ ≤ ‖cyclicPermMatrix n p₀ * X - Y * R₀‖ ^ 2 at hlow
    have hle_nuc := hp_star p₀ hp₀; rw [hR_ps] at h1; unfold umeyamaLagrangian at h1 hlow
    have hnuc_eq : Matrix.nuclearNorm (procrustesCrossCov X Y p₀) =
        Matrix.nuclearNorm (procrustesCrossCov X Y p_star) := by linarith
    have htr_eq : (R₀ᵀ * procrustesCrossCov X Y p₀).trace =
        Matrix.nuclearNorm (procrustesCrossCov X Y p₀) := by linarith
    have h₀ := hL p₀ hp₀ hnuc_eq
    exact ⟨hnuc_eq, h₀,
      (trace_transpose_mul_eq_nuclearNorm_iff_eq_polarOrthogonalFactor h₀ hR₀).mp htr_eq⟩
  · rintro ⟨hnuc_eq, h₀, hR₀_eq⟩ p hp R hR
    have htr_eq :=
      (trace_transpose_mul_eq_nuclearNorm_iff_eq_polarOrthogonalFactor h₀ hR₀).mpr hR₀_eq
    have hsq₀ := cyclicProcrustes_frobenius_sq_eq X Y p₀ ⟨R₀, hR₀⟩
    change ‖cyclicPermMatrix n p₀ * X - Y * R₀‖ ^ 2 = _ at hsq₀
    rw [htr_eq, ← umeyamaLagrangian_def] at hsq₀
    have hR_ge := (exists_orthogonal_achieving_umeyamaLagrangian X Y p).1 ⟨R, hR⟩
    change umeyamaLagrangian X Y p ≤ ‖cyclicPermMatrix n p * X - Y * R‖ ^ 2 at hR_ge
    have hU : umeyamaLagrangian X Y p₀ ≤ umeyamaLagrangian X Y p := by
      unfold umeyamaLagrangian; linarith [hp_star p hp]
    linarith

/-- For `0 < n`, there exists a cyclic shift `p_star : Fin n` maximizing `‖L(p)‖_1`. -/
theorem exists_nuclearNorm_maximizer_fin {n d : ℕ} (hn : 0 < n)
    (X Y : Matrix (Fin n) (Fin d) ℝ) :
    ∃ p_star : Fin n, ∀ p : Fin n, Matrix.nuclearNorm (procrustesCrossCov X Y (p : ℕ)) ≤
      Matrix.nuclearNorm (procrustesCrossCov X Y (p_star : ℕ)) := by
  obtain ⟨p_star, -, hp_max⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin n ↦ Matrix.nuclearNorm (procrustesCrossCov X Y (p : ℕ)))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact ⟨p_star, fun p ↦ hp_max p (Finset.mem_univ p)⟩

/-- SVD-free separable cyclic Procrustes characterization over `Fin n`. -/
theorem separable_cyclic_procrustes_gl_fin_iff {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ)
    (p_star : Fin n)
    (hp_star : ∀ p : Fin n, Matrix.nuclearNorm (procrustesCrossCov X Y (p : ℕ)) ≤
      Matrix.nuclearNorm (procrustesCrossCov X Y (p_star : ℕ)))
    (hL : ∀ p : Fin n, Matrix.nuclearNorm (procrustesCrossCov X Y (p : ℕ)) =
      Matrix.nuclearNorm (procrustesCrossCov X Y (p_star : ℕ)) →
      procrustesCrossCov X Y (p : ℕ) ∈ glMatrixSet d)
    (p₀ : Fin n) {R₀ : Matrix (Fin d) (Fin d) ℝ}
    (hR₀ : R₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (∀ p : Fin n, ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      ‖cyclicPermMatrix n (p₀ : ℕ) * X - Y * R₀‖ ^ 2 ≤
        ‖cyclicPermMatrix n (p : ℕ) * X - Y * R‖ ^ 2) ↔
    Matrix.nuclearNorm (procrustesCrossCov X Y (p₀ : ℕ)) =
      Matrix.nuclearNorm (procrustesCrossCov X Y (p_star : ℕ)) ∧
      ∃ h₀ : procrustesCrossCov X Y (p₀ : ℕ) ∈ glMatrixSet d,
        R₀ = polarOrthogonalFactor (procrustesCrossCov X Y (p₀ : ℕ)) h₀ := by
  let mathcalN : Finset ℕ := Finset.image (fun i : Fin n ↦ (i : ℕ)) Finset.univ
  have hp_star' (q : ℕ) (hq : q ∈ mathcalN) :
      Matrix.nuclearNorm (procrustesCrossCov X Y q) ≤
        Matrix.nuclearNorm (procrustesCrossCov X Y (p_star : ℕ)) := by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact hp_star p
  have hL' (q : ℕ) (hq : q ∈ mathcalN) :
      Matrix.nuclearNorm (procrustesCrossCov X Y q) =
        Matrix.nuclearNorm (procrustesCrossCov X Y (p_star : ℕ)) →
      procrustesCrossCov X Y q ∈ glMatrixSet d := by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact hL p
  have hiff := separable_cyclic_procrustes_gl_iff X Y mathcalN
    (Finset.mem_image.mpr ⟨p_star, Finset.mem_univ _, rfl⟩) hp_star' hL'
    (Finset.mem_image.mpr ⟨p₀, Finset.mem_univ _, rfl⟩) hR₀
  simpa only [mathcalN, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff] using hiff

/-- Full-rank separable cyclic Procrustes characterization when
`∀ p : Fin n, L(p) ∈ glMatrixSet d`. -/
theorem separable_cyclic_procrustes_forall_gl_fin_iff {n d : ℕ}
    (X Y : Matrix (Fin n) (Fin d) ℝ)
    (hL : ∀ p : Fin n, procrustesCrossCov X Y (p : ℕ) ∈ glMatrixSet d)
    (p₀ : Fin n) {R₀ : Matrix (Fin d) (Fin d) ℝ}
    (hR₀ : R₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (∀ p : Fin n, ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      ‖cyclicPermMatrix n (p₀ : ℕ) * X - Y * R₀‖ ≤ ‖cyclicPermMatrix n (p : ℕ) * X - Y * R‖) ↔
    (∀ p : Fin n, Matrix.nuclearNorm (procrustesCrossCov X Y (p : ℕ)) ≤
      Matrix.nuclearNorm (procrustesCrossCov X Y (p₀ : ℕ))) ∧
      R₀ = polarOrthogonalFactor (procrustesCrossCov X Y (p₀ : ℕ)) (hL p₀) := by
  obtain ⟨p_star, hp_star⟩ := exists_nuclearNorm_maximizer_fin (Fin.pos p₀) X Y
  have hsq_iff :
      (∀ p : Fin n, ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
        ‖cyclicPermMatrix n (p₀ : ℕ) * X - Y * R₀‖ ≤ ‖cyclicPermMatrix n (p : ℕ) * X - Y * R‖) ↔
      (∀ p : Fin n, ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
        ‖cyclicPermMatrix n (p₀ : ℕ) * X - Y * R₀‖ ^ 2 ≤
          ‖cyclicPermMatrix n (p : ℕ) * X - Y * R‖ ^ 2) :=
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [hsq_iff,
    separable_cyclic_procrustes_gl_fin_iff X Y p_star hp_star (fun p _ ↦ hL p) p₀ hR₀]
  exact ⟨fun ⟨hnuc, _, hR⟩ ↦ ⟨fun p ↦ hnuc ▸ hp_star p, hR⟩,
    fun ⟨hp₀_max, hR⟩ ↦ ⟨le_antisymm (hp_star p₀) (hp₀_max p_star), hL p₀, hR⟩⟩

/-- Existence of a global cyclic Procrustes optimizer `(p₀, R₀) ∈ Fin n × O(d)` for `0 < n`. -/
theorem exists_optimal_cyclic_procrustes_of_pos {n d : ℕ} (hn : 0 < n)
    (X Y : Matrix (Fin n) (Fin d) ℝ)
    (hL : ∀ p : Fin n, procrustesCrossCov X Y (p : ℕ) ∈ glMatrixSet d) :
    ∃ p₀ : Fin n, ∃ R₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      ∀ p : Fin n, ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
        ‖cyclicPermMatrix n (p₀ : ℕ) * X - Y * R₀‖ ≤ ‖cyclicPermMatrix n (p : ℕ) * X - Y * R‖ := by
  obtain ⟨p_star, hp_star⟩ := exists_nuclearNorm_maximizer_fin hn X Y
  have hR_star := polarOrthogonalFactor_mem_orthogonalGroup _ (hL p_star)
  exact ⟨p_star, _, hR_star,
    (separable_cyclic_procrustes_forall_gl_fin_iff X Y hL p_star hR_star).mpr ⟨hp_star, rfl⟩⟩

end SeparableCyclicProcrustes

/-! ### 4. Intended-Domain Non-Vacuity Witness (`4 × 2` Full-Rank Planar Shapes) -/

section NonVacuityWitness

/-- Explicit centered asymmetric 4-landmark planar archetype `Y ∈ ℝ^{4 × 2}_*`. -/
@[expose] def witnessArchetypeY : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![3, 0], ![-1, 2], ![-2, -1], ![0, -1]]
/-- Planar `90°` rotation matrix `R_0 = [[0, -1], [1, 0]] ∈ O(2)`. -/
@[expose] def witnessRot90 : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by
    exact mem_orthGroup_of_transpose_mul_self (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩
/-- Shifted and rotated 4-landmark planar shape `X = C(1)ᵀ Y R_0ᵀ ∈ ℝ^{4 × 2}_*`. -/
@[expose] def witnessShiftedX : Matrix (Fin 4) (Fin 2) ℝ :=
  (cyclicPermMatrix 4 1)ᵀ * witnessArchetypeY * witnessRot90.1ᵀ

/-- `Y` is centered, has Gram matrix `diag(14, 6)`, and belongs to `noncompactStiefel 4 2`. -/
theorem witnessArchetypeY_centered_and_gram :
    (∀ j : Fin 2, ∑ i : Fin 4, witnessArchetypeY i j = 0) ∧
      witnessArchetypeYᵀ * witnessArchetypeY = Matrix.diagonal ![14, 6] ∧
      witnessArchetypeY ∈ noncompactStiefel 4 2 := by
  have hgram : witnessArchetypeYᵀ * witnessArchetypeY = Matrix.diagonal ![14, 6] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [witnessArchetypeY, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_four]
  refine ⟨fun j ↦ by fin_cases j <;> (simp [witnessArchetypeY, Fin.sum_univ_four]; norm_num),
    hgram, ?_⟩
  rw [mem_noncompactStiefel_iff_transpose_mul_self_mem_spdCone, hgram]
  exact diagonal_mem_spdCone fun j ↦ by fin_cases j <;> norm_num
/-- Every cyclic cross-covariance `L(p)` for `p : Fin 4` lies in `glMatrixSet 2`. -/
theorem witnessCrossCov_mem_glMatrixSet (p : Fin 4) :
    procrustesCrossCov witnessShiftedX witnessArchetypeY (p : ℕ) ∈ glMatrixSet 2 := by
  rw [mem_glMatrixSet_iff_det_ne_zero, procrustesCrossCov_def, Matrix.det_fin_two]
  fin_cases p <;> norm_num [witnessShiftedX, witnessArchetypeY, witnessRot90,
    cyclicPermMatrix_apply, cyclicShiftMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_four, Fin.sum_univ_two]
/-- **Intended-domain `4 × 2` full-rank witness** connected directly to
`separable_cyclic_procrustes_gl_fin_iff` and `separable_cyclic_procrustes_forall_gl_fin_iff`. -/
theorem cyclicProcrustes_fin4_fin2_witness :
    let R_star : Matrix.orthogonalGroup (Fin 2) ℝ := witnessRot90⁻¹
    (∀ p : Fin 4, procrustesCrossCov witnessShiftedX witnessArchetypeY (p : ℕ) ∈ glMatrixSet 2) ∧
    (procrustesCrossCov witnessShiftedX witnessArchetypeY 1).det = 84 ∧
    ‖cyclicPermMatrix 4 1 * witnessShiftedX - witnessArchetypeY * R_star.1‖ = 0 ∧
    (∀ p : Fin 4, ∀ R ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      ‖cyclicPermMatrix 4 ((1 : Fin 4) : ℕ) * witnessShiftedX - witnessArchetypeY * R_star.1‖ ≤
        ‖cyclicPermMatrix 4 (p : ℕ) * witnessShiftedX - witnessArchetypeY * R‖) ∧
    (∀ p : Fin 4,
      Matrix.nuclearNorm (procrustesCrossCov witnessShiftedX witnessArchetypeY (p : ℕ)) ≤
        Matrix.nuclearNorm
          (procrustesCrossCov witnessShiftedX witnessArchetypeY ((1 : Fin 4) : ℕ))) ∧
    R_star.1 = polarOrthogonalFactor
      (procrustesCrossCov witnessShiftedX witnessArchetypeY ((1 : Fin 4) : ℕ))
      (witnessCrossCov_mem_glMatrixSet 1) := by
  intro R_star
  have hC1X : cyclicPermMatrix 4 1 * witnessShiftedX = witnessArchetypeY * witnessRot90.1ᵀ := by
    rw [show cyclicPermMatrix 4 1 * witnessShiftedX =
      (cyclicPermMatrix 4 1 * (cyclicPermMatrix 4 1)ᵀ) * witnessArchetypeY * witnessRot90.1ᵀ by
        simp only [witnessShiftedX, Matrix.mul_assoc],
      cyclicPermMatrix_mul_transpose_self, Matrix.one_mul]
  have hdet : (procrustesCrossCov witnessShiftedX witnessArchetypeY 1).det = 84 := by
    rw [procrustesCrossCov_def, Matrix.det_fin_two]
    norm_num [witnessShiftedX, witnessArchetypeY, witnessRot90, cyclicPermMatrix_apply,
      cyclicShiftMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Fin.sum_univ_two]
  have hzero : ‖cyclicPermMatrix 4 1 * witnessShiftedX - witnessArchetypeY * R_star.1‖ = 0 := by
    rw [hC1X, show R_star.1 = witnessRot90.1ᵀ from rfl, sub_self, norm_zero]
  have hmin : ∀ p : Fin 4, ∀ R ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
      ‖cyclicPermMatrix 4 ((1 : Fin 4) : ℕ) * witnessShiftedX - witnessArchetypeY * R_star.1‖ ≤
        ‖cyclicPermMatrix 4 (p : ℕ) * witnessShiftedX - witnessArchetypeY * R‖ := fun _ _ _ ↦ by
    change ‖cyclicPermMatrix 4 1 * witnessShiftedX - witnessArchetypeY * R_star.1‖ ≤ _
    rw [hzero]; exact norm_nonneg _
  have hthm := (separable_cyclic_procrustes_forall_gl_fin_iff
    witnessShiftedX witnessArchetypeY witnessCrossCov_mem_glMatrixSet 1 R_star.2).mp hmin
  obtain ⟨p_star, hp_star⟩ :=
    exists_nuclearNorm_maximizer_fin (by decide : 0 < 4) witnessShiftedX witnessArchetypeY
  have _hgl := (separable_cyclic_procrustes_gl_fin_iff witnessShiftedX witnessArchetypeY
    p_star hp_star (fun p _ ↦ witnessCrossCov_mem_glMatrixSet p) 1 R_star.2).mp
    fun p R hR ↦ pow_le_pow_left₀ (norm_nonneg _) (hmin p R hR) 2
  exact ⟨witnessCrossCov_mem_glMatrixSet, hdet, hzero, hmin, hthm.1, hthm.2⟩

end NonVacuityWitness

end Papers.arxiv_2410_12994

end
