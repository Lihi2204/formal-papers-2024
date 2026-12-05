module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Kumar, Purnamrita Sarkar, Peter
   Bickel, Derek Bean, "Nonparametric Evaluation of Noisy ICA Solutions", arXiv:2401.08468,
   https://arxiv.org/abs/2401.08468, DOI: https://doi.org/10.52202/079017-4217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Permuted-Diagonal Matrices, Amari Error, and Sequential Pseudo-Euclidean Projections

Matrix-algebraic foundations for noisy Independent Component Analysis (`arXiv:2401.08468`), proved
under standard Lean axioms:

- Permuted-diagonal (monomial) matrices (`IsPermutedDiag`) and their closure, inverse, diagonal
  conjugation, and single-entry column-support characterization.
- Quasi-orthogonalization matrix inversion `(B * diagonal d * Bᵀ)⁻¹`.
- Row-normalized Amari error (`amariError`), nonnegativity, and exact vanishing characterization up
  to permutation and scaling.
- Sequential pseudo-Euclidean column projections (`colNormalizeVec`, `seqDualVec`,
  `seqProjResidual_castLE_mulVec`).

## Main declarations
- `Papers.arxiv_2401_08468.IsPermutedDiag`,
  `Papers.arxiv_2401_08468.isPermutedDiag_of_isUnit_of_col_mul_eq_zero`,
  `Papers.arxiv_2401_08468.mul_diagonal_mul_transpose_inv`.
- `Papers.arxiv_2401_08468.rowNormalize`, `Papers.arxiv_2401_08468.amariCrossScore`,
  `Papers.arxiv_2401_08468.amariError`, `Papers.arxiv_2401_08468.amariError_nonneg`,
  `Papers.arxiv_2401_08468.amariError_eq_zero_iff`.
- `Papers.arxiv_2401_08468.colNormalizeVec`, `Papers.arxiv_2401_08468.seqDualVec`,
  `Papers.arxiv_2401_08468.seqDualVec_colNormalizeVec_eq`,
  `Papers.arxiv_2401_08468.vecMulVec_colNormalizeVec_seqDualVec_mulVec`,
  `Papers.arxiv_2401_08468.seqProjResidual_castLE_mulVec`.

## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`):
  - `\label{theorem:independence_score_correctness}` (matrix identifiability equivalence):
    `IsPermutedDiag`, `isPermutedDiag_of_isUnit_of_col_mul_eq_zero`.
  - `\eqref{eq:amari_error}`: `rowNormalize`, `amariCrossScore`, `amariError`,
    `amariError_nonneg`, `amariError_eq_zero_of_isPermutedDiag`, `amariError_eq_zero_iff`.
  - `\eqref{eq:projectionfirst}`, `\eqref{eq:proj}`, `§A.3`: `colNormalizeVec`, `seqDualVec`,
    `seqDualVec_colNormalizeVec_eq`, `vecMulVec_colNormalizeVec_seqDualVec_mulVec`,
    `seqProjResidual_mulVec_eq_sub`, `seqProjResidual_castLE_mulVec`.

## Source correspondence notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08468

open scoped Matrix RealInnerProductSpace

private lemma permMatrix_apply_real {k : Type*} [DecidableEq k] (π : Equiv.Perm k) (i j : k) :
    π.permMatrix ℝ i j = if j = π i then 1 else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_def, Option.some.injEq, eq_comm]

private lemma isUnit_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) : IsUnit A⁻¹ :=
  ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)⟩, rfl⟩

private lemma exists_ne_zero_row_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (i : n) : ∃ j : n, A i j ≠ 0 := by
  by_contra! h0
  have h1 : (A * A⁻¹) i i = 1 := by
    rw [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  simp [h0] at h1

private lemma exists_ne_zero_col_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (j : n) : ∃ i : n, A i j ≠ 0 := by
  by_contra! h0
  have h1 : (A⁻¹ * A) j j = 1 := by
    rw [Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  simp [h0] at h1

section PermutedDiag

variable {k : Type*} [DecidableEq k]

/-- A square real matrix `D` is *permuted-diagonal* (monomial) if `D i j = d i` when `j = π i` and
`0` otherwise, for some permutation `π : Equiv.Perm k` and weights `d : k → ℝ`. -/
def IsPermutedDiag (D : Matrix k k ℝ) : Prop :=
  ∃ (π : Equiv.Perm k) (d : k → ℝ), D = Matrix.of fun i j ↦ if j = π i then d i else 0

theorem isPermutedDiag_def (D : Matrix k k ℝ) : IsPermutedDiag D =
    (∃ (π : Equiv.Perm k) (d : k → ℝ), D = Matrix.of fun i j ↦ if j = π i then d i else 0) := rfl

@[simp, grind =] theorem isPermutedDiag_iff {D : Matrix k k ℝ} : IsPermutedDiag D ↔
    ∃ (π : Equiv.Perm k) (d : k → ℝ), D = Matrix.of fun i j ↦ if j = π i then d i else 0 := Iff.rfl

/-- Left-multiplying a permutation matrix by `diagonal d` scales row `i` by `d i` at `π i`. -/
theorem diagonal_mul_permMatrix [Fintype k] (d : k → ℝ) (π : Equiv.Perm k) :
    Matrix.diagonal d * π.permMatrix ℝ = Matrix.of fun i j ↦ if j = π i then d i else 0 := by
  ext i j
  rw [Matrix.diagonal_mul, permMatrix_apply_real, Matrix.of_apply, mul_ite, mul_one, mul_zero]

/-- Right-multiplying a permutation matrix by `diagonal d` scales row `i` by `d (π i)` at `π i`. -/
theorem permMatrix_mul_diagonal [Fintype k] (π : Equiv.Perm k) (d : k → ℝ) :
    π.permMatrix ℝ * Matrix.diagonal d = Matrix.of fun i j ↦ if j = π i then d (π i) else 0 := by
  ext i j
  rw [Matrix.mul_diagonal, permMatrix_apply_real, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  by_cases h : j = π i <;> simp [h]

/-- `D` is permuted-diagonal iff `D = diagonal d * π.permMatrix ℝ` for some `π` and `d`. -/
theorem isPermutedDiag_iff_diagonal_mul_permMatrix [Fintype k] {D : Matrix k k ℝ} :
    IsPermutedDiag D ↔ ∃ π d, D = Matrix.diagonal d * Equiv.Perm.permMatrix ℝ π := by
  simp_rw [diagonal_mul_permMatrix, isPermutedDiag_iff]

/-- `D` is permuted-diagonal iff `D = π.permMatrix ℝ * diagonal d` for some `π` and `d`. -/
theorem isPermutedDiag_iff_permMatrix_mul_diagonal [Fintype k] {D : Matrix k k ℝ} :
    IsPermutedDiag D ↔ ∃ π d, D = Equiv.Perm.permMatrix ℝ π * Matrix.diagonal d := by
  rw [isPermutedDiag_iff]
  refine ⟨fun ⟨π, d, h⟩ ↦ ⟨π, d ∘ π.symm, ?_⟩, fun ⟨π, d, h⟩ ↦ ⟨π, d ∘ π, ?_⟩⟩
  · subst h; rw [permMatrix_mul_diagonal]; ext i j; simp
  · subst h; rw [permMatrix_mul_diagonal]; rfl

/-- The identity matrix is permuted-diagonal. -/
theorem isPermutedDiag_one : IsPermutedDiag (1 : Matrix k k ℝ) :=
  ⟨1, fun _ ↦ 1, Matrix.ext fun i j ↦ by simp [Matrix.one_apply, eq_comm]⟩

/-- The zero matrix is permuted-diagonal. -/
theorem isPermutedDiag_zero : IsPermutedDiag (0 : Matrix k k ℝ) :=
  ⟨1, fun _ ↦ 0, Matrix.ext fun i j ↦ by by_cases h : j = i <;> simp [h]⟩

/-- Every diagonal matrix is permuted-diagonal. -/
theorem isPermutedDiag_diagonal (d : k → ℝ) : IsPermutedDiag (Matrix.diagonal d) :=
  ⟨1, d, Matrix.ext fun i j ↦ by simp [Matrix.diagonal_apply, eq_comm]⟩

/-- Every permutation matrix is permuted-diagonal. -/
theorem isPermutedDiag_permMatrix (π : Equiv.Perm k) : IsPermutedDiag (π.permMatrix ℝ) :=
  ⟨π, fun _ ↦ 1, Matrix.ext fun i j ↦ permMatrix_apply_real π i j⟩

/-- The transpose of a permuted-diagonal matrix is permuted-diagonal. -/
theorem IsPermutedDiag.transpose {D : Matrix k k ℝ} (hD : IsPermutedDiag D) :
    IsPermutedDiag Dᵀ := by
  rcases hD with ⟨π, d, rfl⟩
  refine ⟨π⁻¹, fun i ↦ d (π⁻¹ i), Matrix.ext fun i j ↦ ?_⟩
  simp only [Matrix.transpose_apply, Matrix.of_apply, Equiv.Perm.inv_def]
  by_cases h : j = π.symm i
  · subst h; simp
  · have h' : i ≠ π j := fun hi ↦ h (by rw [hi, π.symm_apply_apply])
    simp [h, h']

/-- The product of two permuted-diagonal matrices is permuted-diagonal. -/
theorem IsPermutedDiag.mul [Fintype k] {D₁ D₂ : Matrix k k ℝ}
    (hD₁ : IsPermutedDiag D₁) (hD₂ : IsPermutedDiag D₂) : IsPermutedDiag (D₁ * D₂) := by
  rcases hD₁ with ⟨π₁, d₁, rfl⟩
  rcases hD₂ with ⟨π₂, d₂, rfl⟩
  refine ⟨π₂ * π₁, fun i ↦ d₁ i * d₂ (π₁ i), Matrix.ext fun i j ↦ ?_⟩
  rw [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_eq_single (π₁ i)]
  · simp only [Matrix.of_apply, ↓reduceIte, Equiv.Perm.mul_apply, mul_ite, mul_zero]
    by_cases hj : j = π₂ (π₁ i) <;> simp [hj]
  · intro l hl; simp [hl]

/-- An invertible permuted-diagonal matrix has nonzero weights in `diagonal d * π.permMatrix`. -/
theorem IsPermutedDiag.exists_nonzero_weights [Fintype k] {D : Matrix k k ℝ}
    (hD : IsPermutedDiag D) (hu : IsUnit D) :
    ∃ (π : Equiv.Perm k) (d : k → ℝ), (∀ i, d i ≠ 0) ∧ D = Matrix.diagonal d * π.permMatrix ℝ := by
  obtain ⟨π, d, rfl⟩ := isPermutedDiag_iff_diagonal_mul_permMatrix.mp hD
  refine ⟨π, d, fun i hi ↦ ?_, rfl⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) hi,
    zero_mul] at hdet
  exact not_isUnit_zero hdet

/-- The inverse of an invertible permuted-diagonal matrix is permuted-diagonal. -/
theorem IsPermutedDiag.inv [Fintype k] {D : Matrix k k ℝ}
    (hD : IsPermutedDiag D) (hu : IsUnit D) : IsPermutedDiag D⁻¹ := by
  obtain ⟨π, d, hd, rfl⟩ := hD.exists_nonzero_weights hu
  have hinv : (Matrix.diagonal d * π.permMatrix ℝ)⁻¹ =
      (π⁻¹).permMatrix ℝ * Matrix.diagonal (fun i ↦ (d i)⁻¹) := Matrix.inv_eq_right_inv (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (π.permMatrix ℝ), ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [hij])
  rw [hinv]
  exact (isPermutedDiag_permMatrix π⁻¹).mul (isPermutedDiag_diagonal _)

/-- If `D` is permuted-diagonal, then `D * diagonal a * Dᵀ` is diagonal for every `a : k → ℝ`. -/
theorem IsPermutedDiag.exists_mul_diagonal_mul_transpose_eq_diagonal [Fintype k]
    {D : Matrix k k ℝ} (hD : IsPermutedDiag D) (a : k → ℝ) :
    ∃ b : k → ℝ, D * Matrix.diagonal a * Dᵀ = Matrix.diagonal b := by
  rcases hD with ⟨π, d, rfl⟩
  refine ⟨fun i ↦ (d i) ^ 2 * a (π i), Matrix.ext fun i j ↦ ?_⟩
  rw [Matrix.mul_apply, Fintype.sum_eq_single (π i)]
  · simp only [Matrix.mul_diagonal, Matrix.of_apply, ↓reduceIte, Matrix.transpose_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Matrix.diagonal_apply_eq]; ring
    · have hπ : π i ≠ π j := fun h ↦ hij (π.injective h)
      simp [hij, hπ]
  · intro l hl; simp [Matrix.mul_diagonal, hl]

/-- Column-support characterization: if `M` is invertible and every column contains at most one
nonzero entry (`r ≠ r' → M r m * M r' m = 0`), then `M` is permuted-diagonal. -/
theorem isPermutedDiag_of_isUnit_of_col_mul_eq_zero [Fintype k] {M : Matrix k k ℝ}
    (hu : IsUnit M) (hcol : ∀ m r r' : k, r ≠ r' → M r m * M r' m = 0) : IsPermutedDiag M := by
  classical
  have hcol_ex := exists_ne_zero_col_of_isUnit hu
  let f : k → k := fun m ↦ Classical.choose (hcol_ex m)
  have hf_uniq : ∀ m r : k, M r m ≠ 0 → r = f m := fun m r hr ↦ by
    by_contra hne
    exact mul_ne_zero hr (Classical.choose_spec (hcol_ex m)) (hcol m r (f m) hne)
  have hf_surj : Function.Surjective f := fun r ↦
    let ⟨m, hm⟩ := exists_ne_zero_row_of_isUnit hu r; ⟨m, (hf_uniq m r hm).symm⟩
  let σ : Equiv.Perm k := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf_surj)
  refine ⟨σ.symm, fun i ↦ M i (σ.symm i), Matrix.ext fun i j ↦ ?_⟩
  rw [Matrix.of_apply]
  by_cases h : j = σ.symm i
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    by_contra hM
    have hσ : σ j = i := (hf_uniq j i hM).symm
    exact h (by rw [← hσ, σ.symm_apply_apply])

end PermutedDiag

section QuasiOrthogonalization

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Inverse formula `(B * diagonal d * Bᵀ)⁻¹ = (Bᵀ)⁻¹ * diagonal d⁻¹ * B⁻¹` when `∀ i, d i ≠ 0`. -/
theorem mul_diagonal_mul_transpose_inv (B : Matrix k k ℝ) {d : k → ℝ} (hd : ∀ i, d i ≠ 0) :
    (B * Matrix.diagonal d * Bᵀ)⁻¹ = (Bᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (d i)⁻¹) * B⁻¹ := by
  have hdiag_inv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal]; ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hd i)]
      · simp [hij])
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hdiag_inv, Matrix.mul_assoc]

/-- Left-multiplying `(B * diagonal d * Bᵀ)⁻¹` by `Bᵀ` yields `diagonal d⁻¹ * B⁻¹`. -/
theorem transpose_mul_mul_diagonal_mul_transpose_inv {B : Matrix k k ℝ} {d : k → ℝ}
    (hB : IsUnit B) (hd : ∀ i, d i ≠ 0) :
    Bᵀ * (B * Matrix.diagonal d * Bᵀ)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) * B⁻¹ := by
  have hBT_det : IsUnit Bᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det B).mp hB
  rw [mul_diagonal_mul_transpose_inv B hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv Bᵀ hBT_det, Matrix.one_mul]

end QuasiOrthogonalization

section AmariError

/-- Row-wise Euclidean normalization of a square matrix `A`. -/
noncomputable def rowNormalize {k : Type*} [Fintype k] (A : Matrix k k ℝ) : Matrix k k ℝ :=
  Matrix.of fun i j ↦ A i j / √(∑ l, (A i l) ^ 2)

theorem rowNormalize_def {k : Type*} [Fintype k] (A : Matrix k k ℝ) :
    rowNormalize A = Matrix.of fun i j ↦ A i j / √(∑ l, (A i l) ^ 2) := rfl

@[simp, grind =] theorem rowNormalize_apply {k : Type*} [Fintype k] (A : Matrix k k ℝ) (i j : k) :
    rowNormalize A i j = A i j / √(∑ l, (A i l) ^ 2) := rfl

private lemma rowNormalize_eq_diagonal_mul {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℝ) :
    rowNormalize A = Matrix.diagonal (fun i ↦ (√(∑ l, (A i l) ^ 2))⁻¹) * A := by
  ext i j; rw [rowNormalize_apply, Matrix.diagonal_mul, div_eq_inv_mul]

private lemma isUnit_rowNormalize {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    (hA : IsUnit A) : IsUnit (rowNormalize A) := by
  rw [rowNormalize_eq_diagonal_mul]
  refine IsUnit.mul (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ ?_)) hA
  obtain ⟨l₀, hl₀⟩ := exists_ne_zero_row_of_isUnit hA i
  have hpos := lt_of_lt_of_le (sq_pos_of_ne_zero hl₀)
    (Finset.single_le_sum (fun l _ ↦ sq_nonneg (A i l)) (Finset.mem_univ l₀))
  exact Ne.isUnit (inv_ne_zero (ne_of_gt (Real.sqrt_pos_of_pos hpos)))

/-- Raw Amari cross-talk score of `W : Matrix (Fin k) (Fin k) ℝ` (`0` when `k = 0`). -/
noncomputable def amariCrossScore {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  if k = 0 then 0 else (k : ℝ)⁻¹ * ((∑ i, (∑ j, |W i j|) / sSup ((fun j ↦ |W i j|) '' Set.univ)) +
    (∑ j, (∑ i, |W i j|) / sSup ((fun i ↦ |W i j|) '' Set.univ))) - 2

theorem amariCrossScore_def {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) : amariCrossScore W =
    if k = 0 then 0 else (k : ℝ)⁻¹ * ((∑ i, (∑ j, |W i j|) / sSup ((fun j ↦ |W i j|) '' Set.univ)) +
      (∑ j, (∑ i, |W i j|) / sSup ((fun i ↦ |W i j|) '' Set.univ))) - 2 := rfl

@[simp, grind =] theorem amariCrossScore_zero (W : Matrix (Fin 0) (Fin 0) ℝ) :
    amariCrossScore W = 0 := rfl

/-- Formula for `amariCrossScore` in positive dimension `k ≠ 0`. -/
theorem amariCrossScore_of_ne_zero {k : ℕ} (hk : k ≠ 0) (W : Matrix (Fin k) (Fin k) ℝ) :
    amariCrossScore W = (k : ℝ)⁻¹ * ((∑ i, (∑ j, |W i j|) / sSup ((fun j ↦ |W i j|) '' Set.univ)) +
      (∑ j, (∑ i, |W i j|) / sSup ((fun i ↦ |W i j|) '' Set.univ))) - 2 := by
  rw [amariCrossScore_def, ite_eq_right hk]

/-- The Amari error `d_{BHat, B}` on `rowNormalize BHat⁻¹ * (rowNormalize B⁻¹)⁻¹`. -/
noncomputable def amariError {k : ℕ} (BHat B : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  amariCrossScore (rowNormalize BHat⁻¹ * (rowNormalize B⁻¹)⁻¹)

theorem amariError_def {k : ℕ} (BHat B : Matrix (Fin k) (Fin k) ℝ) :
    amariError BHat B = amariCrossScore (rowNormalize BHat⁻¹ * (rowNormalize B⁻¹)⁻¹) := rfl

private lemma sSup_univ_image_eq_max {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ) :
    ∃ j₀ : Fin k, sSup (f '' Set.univ) = f j₀ ∧ ∀ j : Fin k, f j ≤ f j₀ := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
    have : NeZero k := ⟨by omega⟩; exact Finset.univ_nonempty
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ f hne
  refine ⟨j₀, le_antisymm ?_ (le_csSup (Set.toFinite _).bddAbove ⟨j₀, trivial, rfl⟩),
    fun j ↦ hj₀ j (Finset.mem_univ j)⟩
  refine csSup_le ⟨f j₀, ⟨j₀, trivial, rfl⟩⟩ ?_
  rintro _ ⟨j, -, rfl⟩; exact hj₀ j (Finset.mem_univ j)

private lemma one_le_sum_abs_div_sSup {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℝ} (hnz : ∃ j, f j ≠ 0) :
    1 ≤ (∑ j, |f j|) / sSup ((fun j ↦ |f j|) '' Set.univ) := by
  obtain ⟨j₀, hsup, hmax⟩ := sSup_univ_image_eq_max hk (fun j ↦ |f j|)
  obtain ⟨j₁, hj₁⟩ := hnz
  rw [hsup, one_le_div (lt_of_lt_of_le (abs_pos.mpr hj₁) (hmax j₁))]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_univ j₀)

/-- `amariCrossScore W` is nonnegative when `1 ≤ k` and every row and column of `W` is nonzero. -/
theorem amariCrossScore_nonneg {k : ℕ} (hk : 1 ≤ k) {W : Matrix (Fin k) (Fin k) ℝ}
    (hrow : ∀ i, ∃ j, W i j ≠ 0) (hcol : ∀ j, ∃ i, W i j ≠ 0) : 0 ≤ amariCrossScore W := by
  have hk0 : k ≠ 0 := by omega
  rw [amariCrossScore_of_ne_zero hk0]
  have hsum1 : (k : ℝ) ≤ ∑ i, (∑ j, |W i j|) / sSup ((fun j ↦ |W i j|) '' Set.univ) := by
    calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ one_le_sum_abs_div_sSup hk (hrow i)
  have hsum2 : (k : ℝ) ≤ ∑ j, (∑ i, |W i j|) / sSup ((fun i ↦ |W i j|) '' Set.univ) := by
    calc (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ one_le_sum_abs_div_sSup hk (hcol j)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (inv_nonneg.mpr hk_pos.le)
  have htwo : (k : ℝ)⁻¹ * ((k : ℝ) + (k : ℝ)) = 2 := by field_simp; ring
  linarith

private lemma sum_abs_div_sSup_eq_one_of_single {k : ℕ} (hk : 1 ≤ k) (j₀ : Fin k) {c : ℝ}
    (hc : c ≠ 0) (f : Fin k → ℝ) (hf : ∀ j, f j = if j = j₀ then c else 0) :
    (∑ j, |f j|) / sSup ((fun j ↦ |f j|) '' Set.univ) = 1 := by
  have hsum : ∑ j : Fin k, |f j| = |c| := by
    rw [Fintype.sum_eq_single j₀ (fun j hj ↦ by simp [hf j, hj])]; simp [hf j₀]
  obtain ⟨j₁, hsup, hmax⟩ := sSup_univ_image_eq_max hk (fun j ↦ |f j|)
  have hle1 : |c| ≤ |f j₁| := by simpa [hf j₀] using hmax j₀
  have hle2 : |f j₁| ≤ |c| := by rw [hf j₁]; split_ifs <;> simp
  rw [hsum, hsup, le_antisymm hle2 hle1, div_self (abs_ne_zero.mpr hc)]

/-- `amariCrossScore W = 0` for every invertible permuted-diagonal matrix `W` when `1 ≤ k`. -/
theorem amariCrossScore_eq_zero_of_isPermutedDiag {k : ℕ} (hk : 1 ≤ k)
    {W : Matrix (Fin k) (Fin k) ℝ} (hu : IsUnit W) (hW : IsPermutedDiag W) :
    amariCrossScore W = 0 := by
  have hk0 : k ≠ 0 := by omega
  rw [amariCrossScore_of_ne_zero hk0]
  obtain ⟨π, d, hd, hWeq⟩ := hW.exists_nonzero_weights hu
  rw [diagonal_mul_permMatrix] at hWeq; subst hWeq
  have hrow_one : ∀ i : Fin k,
      (∑ j, |(Matrix.of fun r c ↦ if c = π r then d r else 0) i j|) /
        sSup ((fun j ↦ |(Matrix.of fun r c ↦ if c = π r then d r else 0) i j|) '' Set.univ) = 1 :=
    fun i ↦ sum_abs_div_sSup_eq_one_of_single hk (π i) (hd i) _ fun _ ↦ rfl
  have hcol_one : ∀ j : Fin k, (∑ i, |(Matrix.of fun r c ↦ if c = π r then d r else 0) i j|) /
        sSup ((fun i ↦ |(Matrix.of fun r c ↦ if c = π r then d r else 0) i j|) '' Set.univ) = 1 :=
    fun j ↦ sum_abs_div_sSup_eq_one_of_single hk (π.symm j) (hd (π.symm j)) _ fun i ↦ by
      simp only [Matrix.of_apply]
      by_cases h : i = π.symm j
      · subst h; simp
      · have hji : j ≠ π i := fun h' ↦ h (by rw [h', π.symm_apply_apply])
        simp [h, hji]
  simp only [hrow_one, hcol_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  field_simp; norm_num

private lemma mul_eq_zero_of_sum_abs_div_sSup_eq_one {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℝ}
    (hnz : ∃ i, f i ≠ 0) (heq : (∑ i, |f i|) / sSup ((fun i ↦ |f i|) '' Set.univ) = 1)
    {r r' : Fin k} (hrr' : r ≠ r') : f r * f r' = 0 := by
  obtain ⟨i₀, hsup, hmax⟩ := sSup_univ_image_eq_max hk (fun i ↦ |f i|)
  obtain ⟨i₁, hi₁⟩ := hnz
  have hpos : 0 < |f i₀| := lt_of_lt_of_le (abs_pos.mpr hi₁) (hmax i₁)
  rw [hsup, div_eq_one_iff_eq hpos.ne'] at heq
  have hrest : ∑ i ∈ Finset.univ.erase i₀, |f i| = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ |f i|) (Finset.mem_univ i₀)
    linarith
  have hzero : ∀ i ≠ i₀, f i = 0 := fun i hi ↦ abs_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ abs_nonneg (f l)).mp hrest i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  by_cases hr : r = i₀
  · subst hr; rw [hzero r' hrr'.symm, mul_zero]
  · rw [hzero r hr, zero_mul]

/-- For an invertible `k × k` matrix `W` (`1 ≤ k`), `amariCrossScore W = 0` iff `W` is
permuted-diagonal. -/
theorem amariCrossScore_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) {W : Matrix (Fin k) (Fin k) ℝ}
    (hu : IsUnit W) : amariCrossScore W = 0 ↔ IsPermutedDiag W := by
  refine ⟨fun hz ↦ ?_, amariCrossScore_eq_zero_of_isPermutedDiag hk hu⟩
  have hk0 : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  rw [amariCrossScore_of_ne_zero hk0] at hz
  have hrow_ge : ∀ i : Fin k,
      1 ≤ (∑ j, |W i j|) / sSup ((fun j ↦ |W i j|) '' Set.univ) :=
    fun i ↦ one_le_sum_abs_div_sSup hk (exists_ne_zero_row_of_isUnit hu i)
  have hcol_ge : ∀ j : Fin k,
      1 ≤ (∑ i, |W i j|) / sSup ((fun i ↦ |W i j|) '' Set.univ) :=
    fun j ↦ one_le_sum_abs_div_sSup hk (exists_ne_zero_col_of_isUnit hu j)
  have hsum_row : (k : ℝ) ≤ ∑ i, (∑ j, |W i j|) / sSup ((fun j ↦ |W i j|) '' Set.univ) := by
    calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hrow_ge i
  have hsum_col : (k : ℝ) ≤ ∑ j, (∑ i, |W i j|) / sSup ((fun i ↦ |W i j|) '' Set.univ) := by
    calc (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hcol_ge j
  have htot : (∑ i, (∑ j, |W i j|) / sSup ((fun j ↦ |W i j|) '' Set.univ)) +
      (∑ j, (∑ i, |W i j|) / sSup ((fun i ↦ |W i j|) '' Set.univ)) = 2 * (k : ℝ) := by
    have hz' : (k : ℝ)⁻¹ * ((∑ i, (∑ j, |W i j|) / sSup ((fun j ↦ |W i j|) '' Set.univ)) +
        (∑ j, (∑ i, |W i j|) / sSup ((fun i ↦ |W i j|) '' Set.univ))) = 2 := by linarith
    have hmul := congrArg ((k : ℝ) * ·) hz'
    rwa [← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul, mul_comm (k : ℝ) 2] at hmul
  have hcol_sum_eq : ∑ j, ((∑ i, |W i j|) / sSup ((fun i ↦ |W i j|) '' Set.univ) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    linarith
  have hcol_one : ∀ j : Fin k,
      (∑ i, |W i j|) / sSup ((fun i ↦ |W i j|) '' Set.univ) = 1 := fun j ↦ by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sub_nonneg.mpr (hcol_ge m)).mp
      hcol_sum_eq j (Finset.mem_univ j)
    linarith
  exact isPermutedDiag_of_isUnit_of_col_mul_eq_zero hu fun m r r' hrr' ↦
    mul_eq_zero_of_sum_abs_div_sSup_eq_one hk (exists_ne_zero_col_of_isUnit hu m) (hcol_one m) hrr'

/-- `amariError BHat B` is nonnegative for invertible `BHat` and `B` when `1 ≤ k`. -/
theorem amariError_nonneg {k : ℕ} (hk : 1 ≤ k) {BHat B : Matrix (Fin k) (Fin k) ℝ}
    (hBHat : IsUnit BHat) (hB : IsUnit B) : 0 ≤ amariError BHat B := by
  rw [amariError_def]
  have hW := (isUnit_rowNormalize (isUnit_nonsing_inv hBHat)).mul
    (isUnit_nonsing_inv (isUnit_rowNormalize (isUnit_nonsing_inv hB)))
  exact amariCrossScore_nonneg hk (exists_ne_zero_row_of_isUnit hW)
    (exists_ne_zero_col_of_isUnit hW)

/-- `amariError BHat B = 0` when `BHat⁻¹ = D * B⁻¹` for an invertible permuted-diagonal `D`. -/
theorem amariError_eq_zero_of_isPermutedDiag {k : ℕ} (hk : 1 ≤ k)
    {BHat B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B) (hBHat : IsUnit BHat)
    (hD : ∃ D : Matrix (Fin k) (Fin k) ℝ, IsUnit D ∧ IsPermutedDiag D ∧ BHat⁻¹ = D * B⁻¹) :
    amariError BHat B = 0 := by
  rw [amariError_def]
  have hW_unit := (isUnit_rowNormalize (isUnit_nonsing_inv hBHat)).mul
    (isUnit_nonsing_inv (isUnit_rowNormalize (isUnit_nonsing_inv hB)))
  obtain ⟨D, hD_unit, hD_perm, hBHat_inv⟩ := hD
  apply amariCrossScore_eq_zero_of_isPermutedDiag hk hW_unit
  have hB_det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  let r₁ : Fin k → ℝ := fun i ↦ (√(∑ l, ((D * B⁻¹) i l) ^ 2))⁻¹
  let r₂ : Fin k → ℝ := fun i ↦ (√(∑ l, (B⁻¹ i l) ^ 2))⁻¹
  have hr₂_unit : IsUnit (Matrix.diagonal r₂) := by
    have hnorm := isUnit_rowNormalize (isUnit_nonsing_inv hB)
    rw [rowNormalize_eq_diagonal_mul] at hnorm
    exact isUnit_of_mul_isUnit_left hnorm
  have hEq : rowNormalize BHat⁻¹ * (rowNormalize B⁻¹)⁻¹ =
      Matrix.diagonal r₁ * (D⁻¹)⁻¹ * (Matrix.diagonal r₂)⁻¹ := by
    rw [Matrix.nonsing_inv_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD_unit), hBHat_inv,
      rowNormalize_eq_diagonal_mul (D * B⁻¹), rowNormalize_eq_diagonal_mul B⁻¹,
      Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv B hB_det]
    change Matrix.diagonal r₁ * (D * B⁻¹) * (B * (Matrix.diagonal r₂)⁻¹) = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B⁻¹, Matrix.nonsing_inv_mul B hB_det, Matrix.one_mul]
  rw [hEq]
  exact ((isPermutedDiag_diagonal r₁).mul
    ((hD_perm.inv hD_unit).inv (isUnit_nonsing_inv hD_unit))).mul
    ((isPermutedDiag_diagonal r₂).inv hr₂_unit)

/-- Exact vanishing characterization of Amari error: for invertible `BHat` and `B` (`1 ≤ k`),
`amariError BHat B = 0` iff `BHat⁻¹ = D * B⁻¹` for an invertible permuted-diagonal `D`. -/
theorem amariError_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) {BHat B : Matrix (Fin k) (Fin k) ℝ}
    (hB : IsUnit B) (hBHat : IsUnit BHat) :
    amariError BHat B = 0 ↔
      ∃ D : Matrix (Fin k) (Fin k) ℝ, IsUnit D ∧ IsPermutedDiag D ∧ BHat⁻¹ = D * B⁻¹ := by
  refine ⟨fun hz ↦ ?_, amariError_eq_zero_of_isPermutedDiag hk hB hBHat⟩
  have hRN₁ := isUnit_rowNormalize (isUnit_nonsing_inv hBHat)
  have hRN₂ := isUnit_rowNormalize (isUnit_nonsing_inv hB)
  have hW_unit := hRN₁.mul (isUnit_nonsing_inv hRN₂)
  rw [amariError_def, amariCrossScore_eq_zero_iff hk hW_unit] at hz
  let r₁ : Fin k → ℝ := fun i ↦ (√(∑ l, (BHat⁻¹ i l) ^ 2))⁻¹
  let r₂ : Fin k → ℝ := fun i ↦ (√(∑ l, (B⁻¹ i l) ^ 2))⁻¹
  have hr₁_unit : IsUnit (Matrix.diagonal r₁) := by
    rw [rowNormalize_eq_diagonal_mul] at hRN₁; exact isUnit_of_mul_isUnit_left hRN₁
  let W := rowNormalize BHat⁻¹ * (rowNormalize B⁻¹)⁻¹
  refine ⟨(Matrix.diagonal r₁)⁻¹ * W * Matrix.diagonal r₂, ?_, ?_, ?_⟩
  · have hr₂_unit : IsUnit (Matrix.diagonal r₂) := by
      rw [rowNormalize_eq_diagonal_mul] at hRN₂; exact isUnit_of_mul_isUnit_left hRN₂
    exact ((isUnit_nonsing_inv hr₁_unit).mul hW_unit).mul hr₂_unit
  · exact (((isPermutedDiag_diagonal r₁).inv hr₁_unit).mul hz).mul (isPermutedDiag_diagonal r₂)
  · have hr₁_det := (Matrix.isUnit_iff_isUnit_det _).mp hr₁_unit
    have hRN₂_det := (Matrix.isUnit_iff_isUnit_det _).mp hRN₂
    have hRN₂_eq : rowNormalize B⁻¹ = Matrix.diagonal r₂ * B⁻¹ :=
      rowNormalize_eq_diagonal_mul B⁻¹
    calc BHat⁻¹
      _ = (Matrix.diagonal r₁)⁻¹ * (Matrix.diagonal r₁ * BHat⁻¹) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hr₁_det, Matrix.one_mul]
      _ = (Matrix.diagonal r₁)⁻¹ * (W * rowNormalize B⁻¹) := by
        rw [← rowNormalize_eq_diagonal_mul BHat⁻¹]
        simp only [W, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRN₂_det, Matrix.mul_one]
      _ = ((Matrix.diagonal r₁)⁻¹ * W * Matrix.diagonal r₂) * B⁻¹ := by
        rw [hRN₂_eq]; simp only [Matrix.mul_assoc]

end AmariError

section SequentialProjections

variable {k ℓ : ℕ}

/-- Normalized `j`-th column `B(:, j) / ‖B(:, j)‖` of a square matrix `B` in `ℓ²`. -/
noncomputable def colNormalizeVec (B : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) : Fin k → ℝ :=
  (‖WithLp.toLp 2 (fun i ↦ B i j)‖)⁻¹ • (fun i ↦ B i j)

theorem colNormalizeVec_def (B : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    colNormalizeVec B j = (‖WithLp.toLp 2 (fun i ↦ B i j)‖)⁻¹ • (fun i ↦ B i j) := rfl

@[simp, grind =] theorem colNormalizeVec_apply (B : Matrix (Fin k) (Fin k) ℝ) (j i : Fin k) :
    colNormalizeVec B j i = (‖WithLp.toLp 2 (fun r ↦ B r j)‖)⁻¹ * B i j := rfl

/-- Pseudo-Euclidean dual vector `(u ⬝ᵥ (C⁻¹ *ᵥ u))⁻¹ • (C⁻¹ *ᵥ u)`. -/
noncomputable def seqDualVec (C : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) : Fin k → ℝ :=
  (u ⬝ᵥ (C⁻¹ *ᵥ u))⁻¹ • (C⁻¹ *ᵥ u)

theorem seqDualVec_def (C : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) :
    seqDualVec C u = (u ⬝ᵥ (C⁻¹ *ᵥ u))⁻¹ • (C⁻¹ *ᵥ u) := rfl

@[simp, grind =]
theorem seqDualVec_apply (C : Matrix (Fin k) (Fin k) ℝ) (u : Fin k → ℝ) (i : Fin k) :
    seqDualVec C u i = (u ⬝ᵥ (C⁻¹ *ᵥ u))⁻¹ * (C⁻¹ *ᵥ u) i := rfl

/-- Rescaling `u` by `c ≠ 0` scales `seqDualVec C u` by `c⁻¹`. -/
theorem seqDualVec_smul (C : Matrix (Fin k) (Fin k) ℝ) {c : ℝ} (hc : c ≠ 0) (u : Fin k → ℝ) :
    seqDualVec C (c • u) = c⁻¹ • seqDualVec C u := by
  rw [seqDualVec_def, seqDualVec_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_smul, smul_smul]
  congr 1; field_simp

private lemma col_norm_ne_zero {B : Matrix (Fin k) (Fin k) ℝ} (hB : IsUnit B) (j : Fin k) :
    ‖WithLp.toLp 2 (fun i ↦ B i j)‖ ≠ 0 := by
  rw [ne_eq, norm_eq_zero, WithLp.toLp_eq_zero]
  intro hzero
  obtain ⟨i, hi⟩ := exists_ne_zero_col_of_isUnit hB j
  exact hi (congr_fun hzero i)

/-- Intermediate pseudo-Euclidean dual-row identity `v^{(j)} = (‖B_j‖ / (e_j ⬝ᵥ D⁻¹ e_j)) •
(Bᵀ)⁻¹ D⁻¹ e_j`. -/
theorem seqDualVec_colNormalizeVec_eq_div {B : Matrix (Fin k) (Fin k) ℝ} {d : Fin k → ℝ}
    (hB : IsUnit B) (hd : ∀ i, d i ≠ 0) (j : Fin k) :
    seqDualVec (B * Matrix.diagonal d * Bᵀ) (colNormalizeVec B j) =
      (‖WithLp.toLp 2 (fun i ↦ B i j)‖ /
        (Pi.single j (1 : ℝ) ⬝ᵥ (Matrix.diagonal (fun i ↦ (d i)⁻¹) *ᵥ Pi.single j 1))) •
        ((Bᵀ)⁻¹ *ᵥ (Matrix.diagonal (fun i ↦ (d i)⁻¹) *ᵥ Pi.single j 1)) := by
  have hn := col_norm_ne_zero hB j
  have hB_det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hBT_det : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  rw [colNormalizeVec_def, seqDualVec_smul _ (inv_ne_zero hn), inv_inv,
    show (fun i ↦ B i j) = B *ᵥ Pi.single j 1 by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply],
    seqDualVec_def]
  have hCu : (B * Matrix.diagonal d * Bᵀ)⁻¹ *ᵥ (B *ᵥ Pi.single j 1) =
      (Bᵀ)⁻¹ *ᵥ (Matrix.diagonal (fun i ↦ (d i)⁻¹) *ᵥ Pi.single j 1) := by
    rw [mul_diagonal_mul_transpose_inv B hd, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul B hB_det, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hdot : (B *ᵥ Pi.single j 1) ⬝ᵥ
      ((Bᵀ)⁻¹ *ᵥ (Matrix.diagonal (fun i ↦ (d i)⁻¹) *ᵥ Pi.single j 1)) =
      Pi.single j (1 : ℝ) ⬝ᵥ (Matrix.diagonal (fun i ↦ (d i)⁻¹) *ᵥ Pi.single j 1) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bᵀ hBT_det, Matrix.one_mulVec, dotProduct_comm]
  rw [hCu, hdot, smul_smul, div_eq_mul_inv]

/-- Simplified pseudo-Euclidean dual-row identity `v^{(j)} = ‖B_j‖ • (Bᵀ)⁻¹ e_j`. -/
theorem seqDualVec_colNormalizeVec_eq {B : Matrix (Fin k) (Fin k) ℝ} {d : Fin k → ℝ}
    (hB : IsUnit B) (hd : ∀ i, d i ≠ 0) (j : Fin k) :
    seqDualVec (B * Matrix.diagonal d * Bᵀ) (colNormalizeVec B j) =
      ‖WithLp.toLp 2 (fun i ↦ B i j)‖ • ((Bᵀ)⁻¹ *ᵥ Pi.single j 1) := by
  rw [seqDualVec_colNormalizeVec_eq_div hB hd j]
  have hdiag : Matrix.diagonal (fun i ↦ (d i)⁻¹) *ᵥ Pi.single j (1 : ℝ) =
      (d j)⁻¹ • Pi.single j 1 := by
    ext i; rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, dotProduct_smul, single_dotProduct, Pi.single_eq_same, mul_one, smul_eq_mul, mul_one,
    Matrix.mulVec_smul, smul_smul]
  congr 1; have hdj := hd j; field_simp

/-- Single-column rank-one projection identity `vecMulVec u v *ᵥ (B *ᵥ z + g) = z j • B_j +
vecMulVec u v *ᵥ g`. -/
theorem vecMulVec_colNormalizeVec_seqDualVec_mulVec {B : Matrix (Fin k) (Fin k) ℝ}
    {d : Fin k → ℝ} (hB : IsUnit B) (hd : ∀ i, d i ≠ 0) (j : Fin k) (z g : Fin k → ℝ) :
    Matrix.vecMulVec (colNormalizeVec B j)
        (seqDualVec (B * Matrix.diagonal d * Bᵀ) (colNormalizeVec B j)) *ᵥ (B *ᵥ z + g) =
      z j • (fun i ↦ B i j) + Matrix.vecMulVec (colNormalizeVec B j)
          (seqDualVec (B * Matrix.diagonal d * Bᵀ) (colNormalizeVec B j)) *ᵥ g := by
  rw [Matrix.mulVec_add]; congr 1
  have hvecMulVec : ∀ (u v w : Fin k → ℝ), Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u :=
    fun u v w ↦ funext fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hvecMulVec, seqDualVec_colNormalizeVec_eq hB hd j, smul_dotProduct, Matrix.dotProduct_mulVec]
  have hBT_det : IsUnit Bᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det B).mp hB
  rw [show ((Bᵀ)⁻¹ *ᵥ Pi.single j (1 : ℝ)) ᵥ* B = Pi.single j 1 by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bᵀ hBT_det,
        Matrix.one_mulVec],
    single_dotProduct, one_mul, colNormalizeVec_def, smul_eq_mul, smul_smul]
  have hn := col_norm_ne_zero hB j
  rw [show ‖WithLp.toLp 2 (fun i ↦ B i j)‖ * z j * ‖WithLp.toLp 2 (fun i ↦ B i j)‖⁻¹ = z j by
    field_simp]

/-- Sequential residual projection identity for `ℓ` columns indexed by `σ : Fin ℓ → Fin k`. -/
theorem seqProjResidual_mulVec_eq_sub {B : Matrix (Fin k) (Fin k) ℝ} {d : Fin k → ℝ}
    (hB : IsUnit B) (hd : ∀ i, d i ≠ 0) (σ : Fin ℓ → Fin k) (z g : Fin k → ℝ) :
    let C := B * Matrix.diagonal d * Bᵀ
    let U : Matrix (Fin k) (Fin ℓ) ℝ := Matrix.of fun i r ↦ colNormalizeVec B (σ r) i
    let V : Matrix (Fin ℓ) (Fin k) ℝ := Matrix.of fun r m ↦ seqDualVec C (colNormalizeVec B (σ r)) m
    (1 - U * V) *ᵥ (B *ᵥ z + g) = (∑ i : Fin k, z i • (fun m ↦ B m i) -
        ∑ r : Fin ℓ, z (σ r) • (fun m ↦ B m (σ r))) + (1 - U * V) *ᵥ g := by
  intro C U V
  rw [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec,
    show U * V = ∑ r : Fin ℓ,
        Matrix.vecMulVec (colNormalizeVec B (σ r)) (seqDualVec C (colNormalizeVec B (σ r))) by
      ext i m; simp [U, V, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply],
    Matrix.sum_mulVec]
  nth_rw 1 [show B *ᵥ z = ∑ i : Fin k, z i • (fun m ↦ B m i) by
    ext m; simp [Matrix.mulVec, dotProduct, mul_comm]]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hp := vecMulVec_colNormalizeVec_seqDualVec_mulVec hB hd (σ r) z 0
  simpa [C] using hp

/-- Sequential residual projection after extracting the first `ℓ` columns (`ℓ ≤ k`). -/
theorem seqProjResidual_castLE_mulVec (hℓ : ℓ ≤ k) {B : Matrix (Fin k) (Fin k) ℝ}
    {d : Fin k → ℝ} (hB : IsUnit B) (hd : ∀ i, d i ≠ 0) (z g : Fin k → ℝ) :
    let C := B * Matrix.diagonal d * Bᵀ
    let U : Matrix (Fin k) (Fin ℓ) ℝ := Matrix.of fun i r ↦ colNormalizeVec B (Fin.castLE hℓ r) i
    let V : Matrix (Fin ℓ) (Fin k) ℝ :=
      Matrix.of fun r m ↦ seqDualVec C (colNormalizeVec B (Fin.castLE hℓ r)) m
    (1 - U * V) *ᵥ (B *ᵥ z + g) =
      (∑ i : Fin k with ℓ ≤ i.val, z i • (fun m ↦ B m i)) + (1 - U * V) *ᵥ g := by
  intro C U V
  rw [seqProjResidual_mulVec_eq_sub hB hd (Fin.castLE hℓ) z g]
  congr 1
  rw [← Finset.sum_image (s := Finset.univ) (f := fun i ↦ z i • fun m ↦ B m i)
      (fun _ _ _ _ h ↦ Fin.castLE_injective hℓ h),
    ← Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, Finset.mem_filter]
  exact ⟨fun hnot ↦ by by_contra! hlt; exact hnot ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩,
    fun hge ⟨r, hr⟩ ↦ by have hv : r.val = i.val := congr_arg Fin.val hr; omega⟩

end SequentialProjections

end Papers.arxiv_2401_08468
