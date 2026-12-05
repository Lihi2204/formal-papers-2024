module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J. Brust, "Useful Compact
   Representations for Data-Fitting", arXiv:2403.12206, https://arxiv.org/abs/2403.12206.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12206.Defs

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Implicit Eigendecomposition of Shifted Compact Representations

Thin QR factorizations of tall rectangular matrices, small symmetric spectral decompositions,
orthonormal column completions, implicit eigendecompositions of identity-initialized compact
quasi-Newton matrices `(1 / γ) • 1 + J * K⁻¹ * Jᵀ`, complementary projection identities, and
trust-region shift positive-definiteness characterizations over finite-dimensional real Euclidean
space under standard Lean axioms.

## Main declarations

* **Thin QR factorization**: `IsThinQR` (`isThinQR_def`, `isThinQR_iff`, `isThinQR_zero`,
  `exists_thinQR`), establishing unconditional existence `J = Q * R` with `Qᵀ * Q = 1` and
  upper-triangular `R` for every `J : Matrix (Fin d) (Fin r) ℝ` whenever `r ≤ d`, including
  rank-deficient inputs.
* **Small symmetric spectral decomposition**: `IsSmallSymmEigen` (`isSmallSymmEigen_def`,
  `isSmallSymmEigen_iff`, `exists_smallSymmEigen_of_isSymm`, `exists_smallSymmEigen_middle`),
  diagonalizing `R * K⁻¹ * Rᵀ = P_hat * Matrix.diagonal lam_hat * P_hatᵀ` with orthogonal `P_hat`.
* **Implicit orthogonal complement completion**: `IsOrthogonalCompletion`
  (`isOrthogonalCompletion_def`, `isOrthogonalCompletion_iff`, `splitIndexEquiv`,
  `transpose_fromCols_mul_fromCols_of_isOrthogonalCompletion`,
  `fromCols_mul_transpose_fromCols_of_isOrthogonalCompletion`, `exists_orthogonalCompletion`),
  extending any thin orthonormal matrix `P₁ : Matrix (Fin d) (Fin r) ℝ` (`r ≤ d`) by an
  orthonormal complement `P₂ : Matrix (Fin d) (Fin (d - r)) ℝ` satisfying
  `P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1`.
* **Shifted compact matrices, projector identities & trust-region shifts**: `shiftedCompactMatrix`,
  `implicitEigenvalues`, `implicitEigenBlockDiag`, `implicitEigenSquareP`
  (`thinOrthonormal_mul_orthogonal`, `thinProjector_mul_orthogonal`,
  `shiftedCompactMatrix_eq_qr_chain`, `shiftedCompactMatrix_eq_smallEigen_chain`,
  `shiftedCompactMatrix_eq_block_eigendecomp`, `shiftedCompactMatrix_eq_square_eigendecomp`,
  `shiftedCompactMatrix_mul_P₁`, `shiftedCompactMatrix_mul_P₂`,
  `complementary_projection_eq_sub_P₁`, `complementary_projection_eq_sub_Q`,
  `posDef_shiftedCompactMatrix_add_smul_iff`), and direct instantiation on `compactBMatrix`
  (`compactPairEquiv`, `compactBOuterReindex`, `compactBMiddleReindex`,
  `isSymm_compactBMiddleReindex`, `compactBMatrix_eq_shiftedCompactMatrix`,
  `exists_compactBMatrix_eigendecomposition`, `exists_nonneg_shift_posDef_compactBMatrix`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.12206v2`):
* `\label{sec:eigendecomp}`: `IsThinQR`, `exists_thinQR`, `IsSmallSymmEigen`,
  `exists_smallSymmEigen_of_isSymm`, `exists_smallSymmEigen_middle`, `IsOrthogonalCompletion`,
  `exists_orthogonalCompletion`, `complementary_projection_eq_sub_P₁`,
  `complementary_projection_eq_sub_Q`, `posDef_shiftedCompactMatrix_add_smul_iff`,
  `exists_nonneg_shift_posDef_compactBMatrix`.
* `\label{eq:compeig}`: `shiftedCompactMatrix`, `compactBOuterReindex`, `compactBMiddleReindex`,
  `isSymm_compactBMiddleReindex`, `compactBMatrix_eq_shiftedCompactMatrix`.
* `\label{eq:eigen}`: `implicitEigenvalues`, `implicitEigenBlockDiag`, `implicitEigenSquareP`,
  `shiftedCompactMatrix_eq_qr_chain`, `shiftedCompactMatrix_eq_smallEigen_chain`,
  `shiftedCompactMatrix_eq_block_eigendecomp`, `shiftedCompactMatrix_eq_square_eigendecomp`,
  `shiftedCompactMatrix_mul_P₁`, `shiftedCompactMatrix_mul_P₂`,
  `exists_compactBMatrix_eigendecomposition`.

## Formalization Notes

None (in `\label{eq:eigen}` of `arXiv:2403.12206v2`, `main.tex` line 783, the intermediate display
omits the `-1` superscript on `K` when repeating `\label{eq:compeig}`, while `\label{eq:compeig}`
and line 763 explicitly specify `K⁻¹` and `R K⁻¹ Rᵀ = \widehat{P} \widehat{\Lambda} \widehat{P}ᵀ`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2403_12206

/-! ### Orthonormal Column Extension Helpers -/

private lemma dotProduct_self_nonneg_real {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg_real v) ?_
  intro heq
  exact hv (dotProduct_self_eq_zero.mp heq.symm)

private lemma normalize_dotProduct_self {n : ℕ} {v : Fin n → ℝ} (hv : 0 < v ⬝ᵥ v) :
    ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) = 1 := by
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (le_of_lt hv)]
  exact inv_mul_cancel₀ (ne_of_gt hv)

private lemma exists_unit_ortho_col {d r : ℕ} (hr : r < d) {Q : Matrix (Fin d) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) :
    ∃ q : Fin d → ℝ, Qᵀ *ᵥ q = 0 ∧ q ⬝ᵥ q = 1 := by
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Qᵀ.mulVecLin) := by
    have hsurj : Function.Surjective Qᵀ.mulVecLin := by
      intro z
      refine ⟨Q *ᵥ z, ?_⟩
      change Qᵀ *ᵥ (Q *ᵥ z) = z
      rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    have hrank : Module.finrank ℝ (LinearMap.range Qᵀ.mulVecLin) = r := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    have hnull := LinearMap.finrank_range_add_finrank_ker Qᵀ.mulVecLin
    rw [Module.finrank_fin_fun, hrank] at hnull
    omega
  have hne_bot : LinearMap.ker Qᵀ.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hv_pos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv_ne
  refine ⟨(Real.sqrt (v ⬝ᵥ v))⁻¹ • v, ?_, normalize_dotProduct_self hv_pos⟩
  have hv_ker : Qᵀ *ᵥ v = 0 := LinearMap.mem_ker.mp hv_mem
  simp [Matrix.mulVec_smul, hv_ker]

private def appendCol {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℝ) (q : Fin d → ℝ) :
    Matrix (Fin d) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (q i) (fun k ↦ Q i k) j

private lemma appendCol_castSucc {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℝ) (q : Fin d → ℝ)
    (i : Fin d) (k : Fin r) :
    appendCol Q q i k.castSucc = Q i k := by
  simp [appendCol, Fin.lastCases_castSucc]

private lemma appendCol_last {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℝ) (q : Fin d → ℝ)
    (i : Fin d) :
    appendCol Q q i (Fin.last r) = q i := by
  simp [appendCol, Fin.lastCases_last]

private lemma transpose_appendCol_mul_appendCol {d r : ℕ} {Q : Matrix (Fin d) (Fin r) ℝ}
    {q : Fin d → ℝ} (hQ : Qᵀ * Q = 1) (hortho : Qᵀ *ᵥ q = 0) (hunit : q ⬝ᵥ q = 1) :
    (appendCol Q q)ᵀ * appendCol Q q = 1 := by
  ext a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, appendCol_last, Matrix.one_apply_eq]
      exact hunit
    · have hj : (Qᵀ *ᵥ q) j = 0 := by rw [hortho]; rfl
      have hne : Fin.last r ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, appendCol_last, appendCol_castSucc,
        Matrix.one_apply_ne hne]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
  · refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · have hi : (Qᵀ *ᵥ q) i = 0 := by rw [hortho]; rfl
      have hne : i.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last i).ne
      simp only [Matrix.mul_apply, Matrix.transpose_apply, appendCol_castSucc, appendCol_last,
        Matrix.one_apply_ne hne]
      simpa [Matrix.mulVec, dotProduct] using hi
    · have hij := congr_fun (congr_fun hQ i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, appendCol_castSucc, Matrix.one_apply,
        Fin.castSucc_inj] at hij ⊢
      exact hij

private def borderUpper {r : ℕ} (R₀ : Matrix (Fin r) (Fin r) ℝ) (c : Fin r → ℝ) (α : ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun a b ↦
    Fin.lastCases
      (Fin.lastCases α (fun _ ↦ 0) b)
      (fun i ↦ Fin.lastCases (c i) (fun j ↦ R₀ i j) b)
      a

private lemma borderUpper_castSucc_castSucc {r : ℕ} (R₀ : Matrix (Fin r) (Fin r) ℝ)
    (c : Fin r → ℝ) (α : ℝ) (i j : Fin r) :
    borderUpper R₀ c α i.castSucc j.castSucc = R₀ i j := by
  simp [borderUpper, Fin.lastCases_castSucc]

private lemma borderUpper_castSucc_last {r : ℕ} (R₀ : Matrix (Fin r) (Fin r) ℝ)
    (c : Fin r → ℝ) (α : ℝ) (i : Fin r) :
    borderUpper R₀ c α i.castSucc (Fin.last r) = c i := by
  simp [borderUpper, Fin.lastCases_castSucc, Fin.lastCases_last]

private lemma borderUpper_last_castSucc {r : ℕ} (R₀ : Matrix (Fin r) (Fin r) ℝ)
    (c : Fin r → ℝ) (α : ℝ) (j : Fin r) :
    borderUpper R₀ c α (Fin.last r) j.castSucc = 0 := by
  simp [borderUpper, Fin.lastCases_last, Fin.lastCases_castSucc]

private lemma borderUpper_last_last {r : ℕ} (R₀ : Matrix (Fin r) (Fin r) ℝ)
    (c : Fin r → ℝ) (α : ℝ) :
    borderUpper R₀ c α (Fin.last r) (Fin.last r) = α := by
  simp [borderUpper, Fin.lastCases_last]

private lemma isUpperTriangular_borderUpper {r : ℕ} {R₀ : Matrix (Fin r) (Fin r) ℝ}
    (hR₀ : R₀.IsUpperTriangular) (c : Fin r → ℝ) (α : ℝ) :
    (borderUpper R₀ c α).IsUpperTriangular := by
  intro a b (hba : b < a)
  revert hba
  refine Fin.lastCases ?_ (fun i ↦ ?_) a
  · refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · intro hba; exact (lt_irrefl _ hba).elim
    · intro _; exact borderUpper_last_castSucc R₀ c α j
  · refine Fin.lastCases ?_ (fun j ↦ ?_) b
    · intro hba; exact (not_lt_of_ge (Fin.le_last i.castSucc) hba).elim
    · intro hba
      rw [borderUpper_castSucc_castSucc]
      exact hR₀ (Fin.castSucc_lt_castSucc_iff.mp hba)

private lemma appendCol_mul_borderUpper {d r : ℕ} (Q₀ : Matrix (Fin d) (Fin r) ℝ)
    (q : Fin d → ℝ) (R₀ : Matrix (Fin r) (Fin r) ℝ) (c : Fin r → ℝ) (α : ℝ) :
    appendCol Q₀ q * borderUpper R₀ c α =
      appendCol (Q₀ * R₀) (Q₀ *ᵥ c + α • q) := by
  ext i b
  refine Fin.lastCases ?_ (fun j ↦ ?_) b
  · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, appendCol_castSucc, appendCol_last,
      borderUpper_castSucc_last, borderUpper_last_last, Pi.add_apply, Pi.smul_apply,
      Matrix.mulVec, dotProduct, smul_eq_mul]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, appendCol_castSucc, appendCol_last,
      borderUpper_castSucc_castSucc, borderUpper_last_castSucc, mul_zero, add_zero]

/-! ### Thin QR Factorization -/

/-- Thin QR factorization predicate for a tall matrix `J : Matrix (Fin d) (Fin r) ℝ`: `Q` has
orthonormal columns (`Qᵀ * Q = 1`), `R` is upper triangular, and `J = Q * R`. -/
def IsThinQR {d r : ℕ} (J Q : Matrix (Fin d) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ J = Q * R

/-- Definitional unfolding of `IsThinQR`. -/
theorem isThinQR_def {d r : ℕ} (J Q : Matrix (Fin d) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin r) ℝ) :
    IsThinQR J Q R = (Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ J = Q * R) := rfl

@[simp, grind =]
theorem isThinQR_iff {d r : ℕ} (J Q : Matrix (Fin d) (Fin r) ℝ)
    (R : Matrix (Fin r) (Fin r) ℝ) :
    IsThinQR J Q R ↔ Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ J = Q * R := Iff.rfl

/-- Trivial thin QR factorization for `r = 0` columns. -/
theorem isThinQR_zero {d : ℕ} (J : Matrix (Fin d) (Fin 0) ℝ) :
    IsThinQR J 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · ext i j; exact Fin.elim0 j

/-- Unconditional existence of a thin QR factorization `J = Q * R` (`Qᵀ * Q = 1`,
`R.IsUpperTriangular`) for every real `d × r` matrix `J` with `r ≤ d`, including rank-deficient
matrices. -/
theorem exists_thinQR {d r : ℕ} (hr : r ≤ d) (J : Matrix (Fin d) (Fin r) ℝ) :
    ∃ (Q : Matrix (Fin d) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ), IsThinQR J Q R := by
  induction r with
  | zero => exact ⟨0, 0, isThinQR_zero J⟩
  | succ r ih =>
    have hr_lt : r < d := Nat.lt_of_succ_le hr
    let J₀ : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i k ↦ J i k.castSucc
    let jLast : Fin d → ℝ := fun i ↦ J i (Fin.last r)
    obtain ⟨Q₀, R₀, hQ₀, hR₀_tri, hJ₀⟩ := ih (le_of_lt hr_lt) J₀
    let c : Fin r → ℝ := Q₀ᵀ *ᵥ jLast
    let u : Fin d → ℝ := jLast - Q₀ *ᵥ c
    have hu_ortho : Q₀ᵀ *ᵥ u = 0 := by
      dsimp only [u, c]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hQ₀, Matrix.one_mulVec, sub_self]
    by_cases hu : u = 0
    · obtain ⟨q, hq_ortho, hq_unit⟩ := exists_unit_ortho_col hr_lt hQ₀
      refine ⟨appendCol Q₀ q, borderUpper R₀ c 0,
        transpose_appendCol_mul_appendCol hQ₀ hq_ortho hq_unit,
        isUpperTriangular_borderUpper hR₀_tri c 0, ?_⟩
      rw [appendCol_mul_borderUpper, zero_smul, add_zero, ← hJ₀]
      have hj : jLast = Q₀ *ᵥ c := sub_eq_zero.mp hu
      ext i b
      refine Fin.lastCases ?_ (fun k ↦ ?_) b
      · rw [appendCol_last]
        exact congr_fun hj i
      · rw [appendCol_castSucc]
        rfl
    · have hu_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos_of_ne_zero hu
      let α : ℝ := Real.sqrt (u ⬝ᵥ u)
      have hα_ne : α ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu_pos)
      let q : Fin d → ℝ := α⁻¹ • u
      have hq_ortho : Q₀ᵀ *ᵥ q = 0 := by
        simp [q, Matrix.mulVec_smul, hu_ortho]
      have hq_unit : q ⬝ᵥ q = 1 := normalize_dotProduct_self hu_pos
      refine ⟨appendCol Q₀ q, borderUpper R₀ c α,
        transpose_appendCol_mul_appendCol hQ₀ hq_ortho hq_unit,
        isUpperTriangular_borderUpper hR₀_tri c α, ?_⟩
      rw [appendCol_mul_borderUpper, ← hJ₀]
      have hαq : α • q = u := by
        simp [q, smul_smul, mul_inv_cancel₀ hα_ne]
      have hj : Q₀ *ᵥ c + α • q = jLast := by
        rw [hαq]
        simp [u]
      rw [hj]
      ext i b
      refine Fin.lastCases ?_ (fun k ↦ ?_) b
      · rw [appendCol_last]
      · rw [appendCol_castSucc]
        rfl

/-! ### Small Symmetric Spectral Decomposition -/

/-- Orthogonal spectral decomposition predicate for a small `r × r` matrix `A`:
`P_hat` is orthogonal (`P_hatᵀ * P_hat = 1` and `P_hat * P_hatᵀ = 1`) and
`A = P_hat * Matrix.diagonal lam_hat * P_hatᵀ`. -/
def IsSmallSymmEigen {r : ℕ} (A P_hat : Matrix (Fin r) (Fin r) ℝ)
    (lam_hat : Fin r → ℝ) : Prop :=
  P_hatᵀ * P_hat = 1 ∧ P_hat * P_hatᵀ = 1 ∧ A = P_hat * Matrix.diagonal lam_hat * P_hatᵀ

/-- Definitional unfolding of `IsSmallSymmEigen`. -/
theorem isSmallSymmEigen_def {r : ℕ} (A P_hat : Matrix (Fin r) (Fin r) ℝ)
    (lam_hat : Fin r → ℝ) :
    IsSmallSymmEigen A P_hat lam_hat =
      (P_hatᵀ * P_hat = 1 ∧ P_hat * P_hatᵀ = 1 ∧
        A = P_hat * Matrix.diagonal lam_hat * P_hatᵀ) := rfl

@[simp, grind =]
theorem isSmallSymmEigen_iff {r : ℕ} (A P_hat : Matrix (Fin r) (Fin r) ℝ)
    (lam_hat : Fin r → ℝ) :
    IsSmallSymmEigen A P_hat lam_hat ↔
      P_hatᵀ * P_hat = 1 ∧ P_hat * P_hatᵀ = 1 ∧
        A = P_hat * Matrix.diagonal lam_hat * P_hatᵀ := Iff.rfl

/-- Every symmetric `r × r` real matrix admits a small orthogonal spectral decomposition. -/
theorem exists_smallSymmEigen_of_isSymm {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.IsSymm) :
    ∃ (P_hat : Matrix (Fin r) (Fin r) ℝ) (lam_hat : Fin r → ℝ),
      IsSmallSymmEigen A P_hat lam_hat := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let P_hat : Matrix (Fin r) (Fin r) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  have hstar : star P_hat = P_hatᵀ := Matrix.star_eq_conjTranspose P_hat
  have hU_left : P_hatᵀ * P_hat = 1 := by
    simpa [P_hat, hstar] using Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
  have hU_right : P_hat * P_hatᵀ = 1 := by
    simpa [P_hat, hstar] using Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
  refine ⟨P_hat, hHerm.eigenvalues, hU_left, hU_right, ?_⟩
  have hspec := hHerm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [P_hat, hstar, Function.comp_def] using hspec

/-- For any symmetric `r × r` matrix `K` and any `R : Matrix (Fin r) (Fin r) ℝ`, the reduced
symmetric matrix `R * K⁻¹ * Rᵀ` admits a small orthogonal spectral decomposition. -/
theorem exists_smallSymmEigen_middle {r : ℕ} {K : Matrix (Fin r) (Fin r) ℝ} (hK : K.IsSymm)
    (R : Matrix (Fin r) (Fin r) ℝ) :
    ∃ (P_hat : Matrix (Fin r) (Fin r) ℝ) (lam_hat : Fin r → ℝ),
      IsSmallSymmEigen (R * K⁻¹ * Rᵀ) P_hat lam_hat := by
  have hSymm : (R * K⁻¹ * Rᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hK.eq, Matrix.mul_assoc]
  exact exists_smallSymmEigen_of_isSymm hSymm

/-! ### Implicit Orthogonal Complement Completion -/

/-- Orthogonal complement completion predicate for a thin orthonormal matrix
`P₁ : Matrix (Fin d) (Fin r) ℝ` and its implicit complement
`P₂ : Matrix (Fin d) (Fin (d - r)) ℝ`. -/
def IsOrthogonalCompletion {d r : ℕ} (P₁ : Matrix (Fin d) (Fin r) ℝ)
    (P₂ : Matrix (Fin d) (Fin (d - r)) ℝ) : Prop :=
  P₁ᵀ * P₁ = 1 ∧ P₂ᵀ * P₁ = 0 ∧ P₂ᵀ * P₂ = 1 ∧ P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1

/-- Definitional unfolding of `IsOrthogonalCompletion`. -/
theorem isOrthogonalCompletion_def {d r : ℕ} (P₁ : Matrix (Fin d) (Fin r) ℝ)
    (P₂ : Matrix (Fin d) (Fin (d - r)) ℝ) :
    IsOrthogonalCompletion P₁ P₂ =
      (P₁ᵀ * P₁ = 1 ∧ P₂ᵀ * P₁ = 0 ∧ P₂ᵀ * P₂ = 1 ∧ P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1) := rfl

@[simp, grind =]
theorem isOrthogonalCompletion_iff {d r : ℕ} (P₁ : Matrix (Fin d) (Fin r) ℝ)
    (P₂ : Matrix (Fin d) (Fin (d - r)) ℝ) :
    IsOrthogonalCompletion P₁ P₂ ↔
      P₁ᵀ * P₁ = 1 ∧ P₂ᵀ * P₁ = 0 ∧ P₂ᵀ * P₂ = 1 ∧ P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1 := Iff.rfl

/-- Canonical index equivalence `Fin r ⊕ Fin (d - r) ≃ Fin d` when `r ≤ d`. -/
def splitIndexEquiv {d r : ℕ} (hr : r ≤ d) : Fin r ⊕ Fin (d - r) ≃ Fin d :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))

/-- Definitional unfolding of `splitIndexEquiv`. -/
theorem splitIndexEquiv_def {d r : ℕ} (hr : r ≤ d) :
    splitIndexEquiv hr = finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr)) := rfl

@[simp, grind =]
theorem splitIndexEquiv_apply_inl {d r : ℕ} (hr : r ≤ d) (i : Fin r) :
    (splitIndexEquiv hr (Sum.inl i) : ℕ) = i := by
  simp [splitIndexEquiv_def]

@[simp, grind =]
theorem splitIndexEquiv_apply_inr {d r : ℕ} (hr : r ≤ d) (i : Fin (d - r)) :
    (splitIndexEquiv hr (Sum.inr i) : ℕ) = r + i := by
  simp [splitIndexEquiv_def]

/-- Left orthogonality `(Matrix.fromCols P₁ P₂)ᵀ * Matrix.fromCols P₁ P₂ = 1` of the partitioned
eigenvector matrix `[P₁  P₂]` from `IsOrthogonalCompletion P₁ P₂`. -/
theorem transpose_fromCols_mul_fromCols_of_isOrthogonalCompletion {d r : ℕ}
    {P₁ : Matrix (Fin d) (Fin r) ℝ} {P₂ : Matrix (Fin d) (Fin (d - r)) ℝ}
    (h : IsOrthogonalCompletion P₁ P₂) :
    (Matrix.fromCols P₁ P₂)ᵀ * Matrix.fromCols P₁ P₂ = 1 := by
  have h12 : P₁ᵀ * P₂ = 0 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congr_arg Matrix.transpose h.2.1
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, h.1, h12, h.2.1, h.2.2.1,
    Matrix.fromBlocks_one]

/-- Right orthogonality `Matrix.fromCols P₁ P₂ * (Matrix.fromCols P₁ P₂)ᵀ = 1` of the partitioned
eigenvector matrix `[P₁  P₂]` from `IsOrthogonalCompletion P₁ P₂`. -/
theorem fromCols_mul_transpose_fromCols_of_isOrthogonalCompletion {d r : ℕ}
    {P₁ : Matrix (Fin d) (Fin r) ℝ} {P₂ : Matrix (Fin d) (Fin (d - r)) ℝ}
    (h : IsOrthogonalCompletion P₁ P₂) :
    Matrix.fromCols P₁ P₂ * (Matrix.fromCols P₁ P₂)ᵀ = 1 := by
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, h.2.2.2]

private lemma exists_orthonormal_extension_add {d r : ℕ} (k : ℕ) (hk : r + k ≤ d)
    {P₁ : Matrix (Fin d) (Fin r) ℝ} (hP₁ : P₁ᵀ * P₁ = 1) :
    ∃ Q : Matrix (Fin d) (Fin (r + k)) ℝ,
      Qᵀ * Q = 1 ∧ ∀ (i : Fin d) (j : Fin r), Q i (Fin.castAdd k j) = P₁ i j := by
  induction k with
  | zero =>
    refine ⟨P₁.submatrix id (finCongr (Nat.add_zero r).symm), ?_, ?_⟩
    · ext a b
      have hab := congr_fun (congr_fun hP₁ (finCongr (Nat.add_zero r).symm a))
        (finCongr (Nat.add_zero r).symm b)
      simpa [Matrix.mul_apply, Matrix.one_apply] using hab
    · intro i j
      simp [Fin.castAdd]
  | succ k ih =>
    have hrk_lt : r + k < d := Nat.lt_of_succ_le hk
    obtain ⟨Q₀, hQ₀, hQ₀_init⟩ := ih (le_of_lt hrk_lt)
    obtain ⟨q, hq_ortho, hq_unit⟩ := exists_unit_ortho_col hrk_lt hQ₀
    refine ⟨appendCol Q₀ q, transpose_appendCol_mul_appendCol hQ₀ hq_ortho hq_unit, ?_⟩
    intro i j
    have hcast : Fin.castAdd (k + 1) j = (Fin.castAdd k j).castSucc := by
      ext; simp
    rw [hcast, appendCol_castSucc, hQ₀_init]

/-- Every thin orthonormal matrix `P₁ : Matrix (Fin d) (Fin r) ℝ` (`P₁ᵀ * P₁ = 1`) with `r ≤ d`
admits an orthonormal complement `P₂ : Matrix (Fin d) (Fin (d - r)) ℝ` satisfying
`IsOrthogonalCompletion P₁ P₂`. -/
theorem exists_orthogonalCompletion {d r : ℕ} (hr : r ≤ d) {P₁ : Matrix (Fin d) (Fin r) ℝ}
    (hP₁ : P₁ᵀ * P₁ = 1) :
    ∃ P₂ : Matrix (Fin d) (Fin (d - r)) ℝ, IsOrthogonalCompletion P₁ P₂ := by
  obtain ⟨Q, hQ_left, hQ_init⟩ :=
    exists_orthonormal_extension_add (d - r) (le_of_eq (Nat.add_sub_of_le hr)) hP₁
  let P₂ : Matrix (Fin d) (Fin (d - r)) ℝ :=
    Matrix.of fun i j ↦ Q i (Fin.natAdd r j)
  have hfromCols : Matrix.fromCols P₁ P₂ = Q.submatrix id finSumFinEquiv := by
    ext i x
    cases x with
    | inl j =>
      simpa [Matrix.fromCols, finSumFinEquiv_apply_left] using (hQ_init i j).symm
    | inr j =>
      simp [P₂, Matrix.fromCols, finSumFinEquiv_apply_right]
  have hgram : Matrix.fromRows P₁ᵀ P₂ᵀ * Matrix.fromCols P₁ P₂ = 1 := by
    rw [← Matrix.transpose_fromCols, hfromCols]
    ext x y
    have hxy := congr_fun (congr_fun hQ_left (finSumFinEquiv x)) (finSumFinEquiv y)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hxy
  have hblocks : Matrix.fromBlocks (P₁ᵀ * P₁) (P₁ᵀ * P₂) (P₂ᵀ * P₁) (P₂ᵀ * P₂) =
      Matrix.fromBlocks 1 0 0 1 := by
    rw [← Matrix.fromRows_mul_fromCols, hgram, Matrix.fromBlocks_one]
  have h21 : P₂ᵀ * P₁ = 0 := by
    ext i j
    exact congr_fun (congr_fun hblocks (Sum.inr i)) (Sum.inl j)
  have h22 : P₂ᵀ * P₂ = 1 := by
    ext i j
    exact congr_fun (congr_fun hblocks (Sum.inr i)) (Sum.inr j)
  have hcomp : P₁ * P₁ᵀ + P₂ * P₂ᵀ = 1 := by
    rw [← Matrix.fromCols_mul_fromRows]
    exact (Matrix.fromCols_mul_fromRows_eq_one_comm (splitIndexEquiv hr).symm P₁ P₂ P₁ᵀ P₂ᵀ).mpr
      hgram
  exact ⟨P₂, hP₁, h21, h22, hcomp⟩

/-! ### Implicit Eigendecomposition, Projectors, and Trust-Region Shifts -/

/-- Identity-initialized compact representation matrix `(1 / γ) • 1 + J * K⁻¹ * Jᵀ` with tall
`d × r` outer factor `J` and small `r × r` middle matrix `K`. -/
noncomputable def shiftedCompactMatrix {d r : ℕ} (γ : ℝ) (J : Matrix (Fin d) (Fin r) ℝ)
    (K : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ) + J * K⁻¹ * Jᵀ

/-- Definitional unfolding of `shiftedCompactMatrix`. -/
theorem shiftedCompactMatrix_def {d r : ℕ} (γ : ℝ) (J : Matrix (Fin d) (Fin r) ℝ)
    (K : Matrix (Fin r) (Fin r) ℝ) :
    shiftedCompactMatrix γ J K = (1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ) + J * K⁻¹ * Jᵀ := rfl

@[simp, grind =]
theorem shiftedCompactMatrix_apply {d r : ℕ} (γ : ℝ) (J : Matrix (Fin d) (Fin r) ℝ)
    (K : Matrix (Fin r) (Fin r) ℝ) (i j : Fin d) :
    shiftedCompactMatrix γ J K i j =
      (1 / γ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j + (J * K⁻¹ * Jᵀ) i j := rfl

/-- `shiftedCompactMatrix γ J K` is symmetric whenever the small middle matrix `K` is symmetric. -/
theorem isSymm_shiftedCompactMatrix {d r : ℕ} (γ : ℝ) (J : Matrix (Fin d) (Fin r) ℝ)
    {K : Matrix (Fin r) (Fin r) ℝ} (hK : K.IsSymm) :
    (shiftedCompactMatrix γ J K).IsSymm := by
  rw [Matrix.IsSymm, shiftedCompactMatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hK.eq, Matrix.mul_assoc]

/-- Full `d`-dimensional eigenvalue vector of `shiftedCompactMatrix γ J K`:
`lam_hat ⟨i, hi⟩ + 1 / γ` on the first `r` indices (`i < r`) and repeated eigenvalue `1 / γ` on
the remaining `d - r` indices (`r ≤ i < d`). -/
noncomputable def implicitEigenvalues {d r : ℕ} (_hr : r ≤ d) (γ : ℝ) (lam_hat : Fin r → ℝ) :
    Fin d → ℝ :=
  fun i ↦ if hi : (i : ℕ) < r then lam_hat ⟨i, hi⟩ + 1 / γ else 1 / γ

/-- Definitional unfolding of `implicitEigenvalues`. -/
theorem implicitEigenvalues_def {d r : ℕ} (hr : r ≤ d) (γ : ℝ) (lam_hat : Fin r → ℝ) :
    implicitEigenvalues hr γ lam_hat =
      fun i : Fin d ↦ if hi : (i : ℕ) < r then lam_hat ⟨i, hi⟩ + 1 / γ else 1 / γ := rfl

@[grind =]
theorem implicitEigenvalues_apply {d r : ℕ} (hr : r ≤ d) (γ : ℝ) (lam_hat : Fin r → ℝ)
    (i : Fin d) :
    implicitEigenvalues hr γ lam_hat i =
      if hi : (i : ℕ) < r then lam_hat ⟨i, hi⟩ + 1 / γ else 1 / γ := rfl

/-- On the leading `r` indices (`i < r`), `implicitEigenvalues` equals `lam_hat ⟨i, hi⟩ + 1 / γ`. -/
theorem implicitEigenvalues_of_lt {d r : ℕ} (hr : r ≤ d) (γ : ℝ) (lam_hat : Fin r → ℝ)
    {i : Fin d} (hi : (i : ℕ) < r) :
    implicitEigenvalues hr γ lam_hat i = lam_hat ⟨i, hi⟩ + 1 / γ := by
  simp [implicitEigenvalues_apply, hi]

/-- On the trailing `d - r` indices (`r ≤ i`), `implicitEigenvalues` equals `1 / γ`. -/
theorem implicitEigenvalues_of_ge {d r : ℕ} (hr : r ≤ d) (γ : ℝ) (lam_hat : Fin r → ℝ)
    {i : Fin d} (hi : r ≤ (i : ℕ)) :
    implicitEigenvalues hr γ lam_hat i = 1 / γ := by
  simp [implicitEigenvalues_apply, not_lt.mpr hi]

@[simp, grind =]
theorem implicitEigenvalues_splitIndexEquiv_inl {d r : ℕ} (hr : r ≤ d) (γ : ℝ)
    (lam_hat : Fin r → ℝ) (j : Fin r) :
    implicitEigenvalues hr γ lam_hat (splitIndexEquiv hr (Sum.inl j)) = lam_hat j + 1 / γ := by
  simp [implicitEigenvalues_apply, j.isLt]

@[simp, grind =]
theorem implicitEigenvalues_splitIndexEquiv_inr {d r : ℕ} (hr : r ≤ d) (γ : ℝ)
    (lam_hat : Fin r → ℝ) (j : Fin (d - r)) :
    implicitEigenvalues hr γ lam_hat (splitIndexEquiv hr (Sum.inr j)) = 1 / γ := by
  have hge : r ≤ ((splitIndexEquiv hr (Sum.inr j) : Fin d) : ℕ) := by simp
  exact implicitEigenvalues_of_ge hr γ lam_hat hge

/-- Block-diagonal eigenvalue matrix `blkdiag(diag(lam_hat + 1 / γ), (1 / γ) I_{d - r})` indexed by
`Fin r ⊕ Fin (d - r)`. -/
noncomputable def implicitEigenBlockDiag (d : ℕ) {r : ℕ} (γ : ℝ) (lam_hat : Fin r → ℝ) :
    Matrix (Fin r ⊕ Fin (d - r)) (Fin r ⊕ Fin (d - r)) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun i ↦ lam_hat i + 1 / γ) 0 0
    ((1 / γ) • (1 : Matrix (Fin (d - r)) (Fin (d - r)) ℝ))

/-- Definitional unfolding of `implicitEigenBlockDiag`. -/
theorem implicitEigenBlockDiag_def (d : ℕ) {r : ℕ} (γ : ℝ) (lam_hat : Fin r → ℝ) :
    implicitEigenBlockDiag d γ lam_hat =
      Matrix.fromBlocks (Matrix.diagonal fun i ↦ lam_hat i + 1 / γ) 0 0
        ((1 / γ) • (1 : Matrix (Fin (d - r)) (Fin (d - r)) ℝ)) := rfl

@[simp, grind =]
theorem implicitEigenBlockDiag_inl_inl (d : ℕ) {r : ℕ} (γ : ℝ) (lam_hat : Fin r → ℝ)
    (i j : Fin r) :
    implicitEigenBlockDiag d γ lam_hat (Sum.inl i) (Sum.inl j) =
      if i = j then lam_hat i + 1 / γ else 0 := by
  simp [implicitEigenBlockDiag_def, Matrix.diagonal_apply]

@[simp, grind =]
theorem implicitEigenBlockDiag_inl_inr (d : ℕ) {r : ℕ} (γ : ℝ) (lam_hat : Fin r → ℝ)
    (i : Fin r) (j : Fin (d - r)) :
    implicitEigenBlockDiag d γ lam_hat (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =]
theorem implicitEigenBlockDiag_inr_inl (d : ℕ) {r : ℕ} (γ : ℝ) (lam_hat : Fin r → ℝ)
    (i : Fin (d - r)) (j : Fin r) :
    implicitEigenBlockDiag d γ lam_hat (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem implicitEigenBlockDiag_inr_inr (d : ℕ) {r : ℕ} (γ : ℝ) (lam_hat : Fin r → ℝ)
    (i j : Fin (d - r)) :
    implicitEigenBlockDiag d γ lam_hat (Sum.inr i) (Sum.inr j) =
      (1 / γ) * (1 : Matrix (Fin (d - r)) (Fin (d - r)) ℝ) i j := rfl

/-- Reindexing `Matrix.diagonal (implicitEigenvalues hr γ lam_hat)` along `splitIndexEquiv hr`
recovers `implicitEigenBlockDiag d γ lam_hat`. -/
theorem diagonal_implicitEigenvalues_submatrix {d r : ℕ} (hr : r ≤ d) (γ : ℝ)
    (lam_hat : Fin r → ℝ) :
    (Matrix.diagonal (implicitEigenvalues hr γ lam_hat)).submatrix
        (splitIndexEquiv hr) (splitIndexEquiv hr) =
      implicitEigenBlockDiag d γ lam_hat := by
  ext x y
  cases x <;> cases y <;>
    simp [Matrix.diagonal_apply, Matrix.one_apply, (splitIndexEquiv hr).injective.eq_iff]

/-- Square `d × d` orthogonal eigenvector matrix obtained by reindexing the column-partitioned
matrix `Matrix.fromCols P₁ P₂` along `splitIndexEquiv hr`. -/
def implicitEigenSquareP {d r : ℕ} (hr : r ≤ d) (P₁ : Matrix (Fin d) (Fin r) ℝ)
    (P₂ : Matrix (Fin d) (Fin (d - r)) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.fromCols P₁ P₂).submatrix id (splitIndexEquiv hr).symm

/-- Definitional unfolding of `implicitEigenSquareP`. -/
theorem implicitEigenSquareP_def {d r : ℕ} (hr : r ≤ d) (P₁ : Matrix (Fin d) (Fin r) ℝ)
    (P₂ : Matrix (Fin d) (Fin (d - r)) ℝ) :
    implicitEigenSquareP hr P₁ P₂ =
      (Matrix.fromCols P₁ P₂).submatrix id (splitIndexEquiv hr).symm := rfl

@[simp, grind =]
theorem implicitEigenSquareP_apply {d r : ℕ} (hr : r ≤ d) (P₁ : Matrix (Fin d) (Fin r) ℝ)
    (P₂ : Matrix (Fin d) (Fin (d - r)) ℝ) (i j : Fin d) :
    implicitEigenSquareP hr P₁ P₂ i j =
      Matrix.fromCols P₁ P₂ i ((splitIndexEquiv hr).symm j) := rfl

/-- Left orthogonality `Pᵀ * P = 1` of the square eigenvector matrix
`P = implicitEigenSquareP hr P₁ P₂`. -/
theorem transpose_implicitEigenSquareP_mul_self {d r : ℕ} (hr : r ≤ d)
    {P₁ : Matrix (Fin d) (Fin r) ℝ} {P₂ : Matrix (Fin d) (Fin (d - r)) ℝ}
    (h : IsOrthogonalCompletion P₁ P₂) :
    (implicitEigenSquareP hr P₁ P₂)ᵀ * implicitEigenSquareP hr P₁ P₂ = 1 := by
  have hgram := transpose_fromCols_mul_fromCols_of_isOrthogonalCompletion h
  ext i j
  have hij := congr_fun (congr_fun hgram ((splitIndexEquiv hr).symm i))
    ((splitIndexEquiv hr).symm j)
  simpa [implicitEigenSquareP_def, Matrix.mul_apply, Matrix.one_apply] using hij

/-- Right orthogonality `P * Pᵀ = 1` of the square eigenvector matrix
`P = implicitEigenSquareP hr P₁ P₂`. -/
theorem implicitEigenSquareP_mul_transpose_self {d r : ℕ} (hr : r ≤ d)
    {P₁ : Matrix (Fin d) (Fin r) ℝ} {P₂ : Matrix (Fin d) (Fin (d - r)) ℝ}
    (h : IsOrthogonalCompletion P₁ P₂) :
    implicitEigenSquareP hr P₁ P₂ * (implicitEigenSquareP hr P₁ P₂)ᵀ = 1 :=
  mul_eq_one_comm.mp (transpose_implicitEigenSquareP_mul_self hr h)

/-- Multiplying a thin orthonormal matrix `Q` (`Qᵀ * Q = 1`) on the right by an orthogonal matrix
`P_hat` (`P_hatᵀ * P_hat = 1`) yields a thin orthonormal matrix `P₁ = Q * P_hat`
(`P₁ᵀ * P₁ = 1`). -/
theorem thinOrthonormal_mul_orthogonal {d r : ℕ} {Q : Matrix (Fin d) (Fin r) ℝ}
    {P_hat : Matrix (Fin r) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) (hP : P_hatᵀ * P_hat = 1) :
    (Q * P_hat)ᵀ * (Q * P_hat) = 1 := by
  calc
    (Q * P_hat)ᵀ * (Q * P_hat) = P_hatᵀ * (Qᵀ * Q) * P_hat := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hQ, Matrix.mul_one, hP]

/-- Invariance of the range projector `(Q * P_hat) * (Q * P_hat)ᵀ = Q * Qᵀ` under right
multiplication by an orthogonal matrix `P_hat` (`P_hat * P_hatᵀ = 1`). -/
theorem thinProjector_mul_orthogonal {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℝ)
    {P_hat : Matrix (Fin r) (Fin r) ℝ} (hP : P_hat * P_hatᵀ = 1) :
    (Q * P_hat) * (Q * P_hat)ᵀ = Q * Qᵀ := by
  calc
    (Q * P_hat) * (Q * P_hat)ᵀ = Q * (P_hat * P_hatᵀ) * Qᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Q * Qᵀ := by rw [hP, Matrix.mul_one]

/-- Substituting a thin QR factorization `J = Q * R` into `shiftedCompactMatrix γ J K` yields
`(1 / γ) • 1 + Q * (R * K⁻¹ * Rᵀ) * Qᵀ`. -/
theorem shiftedCompactMatrix_eq_qr_chain {d r : ℕ} (γ : ℝ) {J Q : Matrix (Fin d) (Fin r) ℝ}
    {R K : Matrix (Fin r) (Fin r) ℝ} (hQR : IsThinQR J Q R) :
    shiftedCompactMatrix γ J K =
      (1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ) + Q * (R * K⁻¹ * Rᵀ) * Qᵀ := by
  rw [shiftedCompactMatrix_def, hQR.2.2, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Substituting both the thin QR factorization `J = Q * R` and the small spectral decomposition
`R * K⁻¹ * Rᵀ = P_hat * Matrix.diagonal lam_hat * P_hatᵀ` into `shiftedCompactMatrix γ J K`. -/
theorem shiftedCompactMatrix_eq_smallEigen_chain {d r : ℕ} (γ : ℝ)
    {J Q : Matrix (Fin d) (Fin r) ℝ} {R K P_hat : Matrix (Fin r) (Fin r) ℝ}
    {lam_hat : Fin r → ℝ} (hQR : IsThinQR J Q R)
    (hEig : IsSmallSymmEigen (R * K⁻¹ * Rᵀ) P_hat lam_hat) :
    shiftedCompactMatrix γ J K =
      (1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (Q * P_hat) * Matrix.diagonal lam_hat * (Q * P_hat)ᵀ := by
  rw [shiftedCompactMatrix_eq_qr_chain γ hQR, hEig.2.2, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Partitioned block eigendecomposition of `shiftedCompactMatrix γ J K` in terms of
`P₁ = Q * P_hat` and any orthogonal complement completion `P₂` (`IsOrthogonalCompletion P₁ P₂`). -/
theorem shiftedCompactMatrix_eq_block_eigendecomp {d r : ℕ} (γ : ℝ)
    {J Q P₁ : Matrix (Fin d) (Fin r) ℝ} {R K P_hat : Matrix (Fin r) (Fin r) ℝ}
    {lam_hat : Fin r → ℝ} {P₂ : Matrix (Fin d) (Fin (d - r)) ℝ}
    (hQR : IsThinQR J Q R) (hEig : IsSmallSymmEigen (R * K⁻¹ * Rᵀ) P_hat lam_hat)
    (hP₁ : P₁ = Q * P_hat) (hComp : IsOrthogonalCompletion P₁ P₂) :
    shiftedCompactMatrix γ J K =
      Matrix.fromCols P₁ P₂ * implicitEigenBlockDiag d γ lam_hat *
        (Matrix.fromCols P₁ P₂)ᵀ := by
  have hdiag_split :
      Matrix.diagonal (fun i : Fin r ↦ lam_hat i + 1 / γ) =
        Matrix.diagonal lam_hat + (1 / γ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [shiftedCompactMatrix_eq_smallEigen_chain γ hQR hEig, ← hP₁, implicitEigenBlockDiag_def,
    Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]
  rw [hdiag_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]
  calc
    (1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ) + P₁ * Matrix.diagonal lam_hat * P₁ᵀ
        = (1 / γ) • (P₁ * P₁ᵀ + P₂ * P₂ᵀ) + P₁ * Matrix.diagonal lam_hat * P₁ᵀ := by
            rw [hComp.2.2.2]
    _ = P₁ * Matrix.diagonal lam_hat * P₁ᵀ + (1 / γ) • (P₁ * P₁ᵀ) + (1 / γ) • (P₂ * P₂ᵀ) := by
            rw [smul_add]; abel

/-- Full `d × d` orthogonal eigendecomposition
`shiftedCompactMatrix γ J K = P * Matrix.diagonal (implicitEigenvalues hr γ lam_hat) * Pᵀ`
with `P = implicitEigenSquareP hr P₁ P₂`. -/
theorem shiftedCompactMatrix_eq_square_eigendecomp {d r : ℕ} (hr : r ≤ d) (γ : ℝ)
    {J Q P₁ : Matrix (Fin d) (Fin r) ℝ} {R K P_hat : Matrix (Fin r) (Fin r) ℝ}
    {lam_hat : Fin r → ℝ} {P₂ : Matrix (Fin d) (Fin (d - r)) ℝ}
    (hQR : IsThinQR J Q R) (hEig : IsSmallSymmEigen (R * K⁻¹ * Rᵀ) P_hat lam_hat)
    (hP₁ : P₁ = Q * P_hat) (hComp : IsOrthogonalCompletion P₁ P₂) :
    shiftedCompactMatrix γ J K =
      implicitEigenSquareP hr P₁ P₂ *
        Matrix.diagonal (implicitEigenvalues hr γ lam_hat) *
        (implicitEigenSquareP hr P₁ P₂)ᵀ := by
  let e := splitIndexEquiv hr
  rw [shiftedCompactMatrix_eq_block_eigendecomp γ hQR hEig hP₁ hComp,
    ← diagonal_implicitEigenvalues_submatrix hr γ lam_hat]
  ext i j
  simp only [implicitEigenSquareP_def, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← e.sum_comp]
  simp [e]

/-- Leading block eigenvector equation
`shiftedCompactMatrix γ J K * P₁ = P₁ * Matrix.diagonal (fun i ↦ lam_hat i + 1 / γ)`. -/
theorem shiftedCompactMatrix_mul_P₁ {d r : ℕ} (γ : ℝ)
    {J Q P₁ : Matrix (Fin d) (Fin r) ℝ} {R K P_hat : Matrix (Fin r) (Fin r) ℝ}
    {lam_hat : Fin r → ℝ} {P₂ : Matrix (Fin d) (Fin (d - r)) ℝ}
    (hQR : IsThinQR J Q R) (hEig : IsSmallSymmEigen (R * K⁻¹ * Rᵀ) P_hat lam_hat)
    (hP₁ : P₁ = Q * P_hat) (hComp : IsOrthogonalCompletion P₁ P₂) :
    shiftedCompactMatrix γ J K * P₁ = P₁ * Matrix.diagonal (fun i ↦ lam_hat i + 1 / γ) := by
  rw [shiftedCompactMatrix_eq_block_eigendecomp γ hQR hEig hP₁ hComp, Matrix.mul_assoc,
    Matrix.transpose_fromCols, Matrix.fromRows_mul, hComp.1, hComp.2.1,
    implicitEigenBlockDiag_def, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp

/-- Complementary block eigenvector equation
`shiftedCompactMatrix γ J K * P₂ = (1 / γ) • P₂` corresponding to repeated eigenvalue `1 / γ`. -/
theorem shiftedCompactMatrix_mul_P₂ {d r : ℕ} (γ : ℝ)
    {J Q P₁ : Matrix (Fin d) (Fin r) ℝ} {R K P_hat : Matrix (Fin r) (Fin r) ℝ}
    {lam_hat : Fin r → ℝ} {P₂ : Matrix (Fin d) (Fin (d - r)) ℝ}
    (hQR : IsThinQR J Q R) (hEig : IsSmallSymmEigen (R * K⁻¹ * Rᵀ) P_hat lam_hat)
    (hP₁ : P₁ = Q * P_hat) (hComp : IsOrthogonalCompletion P₁ P₂) :
    shiftedCompactMatrix γ J K * P₂ = (1 / γ) • P₂ := by
  have h12 : P₁ᵀ * P₂ = 0 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congr_arg Matrix.transpose hComp.2.1
  rw [shiftedCompactMatrix_eq_block_eigendecomp γ hQR hEig hP₁ hComp, Matrix.mul_assoc,
    Matrix.transpose_fromCols, Matrix.fromRows_mul, h12, hComp.2.2.1,
    implicitEigenBlockDiag_def, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp

/-- Implicit scaled complementary projection identity in terms of `P₁`:
`(1 / γ) • (P₂ * P₂ᵀ) = (1 / γ) • (1 - P₁ * P₁ᵀ)`. -/
theorem complementary_projection_eq_sub_P₁ {d r : ℕ} (γ : ℝ)
    {P₁ : Matrix (Fin d) (Fin r) ℝ} {P₂ : Matrix (Fin d) (Fin (d - r)) ℝ}
    (hComp : IsOrthogonalCompletion P₁ P₂) :
    (1 / γ) • (P₂ * P₂ᵀ) = (1 / γ) • (1 - P₁ * P₁ᵀ) := by
  have hsub : P₂ * P₂ᵀ = 1 - P₁ * P₁ᵀ := eq_sub_of_add_eq' hComp.2.2.2
  rw [hsub]

/-- Implicit scaled complementary projection identity in terms of `Q` alone:
`(1 / γ) • (P₂ * P₂ᵀ) = (1 / γ) • (1 - Q * Qᵀ)` whenever `P₁ = Q * P_hat` with orthogonal
`P_hat`. -/
theorem complementary_projection_eq_sub_Q {d r : ℕ} (γ : ℝ)
    {Q P₁ : Matrix (Fin d) (Fin r) ℝ} {P_hat : Matrix (Fin r) (Fin r) ℝ}
    {P₂ : Matrix (Fin d) (Fin (d - r)) ℝ}
    (hP_hat : P_hat * P_hatᵀ = 1) (hP₁ : P₁ = Q * P_hat)
    (hComp : IsOrthogonalCompletion P₁ P₂) :
    (1 / γ) • (P₂ * P₂ᵀ) = (1 / γ) • (1 - Q * Qᵀ) := by
  rw [complementary_projection_eq_sub_P₁ γ hComp, hP₁, thinProjector_mul_orthogonal Q hP_hat]

/-- Trust-region shifting positive-definiteness criterion: under the implicit eigendecomposition of
`shiftedCompactMatrix γ J K` (`r ≤ d`), the shifted matrix `shiftedCompactMatrix γ J K + σ • 1` is
positive definite if and only if every leading shifted eigenvalue `lam_hat i + 1 / γ + σ` is
strictly positive and, when `r < d`, the bulk shifted eigenvalue `1 / γ + σ` is strictly
positive. -/
theorem posDef_shiftedCompactMatrix_add_smul_iff {d r : ℕ} (hr : r ≤ d) (γ σ : ℝ)
    {J Q P₁ : Matrix (Fin d) (Fin r) ℝ} {R K P_hat : Matrix (Fin r) (Fin r) ℝ}
    {lam_hat : Fin r → ℝ} {P₂ : Matrix (Fin d) (Fin (d - r)) ℝ}
    (hQR : IsThinQR J Q R) (hEig : IsSmallSymmEigen (R * K⁻¹ * Rᵀ) P_hat lam_hat)
    (hP₁ : P₁ = Q * P_hat) (hComp : IsOrthogonalCompletion P₁ P₂) :
    (shiftedCompactMatrix γ J K + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ↔
      (∀ i : Fin r, 0 < lam_hat i + 1 / γ + σ) ∧ (r < d → 0 < 1 / γ + σ) := by
  let P := implicitEigenSquareP hr P₁ P₂
  have hP_right : P * Pᵀ = 1 := implicitEigenSquareP_mul_transpose_self hr hComp
  have hP_unit : IsUnit P := isUnit_iff_exists_inv.mpr ⟨Pᵀ, hP_right⟩
  have hstar : star P = Pᵀ := Matrix.star_eq_conjTranspose P
  have hshift :
      shiftedCompactMatrix γ J K + σ • (1 : Matrix (Fin d) (Fin d) ℝ) =
        P * Matrix.diagonal (fun k : Fin d ↦ implicitEigenvalues hr γ lam_hat k + σ) * star P := by
    have hdiag_add :
        Matrix.diagonal (fun k : Fin d ↦ implicitEigenvalues hr γ lam_hat k + σ) =
          Matrix.diagonal (implicitEigenvalues hr γ lam_hat) +
            σ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hstar, shiftedCompactMatrix_eq_square_eigendecomp hr γ hQR hEig hP₁ hComp, hdiag_add,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hP_right]
  rw [hshift, hP_unit.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]
  constructor
  · intro hpos
    refine ⟨fun i ↦ ?_, fun hrd ↦ ?_⟩
    · simpa using hpos (splitIndexEquiv hr (Sum.inl i))
    · have hsub_pos : 0 < d - r := Nat.sub_pos_of_lt hrd
      simpa using hpos (splitIndexEquiv hr (Sum.inr ⟨0, hsub_pos⟩))
  · rintro ⟨hlead, hbulk⟩ k
    by_cases hk : (k : ℕ) < r
    · rw [implicitEigenvalues_of_lt hr γ lam_hat hk]
      exact hlead ⟨k, hk⟩
    · have hge : r ≤ (k : ℕ) := le_of_not_gt hk
      rw [implicitEigenvalues_of_ge hr γ lam_hat hge]
      exact hbulk (lt_of_le_of_lt hge k.isLt)

/-! ### Direct Instantiation on `compactBMatrix` -/

/-- Canonical index equivalence `Fin l ⊕ Fin l ≃ Fin (2 * l)` flattening the `2 × 2` block index of
`compactBOuter` and `compactBMiddle` to `Fin (2 * l)`. -/
def compactPairEquiv (l : ℕ) : Fin l ⊕ Fin l ≃ Fin (2 * l) :=
  finSumFinEquiv.trans (finCongr (two_mul l).symm)

/-- Definitional unfolding of `compactPairEquiv`. -/
theorem compactPairEquiv_def (l : ℕ) :
    compactPairEquiv l = finSumFinEquiv.trans (finCongr (two_mul l).symm) := rfl

@[simp, grind =]
theorem compactPairEquiv_apply_inl (l : ℕ) (i : Fin l) :
    (compactPairEquiv l (Sum.inl i) : ℕ) = i := by
  simp [compactPairEquiv_def]

@[simp, grind =]
theorem compactPairEquiv_apply_inr (l : ℕ) (i : Fin l) :
    (compactPairEquiv l (Sum.inr i) : ℕ) = l + i := by
  simp [compactPairEquiv_def, add_comm]

/-- Flattened `d × (2 * l)` outer factor of `compactBMatrix ((1 / γ) • 1) s y c`. -/
noncomputable def compactBOuterReindex {d l : ℕ} (γ : ℝ) (s y c : Fin l → Fin d → ℝ) :
    Matrix (Fin d) (Fin (2 * l)) ℝ :=
  (compactBOuter ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c).submatrix
    id (compactPairEquiv l).symm

/-- Definitional unfolding of `compactBOuterReindex`. -/
theorem compactBOuterReindex_def {d l : ℕ} (γ : ℝ) (s y c : Fin l → Fin d → ℝ) :
    compactBOuterReindex γ s y c =
      (compactBOuter ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c).submatrix
        id (compactPairEquiv l).symm := rfl

@[simp, grind =]
theorem compactBOuterReindex_apply {d l : ℕ} (γ : ℝ) (s y c : Fin l → Fin d → ℝ)
    (i : Fin d) (j : Fin (2 * l)) :
    compactBOuterReindex γ s y c i j =
      compactBOuter ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c i
        ((compactPairEquiv l).symm j) := rfl

/-- Flattened `(2 * l) × (2 * l)` symmetric middle matrix of
`compactBMatrix ((1 / γ) • 1) s y c`. -/
noncomputable def compactBMiddleReindex {d l : ℕ} (γ : ℝ) (s y c : Fin l → Fin d → ℝ) :
    Matrix (Fin (2 * l)) (Fin (2 * l)) ℝ :=
  (compactBMiddle ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c).submatrix
    (compactPairEquiv l).symm (compactPairEquiv l).symm

/-- Definitional unfolding of `compactBMiddleReindex`. -/
theorem compactBMiddleReindex_def {d l : ℕ} (γ : ℝ) (s y c : Fin l → Fin d → ℝ) :
    compactBMiddleReindex γ s y c =
      (compactBMiddle ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c).submatrix
        (compactPairEquiv l).symm (compactPairEquiv l).symm := rfl

@[simp, grind =]
theorem compactBMiddleReindex_apply {d l : ℕ} (γ : ℝ) (s y c : Fin l → Fin d → ℝ)
    (i j : Fin (2 * l)) :
    compactBMiddleReindex γ s y c i j =
      compactBMiddle ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c
        ((compactPairEquiv l).symm i) ((compactPairEquiv l).symm j) := rfl

/-- `compactBMiddleReindex γ s y c` is symmetric for all `γ`, `s`, `y`, `c`. -/
theorem isSymm_compactBMiddleReindex {d l : ℕ} (γ : ℝ) (s y c : Fin l → Fin d → ℝ) :
    (compactBMiddleReindex γ s y c).IsSymm := by
  have hB₀ : ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hMid := isSymm_compactBMiddle hB₀ s y c
  rw [compactBMiddleReindex_def]
  exact hMid.submatrix _

/-- With scaled-identity initialization `B₀ = (1 / γ) • 1`, the direct-Hessian compact matrix
`compactBMatrix ((1 / γ) • 1) s y c` coincides identically with
`shiftedCompactMatrix γ (compactBOuterReindex γ s y c) (compactBMiddleReindex γ s y c)`. -/
theorem compactBMatrix_eq_shiftedCompactMatrix {d l : ℕ} (γ : ℝ) (s y c : Fin l → Fin d → ℝ) :
    compactBMatrix ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c =
      shiftedCompactMatrix γ (compactBOuterReindex γ s y c) (compactBMiddleReindex γ s y c) := by
  let e := compactPairEquiv l
  rw [compactBMatrix_def, shiftedCompactMatrix_def, compactBOuterReindex_def,
    compactBMiddleReindex_def, Matrix.inv_submatrix_equiv]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← e.sum_comp]
  simp [e]

/-- Unconditional existence of the complete implicit eigendecomposition for the direct-Hessian
compact representation `compactBMatrix ((1 / γ) • 1) s y c` whenever `2 * l ≤ d`, yielding the thin
QR factors `(Q, R)`, the small `2l × 2l` spectral factors `(P_hat, lam_hat)`, the implicit
orthogonal complement `P₂`, the full `d × d` orthogonal eigenvector matrix `P`, the complementary
projector identities, and the trust-region shift positive-definiteness equivalence. -/
theorem exists_compactBMatrix_eigendecomposition {d l : ℕ} (hl : 2 * l ≤ d) (γ : ℝ)
    (s y c : Fin l → Fin d → ℝ) :
    ∃ (Q : Matrix (Fin d) (Fin (2 * l)) ℝ)
      (R P_hat : Matrix (Fin (2 * l)) (Fin (2 * l)) ℝ)
      (lam_hat : Fin (2 * l) → ℝ)
      (P₂ : Matrix (Fin d) (Fin (d - 2 * l)) ℝ),
      let J := compactBOuterReindex γ s y c
      let K := compactBMiddleReindex γ s y c
      let P₁ := Q * P_hat
      let P := implicitEigenSquareP hl P₁ P₂
      let B := compactBMatrix ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c
      IsThinQR J Q R ∧
        IsSmallSymmEigen (R * K⁻¹ * Rᵀ) P_hat lam_hat ∧
        IsOrthogonalCompletion P₁ P₂ ∧
        Pᵀ * P = 1 ∧
        P * Pᵀ = 1 ∧
        B = P * Matrix.diagonal (implicitEigenvalues hl γ lam_hat) * Pᵀ ∧
        B * P₁ = P₁ * Matrix.diagonal (fun i ↦ lam_hat i + 1 / γ) ∧
        B * P₂ = (1 / γ) • P₂ ∧
        (1 / γ) • (P₂ * P₂ᵀ) = (1 / γ) • (1 - P₁ * P₁ᵀ) ∧
        (1 / γ) • (P₂ * P₂ᵀ) = (1 / γ) • (1 - Q * Qᵀ) ∧
        (∀ σ : ℝ,
          (B + σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ↔
            (∀ i : Fin (2 * l), 0 < lam_hat i + 1 / γ + σ) ∧ (2 * l < d → 0 < 1 / γ + σ)) := by
  let J := compactBOuterReindex γ s y c
  let K := compactBMiddleReindex γ s y c
  obtain ⟨Q, R, hQR⟩ := exists_thinQR hl J
  obtain ⟨P_hat, lam_hat, hEig⟩ :=
    exists_smallSymmEigen_middle (isSymm_compactBMiddleReindex γ s y c) R
  let P₁ := Q * P_hat
  have hP₁_ortho : P₁ᵀ * P₁ = 1 := thinOrthonormal_mul_orthogonal hQR.1 hEig.1
  obtain ⟨P₂, hComp⟩ := exists_orthogonalCompletion hl hP₁_ortho
  refine ⟨Q, R, P_hat, lam_hat, P₂, hQR, hEig, hComp,
    transpose_implicitEigenSquareP_mul_self hl hComp,
    implicitEigenSquareP_mul_transpose_self hl hComp, ?_, ?_, ?_,
    complementary_projection_eq_sub_P₁ γ hComp,
    complementary_projection_eq_sub_Q γ hEig.2.1 rfl hComp, ?_⟩
  · rw [compactBMatrix_eq_shiftedCompactMatrix]
    exact shiftedCompactMatrix_eq_square_eigendecomp hl γ hQR hEig rfl hComp
  · rw [compactBMatrix_eq_shiftedCompactMatrix]
    exact shiftedCompactMatrix_mul_P₁ γ hQR hEig rfl hComp
  · rw [compactBMatrix_eq_shiftedCompactMatrix]
    exact shiftedCompactMatrix_mul_P₂ γ hQR hEig rfl hComp
  · intro σ
    rw [compactBMatrix_eq_shiftedCompactMatrix]
    exact posDef_shiftedCompactMatrix_add_smul_iff hl γ σ hQR hEig rfl hComp

/-- Every direct-Hessian compact matrix `compactBMatrix ((1 / γ) • 1) s y c` (`2 * l ≤ d`) admits a
nonnegative trust-region shift `σ ≥ 0` making `compactBMatrix ((1 / γ) • 1) s y c + σ • 1` strictly
positive definite. -/
theorem exists_nonneg_shift_posDef_compactBMatrix {d l : ℕ} (hl : 2 * l ≤ d) (γ : ℝ)
    (s y c : Fin l → Fin d → ℝ) :
    ∃ σ : ℝ, 0 ≤ σ ∧
      (compactBMatrix ((1 / γ) • (1 : Matrix (Fin d) (Fin d) ℝ)) s y c +
        σ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  obtain ⟨Q, R, P_hat, lam_hat, P₂, _, _, _, _, _, _, _, _, _, _, hpos_iff⟩ :=
    exists_compactBMatrix_eigendecomposition hl γ s y c
  let S : Finset ℝ := Finset.univ.image (fun i : Fin (2 * l) ↦ -(lam_hat i + 1 / γ)) ∪
    {0, -(1 / γ)}
  have h0_mem : (0 : ℝ) ∈ S := by simp [S]
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  let σ : ℝ := S.max' hS_ne + 1
  have hσ_nonneg : 0 ≤ σ := by
    have h0_le : 0 ≤ S.max' hS_ne := Finset.le_max' S 0 h0_mem
    linarith
  refine ⟨σ, hσ_nonneg, (hpos_iff σ).mpr ⟨fun i ↦ ?_, fun _ ↦ ?_⟩⟩
  · have hi_mem : -(lam_hat i + 1 / γ) ∈ S := by
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl ⟨i, rfl⟩
    have hi_le : -(lam_hat i + 1 / γ) ≤ S.max' hS_ne := Finset.le_max' S _ hi_mem
    dsimp only [σ]
    linarith
  · have hbulk_mem : -(1 / γ) ∈ S := by simp [S]
    have hbulk_le : -(1 / γ) ≤ S.max' hS_ne := Finset.le_max' S _ hbulk_mem
    dsimp only [σ]
    linarith

end Papers.arxiv_2403_12206
