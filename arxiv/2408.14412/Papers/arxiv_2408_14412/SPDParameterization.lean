module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas P. Nurre, Saeid Tafazzol, Ehsan
   Taheri, "Expanding the Class of Quadratic Control-Lyapunov Functions for Low-Thrust
   Trajectory Optimization", arXiv:2408.14412 (v2), https://arxiv.org/abs/2408.14412v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2408_14412.HypersphericalRotation

import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Parameterization of Symmetric Positive-Definite Weighting Matrices

This module formalizes the minimal-parameter spectral construction of symmetric and symmetric
positive-definite `N × N` weighting matrices from `arXiv:2408.14412v2`, together with surjectivity
under simple box constraints, non-redundancy of degrees of freedom, strict enlargement over the
standard diagonal weighting family for `2 ≤ N`, and verification of the concrete `6 × 6` benchmark
weighting matrices from Case E, Run 5, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_14412.diagonalWeightMatrix` and `Papers.arxiv_2408_14412.spectralMatrix`:
  standard diagonal weighting matrices and eigendecomposition products
  `Q * Matrix.diagonal lam * Qᵀ` with symmetry, outer-product column expansion, and
  positive-definiteness equivalence for orthogonal `Q`.
* `Papers.arxiv_2408_14412.spdParameterization` and
  `Papers.arxiv_2408_14412.algorithm1SPDParameterization`: full `N × N` weighting matrix
  parameterizations built from `hypersphericalRotation` and general `algorithm1Rotation` frames,
  proved symmetric and positive definite if and only if all eigenvalue parameters are positive.
* `Papers.arxiv_2408_14412.exists_spdParameterization_eq_of_isSymm`,
  `Papers.arxiv_2408_14412.exists_spdParameterization_eq_of_posDef`, and
  `Papers.arxiv_2408_14412.exists_algorithm1SPDParameterization_eq_of_posDef`: surjectivity of
  box-constrained angle and eigenvalue parameters onto all symmetric and symmetric
  positive-definite `N × N` real matrices.
* `Papers.arxiv_2408_14412.diagonalPosDefFamily`, `Papers.arxiv_2408_14412.fullPosDefFamily`,
  `Papers.arxiv_2408_14412.fullPosDefFamily_eq_setOf_posDef`, and
  `Papers.arxiv_2408_14412.diagonalPosDefFamily_ssubset_fullPosDefFamily`: set characterization
  of the box-constrained full positive-definite family and strict enlargement over the diagonal
  positive-definite family whenever `2 ≤ N`.
* `Papers.arxiv_2408_14412.spdParameterCount`,
  `Papers.arxiv_2408_14412.symmetricMatrixSubmodule`,
  `Papers.arxiv_2408_14412.symmetricMatrixLinearEquivSym2`, and
  `Papers.arxiv_2408_14412.finrank_spdParameters_eq_finrank_symmetric`: parameter count
  `N * (N + 1) / 2` and dimension equality between `HypersphericalAngles N × (Fin N → ℝ)` and the
  subspace of real `N × N` symmetric matrices, confirming zero redundant degrees of freedom.
* `Papers.arxiv_2408_14412.caseERun5K1`, `Papers.arxiv_2408_14412.caseERun5K2`,
  `Papers.arxiv_2408_14412.posDef_caseERun5K1`, `Papers.arxiv_2408_14412.posDef_caseERun5K2`,
  `Papers.arxiv_2408_14412.caseERun5K2_eigenvalues_mem_Ioo`, and
  `Papers.arxiv_2408_14412.exists_spdParameterization_eq_caseERun5K2`: exact `6 × 6` diagonal and
  full weighting matrices reported for Case E, Run 5, with proofs of symmetry, positive
  definiteness, non-diagonality, eigenvalue bounds in `(0, 100)`, and box-constrained spectral
  realizability.

## Source correspondence

* Diagonal vs. full spectral weighting matrices and `\label{eq:spectral}` (`main.tex` lines 79,
  83–87, 91–97): `diagonalWeightMatrix`, `posDef_diagonalWeightMatrix_iff`, `spectralMatrix`,
  `spectralMatrix_apply`, `posDef_spectralMatrix_iff`, `spdParameterization`,
  `algorithm1SPDParameterization`, `posDef_spdParameterization_iff`,
  `posDef_algorithm1SPDParameterization_iff`.
* Surjectivity of the box-constrained spectral parameterization onto symmetric and positive-definite
  matrices and strict enlargement of the weighting matrix class (`main.tex` lines 64, 83–87,
  91–97, 115, 140): `exists_spdParameterization_eq_of_isSymm`,
  `exists_spdParameterization_eq_of_posDef`, `exists_algorithm1SPDParameterization_eq_of_posDef`,
  `diagonalPosDefFamily`, `fullPosDefFamily`, `fullPosDefFamily_eq_setOf_posDef`,
  `diagonalPosDefFamily_subset_fullPosDefFamily`, `diagonalPosDefFamily_ssubset_fullPosDefFamily`.
* Parameter count `N(N - 1)/2 + N = N(N + 1)/2` and non-redundancy against the space of `N × N`
  symmetric matrices (`main.tex` lines 140–141): `spdParameterCount`, `spdParameterCount_eq`,
  `symmetricMatrixSubmodule`, `symmetricMatrixLinearEquivSym2`,
  `finrank_symmetricMatrixSubmodule`, `finrank_spdParameters_eq_finrank_symmetric`.
* Case E, Run 5 optimized `6 × 6` diagonal and full weighting matrices and eigenvalue bounds in
  `(0, 100)` (`main.tex` lines 209, 229–243): `caseERun5K1`, `caseERun5K2`,
  `posDef_caseERun5K1`, `isSymm_caseERun5K2`, `caseERun5K2_not_mem_diagonalPosDefFamily`,
  `posDef_caseERun5K2`, `caseERun5K2_eigenvalues_mem_Ioo`,
  `exists_spdParameterization_eq_caseERun5K2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14412

open scoped ComplexOrder Matrix

/-! ### Diagonal and spectral weighting matrix families -/

/-- Standard `N × N` diagonal weighting matrix constructed from diagonal entries `k : Fin N → ℝ`. -/
def diagonalWeightMatrix {N : ℕ} (k : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal k

/-- Definitional unfolding of `diagonalWeightMatrix`. -/
theorem diagonalWeightMatrix_def {N : ℕ} (k : Fin N → ℝ) :
    diagonalWeightMatrix k = Matrix.diagonal k := by
  rfl

/-- Diagonal entry `(i, i)` of `diagonalWeightMatrix k` is `k i`. -/
@[simp, grind =]
theorem diagonalWeightMatrix_apply_same {N : ℕ} (k : Fin N → ℝ) (i : Fin N) :
    diagonalWeightMatrix k i i = k i := by
  simp [diagonalWeightMatrix]

/-- Off-diagonal entry `(i, j)` of `diagonalWeightMatrix k` vanishes for `i ≠ j`. -/
theorem diagonalWeightMatrix_apply_ne {N : ℕ} (k : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    diagonalWeightMatrix k i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

/-- Every `diagonalWeightMatrix k` is symmetric. -/
@[simp]
theorem isSymm_diagonalWeightMatrix {N : ℕ} (k : Fin N → ℝ) :
    (diagonalWeightMatrix k).IsSymm :=
  Matrix.isSymm_diagonal k

/-- `diagonalWeightMatrix k` is positive definite if and only if every diagonal weight `k i` is
strictly positive. -/
@[simp, grind =]
theorem posDef_diagonalWeightMatrix_iff {N : ℕ} {k : Fin N → ℝ} :
    (diagonalWeightMatrix k).PosDef ↔ ∀ i : Fin N, 0 < k i :=
  Matrix.posDef_diagonal_iff

/-- Matrix `Q * Matrix.diagonal lam * Qᵀ` formed from an eigenvector matrix `Q` and diagonal
entries `lam : Fin N → ℝ`. -/
def spectralMatrix {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Q * Matrix.diagonal lam * Qᵀ

/-- Definitional unfolding of `spectralMatrix`. -/
theorem spectralMatrix_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    spectralMatrix Q lam = Q * Matrix.diagonal lam * Qᵀ := by
  rfl

/-- At the identity frame `1`, `spectralMatrix` reduces to `diagonalWeightMatrix`. -/
@[simp, grind =]
theorem spectralMatrix_one {N : ℕ} (lam : Fin N → ℝ) :
    spectralMatrix (1 : Matrix (Fin N) (Fin N) ℝ) lam = diagonalWeightMatrix lam := by
  simp [spectralMatrix, diagonalWeightMatrix]

/-- Every `spectralMatrix Q lam` is symmetric. -/
@[simp]
theorem isSymm_spectralMatrix {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    (spectralMatrix Q lam).IsSymm := by
  rw [Matrix.IsSymm, spectralMatrix, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Outer-product column expansion of `spectralMatrix Q lam` at entry `(r, c)`. -/
@[simp, grind =]
theorem spectralMatrix_apply {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ)
    (r c : Fin N) :
    spectralMatrix Q lam r c = ∑ j : Fin N, lam j * Q r j * Q c j := by
  rw [spectralMatrix, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

/-- Quadratic form identity for `spectralMatrix Q lam`. -/
theorem dotProduct_mulVec_spectralMatrix {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ)
    (x : Fin N → ℝ) :
    x ⬝ᵥ spectralMatrix Q lam *ᵥ x = ∑ j : Fin N, lam j * (Qᵀ *ᵥ x) j ^ 2 := by
  calc
    x ⬝ᵥ spectralMatrix Q lam *ᵥ x
      = (x ᵥ* Q) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Qᵀ *ᵥ x)) := by
        rw [spectralMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
    _ = (Qᵀ *ᵥ x) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Qᵀ *ᵥ x)) := by
        rw [Matrix.mulVec_transpose]
    _ = ∑ j : Fin N, lam j * (Qᵀ *ᵥ x) j ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- If each column of `Q₁` agrees up to a unit sign `±1` with the corresponding column of `Q₂`,
then `spectralMatrix Q₁ lam = spectralMatrix Q₂ lam`. -/
theorem spectralMatrix_eq_of_col_eq_up_to_sign {N : ℕ} {Q₁ Q₂ : Matrix (Fin N) (Fin N) ℝ}
    (lam : Fin N → ℝ)
    (hcols : ∀ j : Fin N, ∃ s ∈ ({1, -1} : Set ℝ), Q₁.col j = s • Q₂.col j) :
    spectralMatrix Q₁ lam = spectralMatrix Q₂ lam := by
  ext r c
  rw [spectralMatrix_apply, spectralMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨s, hs, hj⟩ := hcols j
  have hr : Q₁ r j = s * Q₂ r j := by simpa [Matrix.col_apply] using congr_fun hj r
  have hc : Q₁ c j = s * Q₂ c j := by simpa [Matrix.col_apply] using congr_fun hj c
  have hsq : s ^ 2 = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  calc
    lam j * Q₁ r j * Q₁ c j = lam j * (s ^ 2) * Q₂ r j * Q₂ c j := by rw [hr, hc]; ring
    _ = lam j * Q₂ r j * Q₂ c j := by rw [hsq, mul_one]

/-- For any orthogonal matrix `Q ∈ O(N)`, `spectralMatrix Q lam` is positive definite if and only
if every eigenvalue parameter `lam i` is strictly positive. -/
theorem posDef_spectralMatrix_iff {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) {lam : Fin N → ℝ} :
    (spectralMatrix Q lam).PosDef ↔ ∀ i : Fin N, 0 < lam i := by
  have hQ_unit : IsUnit Q := by
    refine ⟨⟨Q, Qᵀ, (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp hQ,
      (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hQ⟩, rfl⟩
  have hstar : star Q = Qᵀ := rfl
  rw [spectralMatrix, ← hstar, Matrix.IsUnit.posDef_star_right_conjugate_iff hQ_unit,
    Matrix.posDef_diagonal_iff]

/-- Full `N × N` symmetric weighting matrix parameterization `Q(θ) Λ Q(θ)ᵀ` using the canonical
oriented hyperspherical rotation matrix `hypersphericalRotation θ`. -/
noncomputable def spdParameterization {N : ℕ} (θ : HypersphericalAngles N) (lam : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  spectralMatrix (hypersphericalRotation θ) lam

/-- Definitional unfolding of `spdParameterization`. -/
theorem spdParameterization_def {N : ℕ} (θ : HypersphericalAngles N) (lam : Fin N → ℝ) :
    spdParameterization θ lam = spectralMatrix (hypersphericalRotation θ) lam := by
  rfl

/-- General `N × N` symmetric weighting matrix parameterization associated with an arbitrary valid
null-space orthonormal basis routine `C : NullSpaceBasisChoice N`. -/
noncomputable def algorithm1SPDParameterization {N : ℕ} (C : NullSpaceBasisChoice N)
    (θ : HypersphericalAngles N) (lam : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  spectralMatrix (algorithm1Rotation C θ) lam

/-- Definitional unfolding of `algorithm1SPDParameterization`. -/
theorem algorithm1SPDParameterization_def {N : ℕ} (C : NullSpaceBasisChoice N)
    (θ : HypersphericalAngles N) (lam : Fin N → ℝ) :
    algorithm1SPDParameterization C θ lam = spectralMatrix (algorithm1Rotation C θ) lam := by
  rfl

/-- Every matrix produced by `spdParameterization θ lam` is symmetric. -/
@[simp]
theorem isSymm_spdParameterization {N : ℕ} (θ : HypersphericalAngles N) (lam : Fin N → ℝ) :
    (spdParameterization θ lam).IsSymm :=
  isSymm_spectralMatrix (hypersphericalRotation θ) lam

/-- Every matrix produced by `algorithm1SPDParameterization C θ lam` is symmetric. -/
@[simp]
theorem isSymm_algorithm1SPDParameterization {N : ℕ} (C : NullSpaceBasisChoice N)
    (θ : HypersphericalAngles N) (lam : Fin N → ℝ) :
    (algorithm1SPDParameterization C θ lam).IsSymm :=
  isSymm_spectralMatrix (algorithm1Rotation C θ) lam

/-- At zero angles, `spdParameterization` reduces to `diagonalWeightMatrix`. -/
@[simp, grind =]
theorem spdParameterization_zero_angles {N : ℕ} (lam : Fin N → ℝ) :
    spdParameterization (0 : HypersphericalAngles N) lam = diagonalWeightMatrix lam := by
  rw [spdParameterization_def, hypersphericalRotation_zero, spectralMatrix_one]

/-- `spdParameterization θ lam` is positive definite if and only if all eigenvalue parameters
`lam i` are strictly positive. -/
@[simp, grind =]
theorem posDef_spdParameterization_iff {N : ℕ} {θ : HypersphericalAngles N} {lam : Fin N → ℝ} :
    (spdParameterization θ lam).PosDef ↔ ∀ i : Fin N, 0 < lam i :=
  posDef_spectralMatrix_iff (hypersphericalRotation_mem_orthogonalGroup θ)

/-- `algorithm1SPDParameterization C θ lam` is positive definite if and only if all eigenvalue
parameters `lam i` are strictly positive. -/
@[simp, grind =]
theorem posDef_algorithm1SPDParameterization_iff {N : ℕ} (C : NullSpaceBasisChoice N)
    {θ : HypersphericalAngles N} {lam : Fin N → ℝ} :
    (algorithm1SPDParameterization C θ lam).PosDef ↔ ∀ i : Fin N, 0 < lam i :=
  posDef_spectralMatrix_iff (algorithm1Rotation_mem_orthogonalGroup C θ)

/-! ### Surjectivity onto symmetric and symmetric positive-definite matrices -/

private theorem spectralMatrix_eigenvectorUnitary_eq {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsHermitian) :
    spectralMatrix (hK.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) hK.eigenvalues = K := by
  have hspec := hK.spectral_theorem
  have hdiag : (RCLike.ofReal ∘ hK.eigenvalues : Fin N → ℝ) = hK.eigenvalues := rfl
  have hstar :
      star (hK.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) =
        (hK.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ := rfl
  rw [Unitary.conjStarAlgAut_apply, hdiag, hstar] at hspec
  exact hspec.symm

private theorem eigenvectorUnitary_mem_orthogonalGroup {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsHermitian) :
    (hK.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) ∈ Matrix.orthogonalGroup (Fin N) ℝ :=
  hK.eigenvectorUnitary.2

private theorem exists_specialOrthogonal_spectralMatrix_eq {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin N) ℝ) (lam : Fin N → ℝ) :
    ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin N) ℝ,
      spectralMatrix Q lam = spectralMatrix U lam := by
  have hdet_sq : U.det ^ 2 = 1 := by
    have h1 := congr_arg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp hU)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
  rcases sq_eq_one_iff.mp hdet_sq with hdet1 | hdet_neg1
  · exact ⟨U, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hU, hdet1⟩, rfl⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exfalso
      have hdet0 : U.det = 1 := by simp
      linarith
    · let c_last : Fin N := ⟨N - 1, by omega⟩
      let Q : Matrix (Fin N) (Fin N) ℝ := U.updateCol c_last ((-1 : ℝ) • U.col c_last)
      have hQ_det : Q.det = 1 := by
        dsimp only [Q]
        rw [Matrix.det_updateCol_smul, show U.updateCol c_last (U.col c_last) = U from
          Matrix.updateCol_eq_self U c_last, hdet_neg1]
        ring
      have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
        have hUtU := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hU
        rw [Matrix.mem_orthogonalGroup_iff', ← Matrix.ext_iff]
        intro j₁ j₂
        have hj₁₂ := congr_fun (congr_fun hUtU j₁) j₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply] at hj₁₂ ⊢
        by_cases h₁ : j₁ = c_last <;> by_cases h₂ : j₂ = c_last
        · subst h₁; subst h₂
          have hsum : (∑ x : Fin N, Q x c_last * Q x c_last) =
              ∑ x : Fin N, U x c_last * U x c_last := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [Q]
          rw [hsum]; exact hj₁₂
        · subst h₁
          have hsum : (∑ x : Fin N, Q x c_last * Q x j₂) =
              -(∑ x : Fin N, U x c_last * U x j₂) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [Q, Matrix.updateCol_ne h₂]
          have hne : c_last ≠ j₂ := Ne.symm h₂
          rw [Matrix.one_apply_ne hne] at hj₁₂ ⊢
          rw [hsum, hj₁₂, neg_zero]
        · subst h₂
          have hsum : (∑ x : Fin N, Q x j₁ * Q x c_last) =
              -(∑ x : Fin N, U x j₁ * U x c_last) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [Q, Matrix.updateCol_ne h₁]
          rw [Matrix.one_apply_ne h₁] at hj₁₂ ⊢
          rw [hsum, hj₁₂, neg_zero]
        · have hsum : (∑ x : Fin N, Q x j₁ * Q x j₂) = ∑ x : Fin N, U x j₁ * U x j₂ := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp [Q, Matrix.updateCol_ne h₁, Matrix.updateCol_ne h₂]
          rw [hsum]; exact hj₁₂
      have hQ_spec : spectralMatrix Q lam = spectralMatrix U lam := by
        refine spectralMatrix_eq_of_col_eq_up_to_sign lam fun j ↦ ?_
        by_cases hj : j = c_last
        · subst hj
          refine ⟨-1, by simp, ?_⟩
          ext r; simp [Q]
        · refine ⟨1, by simp, ?_⟩
          ext r; simp [Q, Matrix.updateCol_ne hj]
      exact ⟨Q, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hQ_orth, hQ_det⟩, hQ_spec⟩

/-- Every real symmetric `N × N` matrix `K` is realized by `spdParameterization θ` at its
eigenvalues for some box-constrained angle array `θ`. -/
theorem exists_spdParameterization_eq_of_isSymm {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.IsSymm) :
    ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧
      spdParameterization θ (Matrix.isHermitian_iff_isSymm.mpr hK).eigenvalues = K := by
  let hH : K.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hK
  obtain ⟨Q, hQ_SO, hQ_spec⟩ :=
    exists_specialOrthogonal_spectralMatrix_eq (eigenvectorUnitary_mem_orthogonalGroup hH)
      hH.eigenvalues
  obtain ⟨θ, hθ_box, hθ_eq⟩ := exists_hypersphericalRotation_eq_of_mem_specialOrthogonalGroup hQ_SO
  refine ⟨θ, hθ_box, ?_⟩
  rw [spdParameterization_def, hθ_eq, hQ_spec]
  exact spectralMatrix_eigenvectorUnitary_eq hH

/-- Every real symmetric positive-definite `N × N` matrix `K` is realized by
`spdParameterization θ lam` for box-constrained angles `θ` and strictly positive eigenvalues `lam`.
-/
theorem exists_spdParameterization_eq_of_posDef {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosDef) :
    ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧
      ∃ lam : Fin N → ℝ, (∀ i, 0 < lam i) ∧
        lam = hK.isHermitian.eigenvalues ∧ spdParameterization θ lam = K := by
  obtain ⟨θ, hθ_box, hθ_eq⟩ := exists_spdParameterization_eq_of_isSymm hK.isHermitian.isSymm
  have hH_eq : Matrix.isHermitian_iff_isSymm.mpr hK.isHermitian.isSymm = hK.isHermitian :=
    Subsingleton.elim _ _
  rw [hH_eq] at hθ_eq
  exact ⟨θ, hθ_box, hK.isHermitian.eigenvalues, fun i ↦ hK.eigenvalues_pos i, rfl, hθ_eq⟩

/-- For any valid null-space orthonormal basis routine `C : NullSpaceBasisChoice N`, every real
symmetric positive-definite `N × N` matrix `K` is realized by
`algorithm1SPDParameterization C θ lam` with box-constrained angles `θ` and strictly positive
eigenvalues `lam`. -/
theorem exists_algorithm1SPDParameterization_eq_of_posDef {N : ℕ} (C : NullSpaceBasisChoice N)
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosDef) :
    ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧
      ∃ lam : Fin N → ℝ, (∀ i, 0 < lam i) ∧
        lam = hK.isHermitian.eigenvalues ∧ algorithm1SPDParameterization C θ lam = K := by
  let hH : K.IsHermitian := hK.isHermitian
  obtain ⟨θ, hθ_box, s, hs_mem, hcols⟩ :=
    exists_algorithm1Rotation_col_eq_up_to_last_sign C (eigenvectorUnitary_mem_orthogonalGroup hH)
  refine ⟨θ, hθ_box, hH.eigenvalues, fun i ↦ hK.eigenvalues_pos i, rfl, ?_⟩
  rw [algorithm1SPDParameterization_def]
  refine (spectralMatrix_eq_of_col_eq_up_to_sign hH.eigenvalues fun j ↦ ?_).trans
    (spectralMatrix_eigenvectorUnitary_eq hH)
  have hj := hcols j
  by_cases hlt : j.1 + 1 < N
  · simp only [hlt, ↓reduceIte] at hj
    exact ⟨1, by simp, by rw [hj, one_smul]⟩
  · simp only [hlt, ↓reduceIte] at hj
    exact ⟨s, hs_mem, hj⟩

/-! ### Enlargement of the positive-definite weighting matrix family -/

/-- Family of `N × N` diagonal positive-definite weighting matrices. -/
def diagonalPosDefFamily (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {K | ∃ k : Fin N → ℝ, (∀ i, 0 < k i) ∧ K = diagonalWeightMatrix k}

/-- Membership characterization for `diagonalPosDefFamily`. -/
theorem mem_diagonalPosDefFamily_iff {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} :
    K ∈ diagonalPosDefFamily N ↔
      ∃ k : Fin N → ℝ, (∀ i, 0 < k i) ∧ K = diagonalWeightMatrix k := by
  rfl

/-- Box-constrained full positive-definite weighting matrix family generated by
`spdParameterization`. -/
def fullPosDefFamily (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
  {K | ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧
    ∃ lam : Fin N → ℝ, (∀ i, 0 < lam i) ∧ K = spdParameterization θ lam}

/-- Membership characterization for `fullPosDefFamily`. -/
theorem mem_fullPosDefFamily_iff {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} :
    K ∈ fullPosDefFamily N ↔
      ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧
        ∃ lam : Fin N → ℝ, (∀ i, 0 < lam i) ∧ K = spdParameterization θ lam := by
  rfl

/-- The box-constrained full family `fullPosDefFamily N` equals the set of all `N × N` positive
definite real matrices. -/
theorem fullPosDefFamily_eq_setOf_posDef (N : ℕ) :
    fullPosDefFamily N = {K : Matrix (Fin N) (Fin N) ℝ | K.PosDef} := by
  ext K
  simp only [mem_fullPosDefFamily_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, _, lam, hlam, rfl⟩
    exact posDef_spdParameterization_iff.mpr hlam
  · intro hK
    obtain ⟨θ, hθ_box, lam, hlam, _, hK_eq⟩ := exists_spdParameterization_eq_of_posDef hK
    exact ⟨θ, hθ_box, lam, hlam, hK_eq.symm⟩

/-- Every diagonal positive-definite matrix belongs to the full positive-definite family. -/
theorem diagonalPosDefFamily_subset_fullPosDefFamily (N : ℕ) :
    diagonalPosDefFamily N ⊆ fullPosDefFamily N := by
  rintro K ⟨k, hk, rfl⟩
  exact ⟨0, anglesInBox_zero, k, hk, (spdParameterization_zero_angles k).symm⟩

/-- For ambient dimension `2 ≤ N`, the full positive-definite weighting matrix family strictly
enlarges the diagonal positive-definite family. -/
theorem diagonalPosDefFamily_ssubset_fullPosDefFamily {N : ℕ} (hN : 2 ≤ N) :
    diagonalPosDefFamily N ⊂ fullPosDefFamily N := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨diagonalPosDefFamily_subset_fullPosDefFamily N, ?_⟩
  intro h_eq
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let u : Fin N → ℝ := Pi.single i₀ 1 + Pi.single i₁ 1
  let W : Matrix (Fin N) (Fin N) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ) + Matrix.vecMulVec u u
  have hW_posDef : W.PosDef := by
    have hpsd : (Matrix.vecMulVec u u).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star u
    exact Matrix.PosDef.one.add_posSemidef hpsd
  have hW_mem_full : W ∈ fullPosDefFamily N := by
    rw [fullPosDefFamily_eq_setOf_posDef]
    exact hW_posDef
  rw [← h_eq] at hW_mem_full
  obtain ⟨k, _, hWk⟩ := hW_mem_full
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hoff_zero : W i₀ i₁ = 0 := by
    rw [hWk, diagonalWeightMatrix_apply_ne k hi₀₁]
  have hoff_one : W i₀ i₁ = 1 := by
    simp [W, u, Matrix.vecMulVec_apply, hi₀₁, hi₀₁.symm]
  linarith

/-! ### Minimal degrees of freedom and non-redundancy -/

/-- Total number of real decision parameters (`N(N - 1)/2` angles plus `N` eigenvalues) used by
`spdParameterization` in dimension `N`. -/
def spdParameterCount (N : ℕ) : ℕ :=
  (∑ i : Fin N, (N - 1 - i.1)) + N

/-- Definitional unfolding of `spdParameterCount`. -/
theorem spdParameterCount_def (N : ℕ) :
    spdParameterCount N = (∑ i : Fin N, (N - 1 - i.1)) + N := by
  rfl

/-- Closed-form expression `N * (N + 1) / 2` for `spdParameterCount N`. -/
theorem spdParameterCount_eq (N : ℕ) : spdParameterCount N = N * (N + 1) / 2 := by
  rw [spdParameterCount, sum_angle_counts]
  cases N with
  | zero => simp
  | succ m =>
    have hsub : m + 1 - 1 = m := by omega
    have hmul : (m + 1) * (m + 2) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [hsub, hmul, Nat.add_mul_div_left _ _ (by positivity : 0 < 2)]

/-- `ℝ`-linear subspace of symmetric `N × N` real matrices. -/
def symmetricMatrixSubmodule (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℝ) where
  carrier := {K | K.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ hA := hA.smul c

/-- Membership in `symmetricMatrixSubmodule N` is equivalent to `Matrix.IsSymm`. -/
@[simp, grind =]
theorem mem_symmetricMatrixSubmodule_iff {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} :
    K ∈ symmetricMatrixSubmodule N ↔ K.IsSymm := by
  rfl

/-- `ℝ`-linear equivalence between `symmetricMatrixSubmodule N` and functions on unordered index
pairs `Sym2 (Fin N) → ℝ`. -/
def symmetricMatrixLinearEquivSym2 (N : ℕ) :
    symmetricMatrixSubmodule N ≃ₗ[ℝ] (Sym2 (Fin N) → ℝ) where
  toFun K := Sym2.lift ⟨fun i j ↦ K.1 i j, fun i j ↦ K.2.apply j i⟩
  map_add' K₁ K₂ := by
    ext z
    refine Sym2.ind (fun i j ↦ ?_) z
    rfl
  map_smul' c K := by
    ext z
    refine Sym2.ind (fun i j ↦ ?_) z
    rfl
  invFun g :=
    ⟨Matrix.of fun i j ↦ g s(i, j),
      Matrix.IsSymm.ext fun i j ↦ by simp [Sym2.eq_swap]⟩
  left_inv K := by
    ext i j
    simp
  right_inv g := by
    ext z
    refine Sym2.ind (fun i j ↦ ?_) z
    simp

/-- Evaluation of `symmetricMatrixLinearEquivSym2 N` on unordered pair `s(i, j)`. -/
@[simp, grind =]
theorem symmetricMatrixLinearEquivSym2_apply {N : ℕ} (K : symmetricMatrixSubmodule N)
    (i j : Fin N) :
    symmetricMatrixLinearEquivSym2 N K s(i, j) = K.1 i j := by
  rfl

/-- The subspace of `N × N` real symmetric matrices has dimension `N * (N + 1) / 2`. -/
@[simp]
theorem finrank_symmetricMatrixSubmodule (N : ℕ) :
    Module.finrank ℝ (symmetricMatrixSubmodule N) = N * (N + 1) / 2 := by
  rw [(symmetricMatrixLinearEquivSym2 N).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Sym2.card, Fintype.card_fin, Nat.choose_two_right]
  have hsub : N + 1 - 1 = N := by omega
  rw [hsub, Nat.mul_comm]

/-- The parameter space `HypersphericalAngles N × (Fin N → ℝ)` has the exact same real vector space
dimension as `symmetricMatrixSubmodule N`, confirming zero redundant degrees of freedom. -/
theorem finrank_spdParameters_eq_finrank_symmetric (N : ℕ) :
    Module.finrank ℝ (HypersphericalAngles N × (Fin N → ℝ)) =
      Module.finrank ℝ (symmetricMatrixSubmodule N) := by
  rw [Module.finrank_prod, finrank_hypersphericalAngles, Module.finrank_fin_fun,
    finrank_symmetricMatrixSubmodule, ← sum_angle_counts, ← spdParameterCount_def,
    spdParameterCount_eq]

/-! ### Concrete `6 × 6` benchmark matrices `K₁` and `K₂` from Case E, Run 5 -/

/-- Optimized `6 × 6` diagonal weighting matrix `K₁` reported for Case E, Run 5. -/
noncomputable def caseERun5K1 : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonalWeightMatrix ![6.5225, 98.1494, 8.9658, 10.2037, 97.3815, 20.7142]

/-- Definitional unfolding of `caseERun5K1`. -/
theorem caseERun5K1_def :
    caseERun5K1 = diagonalWeightMatrix ![6.5225, 98.1494, 8.9658, 10.2037, 97.3815, 20.7142] := by
  rfl

/-- Optimized `6 × 6` full symmetric weighting matrix `K₂` reported for Case E, Run 5. -/
noncomputable def caseERun5K2 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![39.4746, 17.5941, -2.0538, -3.3242, 0.1723, -0.3125],
      ![17.5941, 68.1822, -3.7857, -6.9744, 0.1840, -0.5589],
      ![-2.0538, -3.7857, 4.6930, 0.5193, 2.9905, 0.2195],
      ![-3.3242, -6.9744, 0.5193, 11.5512, 0.4138, -5.6421],
      ![0.1723, 0.1840, 2.9905, 0.4138, 77.1079, 1.5671],
      ![-0.3125, -0.5589, 0.2195, -5.6421, 1.5671, 81.3064]]

/-- Definitional unfolding of `caseERun5K2`. -/
theorem caseERun5K2_def :
    caseERun5K2 =
      Matrix.of
        ![![39.4746, 17.5941, -2.0538, -3.3242, 0.1723, -0.3125],
          ![17.5941, 68.1822, -3.7857, -6.9744, 0.1840, -0.5589],
          ![-2.0538, -3.7857, 4.6930, 0.5193, 2.9905, 0.2195],
          ![-3.3242, -6.9744, 0.5193, 11.5512, 0.4138, -5.6421],
          ![0.1723, 0.1840, 2.9905, 0.4138, 77.1079, 1.5671],
          ![-0.3125, -0.5589, 0.2195, -5.6421, 1.5671, 81.3064]] := by
  rfl

/-- The diagonal benchmark matrix `caseERun5K1` is positive definite. -/
theorem posDef_caseERun5K1 : caseERun5K1.PosDef := by
  rw [caseERun5K1, posDef_diagonalWeightMatrix_iff]
  intro i
  fin_cases i <;> norm_num

/-- The full benchmark matrix `caseERun5K2` is symmetric. -/
theorem isSymm_caseERun5K2 : caseERun5K2.IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [caseERun5K2]

/-- `caseERun5K2` has nonzero off-diagonal coupling (`17.5941` at `(0, 1)`) and therefore does not
belong to `diagonalPosDefFamily 6`. -/
theorem caseERun5K2_not_mem_diagonalPosDefFamily : caseERun5K2 ∉ diagonalPosDefFamily 6 := by
  rintro ⟨k, _, hK⟩
  have h01 := congr_fun (congr_fun hK 0) 1
  have hdiag01 : diagonalWeightMatrix k 0 1 = 0 :=
    diagonalWeightMatrix_apply_ne k (by decide)
  rw [hdiag01] at h01
  norm_num [caseERun5K2] at h01

private theorem posDef_of_isSymm_strictDiagDom {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : M.IsSymm)
    (hDom : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) < M i i) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun y hy ↦ ?_
  have hterm : ∀ i j : Fin n, -(|M i j| * (y i ^ 2 + y j ^ 2)) ≤ 2 * (y i * M i j * y j) := by
    intro i j
    have habs : -(y i * M i j * y j) ≤ |M i j| * |y i| * |y j| := by
      calc
        -(y i * M i j * y j) ≤ |y i * M i j * y j| := neg_le_abs _
        _ = |M i j| * |y i| * |y j| := by
          rw [abs_mul, abs_mul]
          ring
    have hsq : 0 ≤ (|y i| - |y j|) ^ 2 := sq_nonneg _
    have hamgm : 2 * (|y i| * |y j|) ≤ y i ^ 2 + y j ^ 2 := by
      nlinarith [sq_abs (y i), sq_abs (y j)]
    have hmul : 2 * (|M i j| * |y i| * |y j|) ≤ |M i j| * (y i ^ 2 + y j ^ 2) := by
      have hnonneg : 0 ≤ |M i j| := abs_nonneg _
      calc
        2 * (|M i j| * |y i| * |y j|) = |M i j| * (2 * (|y i| * |y j|)) := by ring
        _ ≤ |M i j| * (y i ^ 2 + y j ^ 2) := mul_le_mul_of_nonneg_left hamgm hnonneg
    linarith
  have hoff_row : ∀ i : Fin n,
      -(∑ j ∈ Finset.univ.erase i, |M i j| * (y i ^ 2 + y j ^ 2)) ≤
        2 * ∑ j ∈ Finset.univ.erase i, y i * M i j * y j := by
    intro i
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hterm i j
  have hrow_split : ∀ i : Fin n,
      y i * (M *ᵥ y) i = M i i * y i ^ 2 + ∑ j ∈ Finset.univ.erase i, y i * M i j * y j := by
    intro i
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad_ge :
      2 * (∑ i : Fin n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * y i ^ 2) ≤
        2 * (y ⬝ᵥ M *ᵥ y) := by
    have hsym_sum :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * y j ^ 2) =
          ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * y i ^ 2 := by
      have h1 :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * y j ^ 2) =
            ∑ i : Fin n, ∑ j : Fin n, (if j = i then 0 else |M i j| * y j ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      have h2 :
          (∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * y i ^ 2) =
            ∑ j : Fin n, ∑ i : Fin n, (if j = i then 0 else |M i j| * y j ^ 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : j ≠ i := (Finset.ne_of_mem_erase hi).symm
        simp [hij, hSymm.apply j i]
      rw [h1, h2, Finset.sum_comm]
    have hexpand :
        2 * (y ⬝ᵥ M *ᵥ y) =
          2 * (∑ i : Fin n, M i i * y i ^ 2) +
            ∑ i : Fin n, (2 * ∑ j ∈ Finset.univ.erase i, y i * M i j * y j) := by
      have hdot :
          y ⬝ᵥ M *ᵥ y =
            (∑ i : Fin n, M i i * y i ^ 2) +
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, y i * M i j * y j := by
        simp only [dotProduct, hrow_split, Finset.sum_add_distrib]
      rw [hdot, mul_add,
        Finset.mul_sum Finset.univ
          (fun i : Fin n ↦ ∑ j ∈ Finset.univ.erase i, y i * M i j * y j) 2]
    have hsum_off :
        -(2 * ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * y i ^ 2) ≤
          ∑ i : Fin n, (2 * ∑ j ∈ Finset.univ.erase i, y i * M i j * y j) := by
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ ↦ hoff_row i
      have hlhs :
          (∑ i : Fin n, -(∑ j ∈ Finset.univ.erase i, |M i j| * (y i ^ 2 + y j ^ 2))) =
            -(2 * ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * y i ^ 2) := by
        rw [Finset.sum_neg_distrib]
        congr 1
        calc
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * (y i ^ 2 + y j ^ 2))
            = (∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * y i ^ 2) +
                ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * y j ^ 2 := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
          _ = 2 * ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * y i ^ 2 := by
              rw [hsym_sum]; ring
      rwa [hlhs] at hsum_le
    have htarget :
        2 * (∑ i : Fin n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * y i ^ 2) =
          2 * (∑ i : Fin n, M i i * y i ^ 2) -
            2 * ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * y i ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, y i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy (funext hall)
  have hpos_sum : 0 < ∑ i : Fin n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * y i ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr (hDom i).le) (sq_nonneg _)
    · exact mul_pos (sub_pos.mpr (hDom i₀)) (sq_pos_of_ne_zero hi₀)
  have hy_star : star y = y := rfl
  rw [hy_star]
  linarith

/-- The full `6 × 6` benchmark matrix `caseERun5K2` is symmetric positive definite. -/
theorem posDef_caseERun5K2 : caseERun5K2.PosDef := by
  let s : Fin 6 → ℝ := ![1, 1, 3, 2, 1, 1]
  let S : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal s
  let sinv : Fin 6 → ℝ := ![1, 1, 1 / 3, 1 / 2, 1, 1]
  let Sinv : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal sinv
  have hS_inv : S * Sinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> norm_num [s, sinv]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hSinv_S : Sinv * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> norm_num [s, sinv]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hS_unit : IsUnit S := ⟨⟨S, Sinv, hS_inv, hSinv_S⟩, rfl⟩
  let M : Matrix (Fin 6) (Fin 6) ℝ := S * caseERun5K2 * S
  have hM_apply : ∀ i j : Fin 6, M i j = s i * caseERun5K2 i j * s j := by
    intro i j
    simp [M, S, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
  have hM_symm : M.IsSymm := by
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    rw [hM_apply, hM_apply, isSymm_caseERun5K2.apply j i]
    ring
  have hM_dom : ∀ i : Fin 6, (∑ j ∈ Finset.univ.erase i, |M i j|) < M i i := by
    intro i
    have herase :
        (∑ j ∈ Finset.univ.erase i, |M i j|) = (∑ j : Fin 6, |M i j|) - |M i i| := by
      linarith [Finset.add_sum_erase Finset.univ (fun j ↦ |M i j|) (Finset.mem_univ i)]
    rw [herase]
    simp only [Fin.sum_univ_six, hM_apply]
    fin_cases i <;> norm_num [s, caseERun5K2]
  have hM_posDef : M.PosDef := posDef_of_isSymm_strictDiagDom hM_symm hM_dom
  have hstarS : star S = S := by
    change Sᵀ = S
    exact Matrix.diagonal_transpose s
  have hM_def : M = S * caseERun5K2 * star S := by
    dsimp only [M]
    rw [hstarS]
  rw [hM_def, Matrix.IsUnit.posDef_star_right_conjugate_iff hS_unit] at hM_posDef
  exact hM_posDef

/-- Every eigenvalue of `caseERun5K2` lies strictly inside the optimization box `(0, 100)`. -/
theorem caseERun5K2_eigenvalues_mem_Ioo :
    ∀ i : Fin 6, posDef_caseERun5K2.isHermitian.eigenvalues i ∈ Set.Ioo 0 100 := by
  intro i
  let hH := posDef_caseERun5K2.isHermitian
  let lam := hH.eigenvalues i
  refine ⟨posDef_caseERun5K2.eigenvalues_pos i, ?_⟩
  let v : Fin 6 → ℝ := ⇑(hH.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := by
    have hnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    intro hv0
    have h0 : hH.eigenvectorBasis i = 0 := by
      ext k; exact congr_fun hv0 k
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ (fun k : Fin 6 ↦ |v k|)
    Finset.univ_nonempty
  have hvm_pos : 0 < |v m| := by
    by_contra hle
    push Not at hle
    apply hv_ne
    ext k
    have hk_le : |v k| ≤ 0 := (hm_max k (Finset.mem_univ k)).trans hle
    exact abs_eq_zero.mp (le_antisymm hk_le (abs_nonneg _))
  have heig : (caseERun5K2 *ᵥ v) m = lam * v m := by
    simpa [v, lam] using congr_fun (hH.mulVec_eigenvectorBasis i) m
  have hlam_nonneg : 0 ≤ lam := (posDef_caseERun5K2.eigenvalues_pos i).le
  have hprod_le : lam * |v m| ≤ (∑ j : Fin 6, |caseERun5K2 m j|) * |v m| := by
    calc
      lam * |v m| = |lam * v m| := by rw [abs_mul, abs_of_nonneg hlam_nonneg]
      _ = |(caseERun5K2 *ᵥ v) m| := by rw [← heig]
      _ = |∑ j : Fin 6, caseERun5K2 m j * v j| := rfl
      _ ≤ ∑ j : Fin 6, |caseERun5K2 m j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 6, |caseERun5K2 m j| * |v j| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin 6, |caseERun5K2 m j| * |v m| :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hm_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : Fin 6, |caseERun5K2 m j|) * |v m| := (Finset.sum_mul _ _ _).symm
  have hrow_lt : (∑ j : Fin 6, |caseERun5K2 m j|) < 100 := by
    rw [Fin.sum_univ_six]
    fin_cases m <;> norm_num [caseERun5K2]
  have hstrict : lam * |v m| < 100 * |v m| :=
    lt_of_le_of_lt hprod_le (mul_lt_mul_of_pos_right hrow_lt hvm_pos)
  exact lt_of_mul_lt_mul_right hstrict hvm_pos.le

/-- The Case E, Run 5 full weighting matrix `caseERun5K2` is realized by `spdParameterization θ lam`
with box-constrained angles `θ` and eigenvalue parameters `lam i ∈ (0, 100)`. -/
theorem exists_spdParameterization_eq_caseERun5K2 :
    ∃ θ : HypersphericalAngles 6, AnglesInBox θ ∧
      ∃ lam : Fin 6 → ℝ, (∀ i, lam i ∈ Set.Ioo 0 100) ∧
        spdParameterization θ lam = caseERun5K2 := by
  obtain ⟨θ, hθ_box, lam, _, hlam_eq, hK_eq⟩ :=
    exists_spdParameterization_eq_of_posDef posDef_caseERun5K2
  refine ⟨θ, hθ_box, lam, ?_, hK_eq⟩
  rw [hlam_eq]
  exact caseERun5K2_eigenvalues_mem_Ioo

end Papers.arxiv_2408_14412
