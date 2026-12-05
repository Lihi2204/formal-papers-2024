module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models",
   arXiv:2409.08793, https://arxiv.org/abs/2409.08793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08793.GPOD
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Space-Local Proper Orthogonal Decomposition (L-POD)

Formalization of Section 3.2 ("Space-local POD") of Toby van Gastelen, Wouter Edeling, and
Benjamin Sanderse, *Modeling Advection-Dominated Flows with Space-Local Reduced-Order Models*
(`arXiv:2409.08793`):

1. **Vector/matrix reshaping**: `reshapeVecToMat`, `flattenMatToVec`, and the bijection
   `reshapeEquiv`.
2. **Local finite-difference basis and snapshot matrix**: `lpodBoxBasis` (`χ_{ij}`),
   `lpodBoxBasis_orthogonality`, `lpodExpansion_eq_fdExpansion`, `lpodSnapshotMatrix` (`X_ℓ`),
   Frobenius-norm invariance `frobenius_norm_lpodSnapshotMatrix_eq`, and shared-basis
   Eckart–Young optimality `lpod_eckart_young_optimality`.
3. **Block-diagonal Kronecker lift `Γ = I_I ⊗ Γhat`**: `lpodLiftMatrix`, `lpodLiftMatrixFlat`,
   Gram identity `lpodLiftMatrix_transpose_mul_self`, orthonormality
   `lpodLiftMatrix_orthonormal` and `lpodLiftMatrixFlat_orthonormal`, coefficient formulas
   `lpod_coeff_eq_matMul` and `lpodLiftMatrixFlat_coeff_eq_matMul`, local POD basis functions
   `lpodBasisFn`, `lpod_expansion_eq`, and $L^2$ orthogonality `lpodBasisFn_orthogonality`.

## Main declarations

* `Papers.arxiv_2409_08793.reshapeVecToMat`, `Papers.arxiv_2409_08793.flattenMatToVec`,
  `Papers.arxiv_2409_08793.reshapeEquiv`.
* `Papers.arxiv_2409_08793.lpodBoxBasis`, `Papers.arxiv_2409_08793.lpodSnapshotMatrix`,
  `Papers.arxiv_2409_08793.frobenius_norm_lpodSnapshotMatrix_eq`,
  `Papers.arxiv_2409_08793.lpod_eckart_young_optimality`.
* `Papers.arxiv_2409_08793.lpodLiftMatrix`, `Papers.arxiv_2409_08793.lpodLiftMatrixFlat`,
  `Papers.arxiv_2409_08793.lpodLiftMatrix_transpose_mul_self`,
  `Papers.arxiv_2409_08793.lpodLiftMatrix_orthonormal`,
  `Papers.arxiv_2409_08793.lpodLiftMatrixFlat_orthonormal`,
  `Papers.arxiv_2409_08793.lpod_coeff_eq_matMul`,
  `Papers.arxiv_2409_08793.lpodBasisFn`, `Papers.arxiv_2409_08793.lpod_expansion_eq`,
  `Papers.arxiv_2409_08793.lpodBasisFn_orthogonality`.

## Source correspondence

* `main.tex`, Section  (lines 386–505):
  * `\eqref{eq:local_expansion}`: `reshapeVecToMat`, `flattenMatToVec`, `reshapeEquiv`,
    `lpodBoxBasis`, `lpodExpansion_eq_fdExpansion`.
  * `\eqref{eq:local_POD_snapshot}`, Figure `\ref{fig:snapshot_matrix}`: `lpodSnapshotMatrix`,
    `frobenius_norm_lpodSnapshotMatrix_eq`, `lpod_eckart_young_optimality`.
  * `\eqref{eq:local_approximation}`–`\eqref{eq:gamma}`: `lpodLiftMatrix`, `lpodLiftMatrixFlat`,
    `lpodLiftMatrix_orthonormal`, `lpod_coeff_eq_matMul`, `lpodBasisFn`, `lpod_expansion_eq`,
    `lpodBasisFn_orthogonality`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_08793

open MeasureTheory Finset
open scoped BigOperators Kronecker Matrix

section LPOD

/-- Reshape a global state vector `u : Fin (I * J) → ℝ` into an `I × J` subdomain matrix. -/
def reshapeVecToMat (I J : ℕ) (u : Fin (I * J) → ℝ) : Matrix (Fin I) (Fin J) ℝ :=
  fun i j ↦ u (finProdFinEquiv (i, j))

/-- Definitional expansion of `reshapeVecToMat`. -/
theorem reshapeVecToMat_def (I J : ℕ) (u : Fin (I * J) → ℝ) :
    reshapeVecToMat I J u = fun i j ↦ u (finProdFinEquiv (i, j)) := rfl

@[simp, grind =]
theorem reshapeVecToMat_apply (I J : ℕ) (u : Fin (I * J) → ℝ) (i : Fin I) (j : Fin J) :
    reshapeVecToMat I J u i j = u (finProdFinEquiv (i, j)) := rfl

/-- Flatten an `I × J` subdomain matrix back into a global state vector `Fin (I * J) → ℝ`. -/
def flattenMatToVec (I J : ℕ) (U : Matrix (Fin I) (Fin J) ℝ) : Fin (I * J) → ℝ :=
  fun k ↦ U (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Definitional expansion of `flattenMatToVec`. -/
theorem flattenMatToVec_def (I J : ℕ) (U : Matrix (Fin I) (Fin J) ℝ) :
    flattenMatToVec I J U =
      fun k ↦ U (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

@[simp, grind =]
theorem flattenMatToVec_apply (I J : ℕ) (U : Matrix (Fin I) (Fin J) ℝ) (i : Fin I) (j : Fin J) :
    flattenMatToVec I J U (finProdFinEquiv (i, j)) = U i j := by simp [flattenMatToVec]

@[simp]
theorem reshapeVecToMat_flattenMatToVec (I J : ℕ) (U : Matrix (Fin I) (Fin J) ℝ) :
    reshapeVecToMat I J (flattenMatToVec I J U) = U := by
  ext i j; simp [reshapeVecToMat, flattenMatToVec]

@[simp]
theorem flattenMatToVec_reshapeVecToMat (I J : ℕ) (u : Fin (I * J) → ℝ) :
    flattenMatToVec I J (reshapeVecToMat I J u) = u := by
  ext k; change reshapeVecToMat I J u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 = u k
  rw [reshapeVecToMat_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

/-- Bijection between `Fin (I * J) → ℝ` and `Matrix (Fin I) (Fin J) ℝ`. -/
def reshapeEquiv (I J : ℕ) : (Fin (I * J) → ℝ) ≃ Matrix (Fin I) (Fin J) ℝ where
  toFun := reshapeVecToMat I J; invFun := flattenMatToVec I J
  left_inv := flattenMatToVec_reshapeVecToMat I J; right_inv := reshapeVecToMat_flattenMatToVec I J

/-- Definitional expansion of `reshapeEquiv`. -/
theorem reshapeEquiv_def (I J : ℕ) :
    (reshapeEquiv I J : (Fin (I * J) → ℝ) → Matrix (Fin I) (Fin J) ℝ) = reshapeVecToMat I J := rfl

@[simp, grind =]
theorem reshapeEquiv_apply (I J : ℕ) (u : Fin (I * J) → ℝ) :
    reshapeEquiv I J u = reshapeVecToMat I J u := rfl

@[simp, grind =]
theorem reshapeEquiv_symm_apply (I J : ℕ) (U : Matrix (Fin I) (Fin J) ℝ) :
    (reshapeEquiv I J).symm U = flattenMatToVec I J U := rfl

/-- Local finite-difference box basis `χ_{ij}` within subdomain `i` (`0 ≤ i < I`, `0 ≤ j < J`). -/
noncomputable def lpodBoxBasis (I J : ℕ) (h : ℝ) (i : Fin I) (j : Fin J) (x : ℝ) : ℝ :=
  fdBoxBasis (I * J) h (finProdFinEquiv (i, j)) x

/-- Definitional expansion of `lpodBoxBasis`. -/
theorem lpodBoxBasis_def (I J : ℕ) (h : ℝ) (i : Fin I) (j : Fin J) (x : ℝ) :
    lpodBoxBasis I J h i j x = fdBoxBasis (I * J) h (finProdFinEquiv (i, j)) x := rfl

@[simp, grind =]
theorem lpodBoxBasis_apply (I J : ℕ) (h : ℝ) (i : Fin I) (j : Fin J) (x : ℝ) :
    lpodBoxBasis I J h i j x = fdBoxBasis (I * J) h (finProdFinEquiv (i, j)) x := rfl

/-- $L^2([0, I J h])$ orthogonality of `lpodBoxBasis`. -/
theorem lpodBoxBasis_orthogonality {I J : ℕ} {h : ℝ} (hh : 0 < h)
    (i₁ i₂ : Fin I) (j₁ j₂ : Fin J) :
    ∫ x in (0 : ℝ)..((I * J : ℕ) : ℝ) * h,
        lpodBoxBasis I J h i₁ j₁ x * lpodBoxBasis I J h i₂ j₂ x =
      if (i₁, j₁) = (i₂, j₂) then h else 0 := by
  simp only [lpodBoxBasis_apply, fdBoxBasis_orthogonality hh]
  congr 1; exact propext finProdFinEquiv.apply_eq_iff_eq

/-- Equality between the subdomain double sum and the global finite-difference expansion. -/
theorem lpodExpansion_eq_fdExpansion (I J : ℕ) (h : ℝ) (u : Fin (I * J) → ℝ) (x : ℝ) :
    ∑ i : Fin I, ∑ j : Fin J, reshapeVecToMat I J u i j * lpodBoxBasis I J h i j x =
      fdExpansion (I * J) u (fdBoxBasis (I * J) h) x := by
  rw [fdExpansion_apply, ← (finProdFinEquiv : Fin I × Fin J ≃ Fin (I * J)).sum_comp,
    Fintype.sum_prod_type]; rfl

/-- Space-local POD snapshot matrix `X_ℓ : Matrix (Fin J) (Fin I × Fin s) ℝ` with entries
`(U t)ᵀ j i = U t i j`. -/
def lpodSnapshotMatrix {I J s : ℕ} (U : Fin s → Matrix (Fin I) (Fin J) ℝ) :
    Matrix (Fin J) (Fin I × Fin s) ℝ := fun j (i, t) ↦ (U t)ᵀ j i

/-- Definitional expansion of `lpodSnapshotMatrix`. -/
theorem lpodSnapshotMatrix_def {I J s : ℕ} (U : Fin s → Matrix (Fin I) (Fin J) ℝ) :
    lpodSnapshotMatrix U = fun j (i, t) ↦ (U t)ᵀ j i := rfl

@[simp, grind =]
theorem lpodSnapshotMatrix_apply {I J s : ℕ} (U : Fin s → Matrix (Fin I) (Fin J) ℝ)
    (j : Fin J) (p : Fin I × Fin s) : lpodSnapshotMatrix U j p = U p.2 p.1 j := rfl

/-- Block-diagonal L-POD lift matrix `Γ = I_I ⊗ Γhat : Matrix (Fin I × Fin J) (Fin I × Fin q) ℝ`. -/
def lpodLiftMatrix (I : ℕ) {J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ) :
    Matrix (Fin I × Fin J) (Fin I × Fin q) ℝ := (1 : Matrix (Fin I) (Fin I) ℝ) ⊗ₖ Γhat

/-- Definitional expansion of `lpodLiftMatrix`. -/
theorem lpodLiftMatrix_def (I : ℕ) {J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ) :
    lpodLiftMatrix I Γhat = (1 : Matrix (Fin I) (Fin I) ℝ) ⊗ₖ Γhat := rfl

@[simp, grind =]
theorem lpodLiftMatrix_apply (I : ℕ) {J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ)
    (i₁ : Fin I) (j : Fin J) (i₂ : Fin I) (b : Fin q) :
    lpodLiftMatrix I Γhat (i₁, j) (i₂, b) = if i₁ = i₂ then Γhat j b else 0 := by
  simp only [lpodLiftMatrix_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Flat-indexed form of `lpodLiftMatrix` on `Fin (I * J) → Fin (I * q)`. -/
def lpodLiftMatrixFlat (I : ℕ) {J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ) :
    Matrix (Fin (I * J)) (Fin (I * q)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (lpodLiftMatrix I Γhat)

/-- Definitional expansion of `lpodLiftMatrixFlat`. -/
theorem lpodLiftMatrixFlat_def (I : ℕ) {J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ) :
    lpodLiftMatrixFlat I Γhat =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (lpodLiftMatrix I Γhat) := rfl

@[simp, grind =]
theorem lpodLiftMatrixFlat_apply (I : ℕ) {J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ)
    (i₁ : Fin I) (j : Fin J) (i₂ : Fin I) (b : Fin q) :
    lpodLiftMatrixFlat I Γhat (finProdFinEquiv (i₁, j)) (finProdFinEquiv (i₂, b)) =
      if i₁ = i₂ then Γhat j b else 0 := by simp [lpodLiftMatrixFlat_def]

section LPODFrobenius
open scoped Matrix.Norms.Frobenius

/-- **Frobenius-norm invariance under L-POD reshaping.** The squared Frobenius norm of
`lpodSnapshotMatrix U` equals the squared Frobenius norm of the corresponding global snapshot
matrix `gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t))`. -/
theorem frobenius_norm_lpodSnapshotMatrix_eq {I J s : ℕ}
    (U : Fin s → Matrix (Fin I) (Fin J) ℝ) :
    ‖lpodSnapshotMatrix U‖ ^ 2 =
      ‖gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t))‖ ^ 2 := by
  have hnn1 : 0 ≤ ∑ j : Fin J, ∑ p : Fin I × Fin s, ‖lpodSnapshotMatrix U j p‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hnn2 : 0 ≤ ∑ k : Fin (I * J), ∑ t : Fin s,
      ‖gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t)) k t‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn1,
    Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn2]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hL : ∑ x : Fin J, ∑ y : Fin I × Fin s, lpodSnapshotMatrix U x y ^ 2 =
      ∑ x : Fin J, ∑ y : Fin I, ∑ z : Fin s, U z y x ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
  have hR : ∑ x : Fin (I * J), ∑ y : Fin s,
        gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t)) x y ^ 2 =
      ∑ x : Fin I, ∑ y : Fin J, ∑ z : Fin s, U z x y ^ 2 := by
    rw [← (finProdFinEquiv : Fin I × Fin J ≃ Fin (I * J)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun t _ ↦ by simp
  rw [hL, hR, Finset.sum_comm]

/-- Global Frobenius error of projecting `U` via block-diagonal lift `lpodLiftMatrixFlat I M` equals
the local snapshot projection error `‖lpodSnapshotMatrix U - M * Mᵀ * lpodSnapshotMatrix U‖_F ^ 2`.
-/
theorem lpod_proj_error_eq_local {I J q s : ℕ}
    (U : Fin s → Matrix (Fin I) (Fin J) ℝ) (M : Matrix (Fin J) (Fin q) ℝ) :
    ‖gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t)) -
        lpodLiftMatrixFlat I M * (lpodLiftMatrixFlat I M)ᵀ *
          gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t))‖ ^ 2 =
      ‖lpodSnapshotMatrix U - M * Mᵀ * lpodSnapshotMatrix U‖ ^ 2 := by
  have hnnG : 0 ≤ ∑ k : Fin (I * J), ∑ t : Fin s,
      ‖(gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t)) -
        lpodLiftMatrixFlat I M * (lpodLiftMatrixFlat I M)ᵀ *
          gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t))) k t‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hnnL : 0 ≤ ∑ j : Fin J, ∑ p : Fin I × Fin s,
      ‖(lpodSnapshotMatrix U - M * Mᵀ * lpodSnapshotMatrix U) j p‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnnG,
    Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnnL]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← (finProdFinEquiv : Fin I × Fin J ≃ Fin (I * J)).sum_comp, Fintype.sum_prod_type]
  have hentry (i : Fin I) (j : Fin J) (t : Fin s) :
      (lpodLiftMatrixFlat I M * (lpodLiftMatrixFlat I M)ᵀ *
          gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t))) (finProdFinEquiv (i, j)) t =
        (M * Mᵀ * lpodSnapshotMatrix U) j (i, t) := by
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← (finProdFinEquiv : Fin I × Fin J ≃ Fin (I * J)).sum_comp, Fintype.sum_prod_type]
    have hblock (i' : Fin I) :
        (∑ j' : Fin J, (lpodLiftMatrixFlat I M * (lpodLiftMatrixFlat I M)ᵀ)
            (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) *
            gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t))
              (finProdFinEquiv (i', j')) t) =
          if i' = i then ∑ j' : Fin J, (M * Mᵀ) j j' * lpodSnapshotMatrix U j' (i, t)
          else 0 := by
      by_cases hi : i' = i
      · subst hi
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        congr 1
        · simp only [Matrix.mul_apply, Matrix.transpose_apply,
            ← (finProdFinEquiv : Fin I × Fin q ≃ Fin (I * q)).sum_comp, Fintype.sum_prod_type]
          have hq (i'' : Fin I) :
              (∑ b : Fin q, lpodLiftMatrixFlat I M (finProdFinEquiv (i', j))
                  (finProdFinEquiv (i'', b)) *
                  lpodLiftMatrixFlat I M (finProdFinEquiv (i', j'))
                    (finProdFinEquiv (i'', b))) =
                if i'' = i' then ∑ b : Fin q, M j b * M j' b else 0 := by
            by_cases hi'' : i'' = i'
            · subst hi''; simp
            · have hi_ne : i' ≠ i'' := fun h ↦ hi'' h.symm
              simp [hi'', hi_ne]
          simp_rw [hq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have hzero : (lpodLiftMatrixFlat I M * (lpodLiftMatrixFlat I M)ᵀ)
            (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = 0 := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply,
            ← (finProdFinEquiv : Fin I × Fin q ≃ Fin (I * q)).sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun i'' _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
          by_cases h1 : i = i''
          · subst h1; simp [hi]
          · simp [h1]
        rw [hzero, zero_mul]
    simp_rw [hblock, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    ∑ i : Fin I, ∑ j : Fin J, ∑ t : Fin s,
        (gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t)) (finProdFinEquiv (i, j)) t -
          (lpodLiftMatrixFlat I M * (lpodLiftMatrixFlat I M)ᵀ *
            gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t)))
            (finProdFinEquiv (i, j)) t) ^ 2
      = ∑ i : Fin I, ∑ j : Fin J, ∑ t : Fin s,
          (lpodSnapshotMatrix U j (i, t) - (M * Mᵀ * lpodSnapshotMatrix U) j (i, t)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun t _ ↦ ?_
        rw [gpodSnapshotMatrix_apply, flattenMatToVec_apply, hentry]; rfl
    _ = ∑ j : Fin J, ∑ i : Fin I, ∑ t : Fin s,
          (lpodSnapshotMatrix U j (i, t) - (M * Mᵀ * lpodSnapshotMatrix U) j (i, t)) ^ 2 :=
        Finset.sum_comm
    _ = ∑ j : Fin J, ∑ p : Fin I × Fin s,
          (lpodSnapshotMatrix U j p - (M * Mᵀ * lpodSnapshotMatrix U) j p) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (Fintype.sum_prod_type
          (fun p : Fin I × Fin s ↦
            (lpodSnapshotMatrix U j p - (M * Mᵀ * lpodSnapshotMatrix U) j p) ^ 2)).symm

/-- **L-POD shared-basis Eckart–Young optimality.** Whenever `q ≤ J`, there exists an
orthonormal local basis `Γhat : Matrix (Fin J) (Fin q) ℝ` (`Γhatᵀ * Γhat = 1`) whose
block-diagonal lift `Γ := lpodLiftMatrixFlat I Γhat` minimizes the global snapshot projection error
over all shared local bases `M : Matrix (Fin J) (Fin q) ℝ`. -/
theorem lpod_eckart_young_optimality {I J q s : ℕ} (hq : q ≤ J)
    (U : Fin s → Matrix (Fin I) (Fin J) ℝ) :
    ∃ Γhat : Matrix (Fin J) (Fin q) ℝ,
      Γhatᵀ * Γhat = 1 ∧
        ∀ M : Matrix (Fin J) (Fin q) ℝ,
          ‖gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t)) -
              lpodLiftMatrixFlat I Γhat * (lpodLiftMatrixFlat I Γhat)ᵀ *
                gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t))‖ ^ 2 ≤
            ‖gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t)) -
              lpodLiftMatrixFlat I M * (lpodLiftMatrixFlat I M)ᵀ *
                gpodSnapshotMatrix (fun t ↦ flattenMatToVec I J (U t))‖ ^ 2 := by
  obtain ⟨Γhat, hΓ, _, hmin⟩ := exists_gpodBasis_eq_truncatedSVD hq (lpodSnapshotMatrix U)
  refine ⟨Γhat, hΓ, fun M ↦ ?_⟩
  rw [lpod_proj_error_eq_local, lpod_proj_error_eq_local]
  exact hmin M

end LPODFrobenius

/-- Gram matrix of the L-POD lift: `Γᵀ * Γ = I_I ⊗ (Γhatᵀ * Γhat)`. -/
theorem lpodLiftMatrix_transpose_mul_self (I : ℕ) {J q : ℕ}
    (Γhat : Matrix (Fin J) (Fin q) ℝ) :
    (lpodLiftMatrix I Γhat)ᵀ * lpodLiftMatrix I Γhat =
      (1 : Matrix (Fin I) (Fin I) ℝ) ⊗ₖ (Γhatᵀ * Γhat) := by
  rw [lpodLiftMatrix_def, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    Matrix.transpose_one, Matrix.one_mul]

/-- Orthonormality of the L-POD lift matrix: `Γhatᵀ * Γhat = 1 → Γᵀ * Γ = 1`. -/
theorem lpodLiftMatrix_orthonormal (I : ℕ) {J q : ℕ} {Γhat : Matrix (Fin J) (Fin q) ℝ}
    (hΓ : Γhatᵀ * Γhat = 1) :
    (lpodLiftMatrix I Γhat)ᵀ * lpodLiftMatrix I Γhat = 1 := by
  rw [lpodLiftMatrix_transpose_mul_self, hΓ, Matrix.one_kronecker_one]

/-- Flat-indexed orthonormality of `lpodLiftMatrixFlat`. -/
theorem lpodLiftMatrixFlat_orthonormal (I : ℕ) {J q : ℕ} {Γhat : Matrix (Fin J) (Fin q) ℝ}
    (hΓ : Γhatᵀ * Γhat = 1) :
    (lpodLiftMatrixFlat I Γhat)ᵀ * lpodLiftMatrixFlat I Γhat = 1 := by
  ext p₁ p₂
  simp only [lpodLiftMatrixFlat_def, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [← (finProdFinEquiv : Fin I × Fin J ≃ Fin (I * J)).sum_comp]
  have hgram := congrFun (congrFun (lpodLiftMatrix_orthonormal I hΓ)
    (finProdFinEquiv.symm p₁)) (finProdFinEquiv.symm p₂)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hgram
  have hsum : (∑ i : Fin I × Fin J,
      lpodLiftMatrix I Γhat (finProdFinEquiv.symm (finProdFinEquiv i)) (finProdFinEquiv.symm p₁) *
        lpodLiftMatrix I Γhat (finProdFinEquiv.symm (finProdFinEquiv i))
          (finProdFinEquiv.symm p₂)) =
      ∑ i : Fin I × Fin J,
        lpodLiftMatrix I Γhat i (finProdFinEquiv.symm p₁) *
          lpodLiftMatrix I Γhat i (finProdFinEquiv.symm p₂) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [finProdFinEquiv.symm_apply_apply]
  rw [hsum, hgram]; simp only [finProdFinEquiv.symm.injective.eq_iff]

/-- L-POD coefficient projection formula: `((lpodLiftMatrix I Γhat)ᵀ *ᵥ u) (i, b) = (U * Γhat) i b`
where `U i j = u (i, j)`. -/
theorem lpod_coeff_eq_matMul {I J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ)
    (u : Fin I × Fin J → ℝ) (i : Fin I) (b : Fin q) :
    let U : Matrix (Fin I) (Fin J) ℝ := Matrix.of fun i' j' ↦ u (i', j')
    ((lpodLiftMatrix I Γhat)ᵀ *ᵥ u) (i, b) = (U * Γhat) i b := by
  intro U; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hinner (i' : Fin I) :
      (∑ j : Fin J, (lpodLiftMatrix I Γhat)ᵀ (i, b) (i', j) * u (i', j)) =
        if i' = i then ∑ j : Fin J, u (i', j) * Γhat j b else 0 := by
    by_cases hi : i' = i
    · subst hi; simp [mul_comm]
    · simp [hi]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl

/-- Flat-vector form of L-POD coefficient projection: reshaping `(lpodLiftMatrixFlat I Γhat)ᵀ *ᵥ u`
yields `reshapeVecToMat I J u * Γhat`. -/
theorem lpodLiftMatrixFlat_coeff_eq_matMul {I J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ)
    (u : Fin (I * J) → ℝ) :
    reshapeVecToMat I q ((lpodLiftMatrixFlat I Γhat)ᵀ *ᵥ u) =
      reshapeVecToMat I J u * Γhat := by
  ext i b
  rw [reshapeVecToMat_apply, Matrix.mulVec, dotProduct,
    ← (finProdFinEquiv : Fin I × Fin J ≃ Fin (I * J)).sum_comp, Fintype.sum_prod_type]
  have hinner (i' : Fin I) :
      (∑ j : Fin J, (lpodLiftMatrixFlat I Γhat)ᵀ (finProdFinEquiv (i, b))
          (finProdFinEquiv (i', j)) * u (finProdFinEquiv (i', j))) =
        if i' = i then ∑ j : Fin J, u (finProdFinEquiv (i', j)) * Γhat j b else 0 := by
    by_cases hi : i' = i
    · subst hi; simp [Matrix.transpose_apply, mul_comm]
    · simp [Matrix.transpose_apply, hi]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl

/-- Space-local POD basis function `γ_{ib}(x) = ∑ k, χ i k x * Γhat k b`. -/
def lpodBasisFn {I J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ)
    (χ : Fin I → Fin J → ℝ → ℝ) (i : Fin I) (b : Fin q) (x : ℝ) : ℝ :=
  ∑ k : Fin J, χ i k x * Γhat k b

/-- Definitional expansion of `lpodBasisFn`. -/
theorem lpodBasisFn_def {I J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ)
    (χ : Fin I → Fin J → ℝ → ℝ) (i : Fin I) (b : Fin q) (x : ℝ) :
    lpodBasisFn Γhat χ i b x = ∑ k : Fin J, χ i k x * Γhat k b := rfl

@[simp, grind =]
theorem lpodBasisFn_apply {I J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ)
    (χ : Fin I → Fin J → ℝ → ℝ) (i : Fin I) (b : Fin q) (x : ℝ) :
    lpodBasisFn Γhat χ i b x = ∑ k : Fin J, χ i k x * Γhat k b := rfl

/-- L-POD basis expansion equivalence: lifting `a : Fin I × Fin q → ℝ` by `lpodLiftMatrix I Γhat`
and expanding against `χ` matches the reduced expansion `∑ i, ∑ b, a (i, b) * γ_{ib}(x)`. -/
theorem lpod_expansion_eq {I J q : ℕ} (Γhat : Matrix (Fin J) (Fin q) ℝ)
    (χ : Fin I → Fin J → ℝ → ℝ) (a : Fin I × Fin q → ℝ) (x : ℝ) :
    ∑ p : Fin I × Fin J, (lpodLiftMatrix I Γhat *ᵥ a) p * χ p.1 p.2 x =
      ∑ i : Fin I, ∑ b : Fin q, a (i, b) * lpodBasisFn Γhat χ i b x := by
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol (k : Fin J) :
      (lpodLiftMatrix I Γhat *ᵥ a) (i, k) = ∑ b : Fin q, Γhat k b * a (i, b) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have h1 (i' : Fin I) :
        (∑ b : Fin q, lpodLiftMatrix I Γhat (i, k) (i', b) * a (i', b)) =
          if i' = i then ∑ b : Fin q, Γhat k b * a (i', b) else 0 := by
      by_cases hi : i' = i
      · subst hi; simp
      · have hine : i ≠ i' := fun h ↦ hi h.symm
        simp [hi, hine]
    simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hcol, Finset.sum_mul, lpodBasisFn_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- $L^2([0, I J h])$ orthogonality of L-POD basis functions when `Γhatᵀ * Γhat = 1`. -/
theorem lpodBasisFn_orthogonality {I J q : ℕ} {h : ℝ} (hh : 0 < h)
    {Γhat : Matrix (Fin J) (Fin q) ℝ} (hΓ : Γhatᵀ * Γhat = 1)
    (i₁ i₂ : Fin I) (b₁ b₂ : Fin q) :
    ∫ x in (0 : ℝ)..((I * J : ℕ) : ℝ) * h,
        lpodBasisFn Γhat (lpodBoxBasis I J h) i₁ b₁ x *
          lpodBasisFn Γhat (lpodBoxBasis I J h) i₂ b₂ x =
      if (i₁, b₁) = (i₂, b₂) then h else 0 := by
  have hrew : (fun x ↦ lpodBasisFn Γhat (lpodBoxBasis I J h) i₁ b₁ x *
      lpodBasisFn Γhat (lpodBoxBasis I J h) i₂ b₂ x) = fun x ↦ ∑ k₁ : Fin J, ∑ k₂ : Fin J,
        (Γhat k₁ b₁ * Γhat k₂ b₂) * (lpodBoxBasis I J h i₁ k₁ x * lpodBoxBasis I J h i₂ k₂ x) := by
    ext x; rw [lpodBasisFn_apply, lpodBasisFn_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
  have hint_inner : ∀ k₁ k₂ : Fin J, IntervalIntegrable
      (fun x ↦ (Γhat k₁ b₁ * Γhat k₂ b₂) *
        (lpodBoxBasis I J h i₁ k₁ x * lpodBoxBasis I J h i₂ k₂ x))
      volume 0 (((I * J : ℕ) : ℝ) * h) := fun k₁ k₂ ↦ by
    dsimp only [lpodBoxBasis_apply]
    by_cases hij : finProdFinEquiv (i₁, k₁) = finProdFinEquiv (i₂, k₂)
    · rw [hij]; simp_rw [fdBoxBasis_mul_self]
      exact (intervalIntegrable_fdBoxBasis hh _).const_mul _
    · simp_rw [fdBoxBasis_mul_ne hh hij, mul_zero]; exact IntervalIntegrable.zero
  have hint_outer : ∀ k₁ ∈ (Finset.univ : Finset (Fin J)), IntervalIntegrable (fun x ↦
      ∑ k₂ : Fin J, (Γhat k₁ b₁ * Γhat k₂ b₂) *
        (lpodBoxBasis I J h i₁ k₁ x * lpodBoxBasis I J h i₂ k₂ x))
      volume 0 (((I * J : ℕ) : ℝ) * h) := fun k₁ _ ↦ by
    have heq : (fun x ↦ ∑ k₂ : Fin J, (Γhat k₁ b₁ * Γhat k₂ b₂) *
        (lpodBoxBasis I J h i₁ k₁ x * lpodBoxBasis I J h i₂ k₂ x)) = ∑ k₂ : Fin J, fun x ↦
        (Γhat k₁ b₁ * Γhat k₂ b₂) *
          (lpodBoxBasis I J h i₁ k₁ x * lpodBoxBasis I J h i₂ k₂ x) := by ext x; simp
    rw [heq]; exact IntervalIntegrable.sum Finset.univ fun k₂ _ ↦ hint_inner k₁ k₂
  rw [hrew, intervalIntegral.integral_finsetSum hint_outer]
  have hsum : (∑ k₁ : Fin J, ∫ x in (0 : ℝ)..((I * J : ℕ) : ℝ) * h, ∑ k₂ : Fin J,
      (Γhat k₁ b₁ * Γhat k₂ b₂) * (lpodBoxBasis I J h i₁ k₁ x * lpodBoxBasis I J h i₂ k₂ x)) =
      ∑ k₁ : Fin J, ∑ k₂ : Fin J, (Γhat k₁ b₁ * Γhat k₂ b₂) *
        ∫ x in (0 : ℝ)..((I * J : ℕ) : ℝ) * h,
          lpodBoxBasis I J h i₁ k₁ x * lpodBoxBasis I J h i₂ k₂ x := by
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun k₂ _ ↦ hint_inner k₁ k₂]
    exact Finset.sum_congr rfl fun k₂ _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hsum]
  by_cases hi : i₁ = i₂
  · subst hi
    simp_rw [lpodBoxBasis_orthogonality hh, Prod.mk.injEq, true_and, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul]
    have hdot : ∑ k : Fin J, Γhat k b₁ * Γhat k b₂ = (Γhatᵀ * Γhat) b₁ b₂ := rfl
    rw [hdot, hΓ, Matrix.one_apply]
    by_cases hb : b₁ = b₂ <;> simp [hb]
  · have hzero : ∀ k₁ k₂ : Fin J, (i₁, k₁) ≠ (i₂, k₂) := fun k₁ k₂ h ↦ hi (congrArg Prod.fst h)
    simp_rw [lpodBoxBasis_orthogonality hh]
    have h0 : ∀ k₁ k₂ : Fin J, (if (i₁, k₁) = (i₂, k₂) then h else 0) = 0 := fun k₁ k₂ ↦
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq (hzero k₁ k₂))
    simp only [h0, mul_zero, Finset.sum_const_zero]
    exact (ite_eq_right_iff.mpr (fun heq ↦ absurd (congrArg Prod.fst heq) hi)).symm

end LPOD

end Papers.arxiv_2409_08793
