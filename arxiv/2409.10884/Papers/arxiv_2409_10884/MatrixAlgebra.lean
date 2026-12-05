module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chendi Qu, Jianping He, Xiaoming Duan,
   "3DIOC: Direct Data-Driven Inverse Optimal Control for LTI Systems", arXiv:2409.10884,
   https://arxiv.org/abs/2409.10884. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix Vectorization, Duplication, Pseudoinverses, and Condition-Number LMI Uniqueness

Reusable linear-algebraic and positive-definite matrix infrastructure in Lean with standard axioms:

1. **Column-major vectorization, symmetric half-vectorization, duplication matrices, and row-vector
   Kronecker contractions**: `matVec`, `matUnvec`, `matVecLinearEquiv`, `rowVecKronecker`,
   `matVech`, `symmOfVech`, and `duplicationMatrix`, together with Kronecker-vectorization
   contraction identities, Mathlib `⊗ₖ` bridge, injectivity, and full column rank
   `(duplicationMatrix k).rank = k * (k + 1) / 2`.
2. **Matrix Moore–Penrose pseudoinverse**: `matrixMoorePenrose` built from
   `LinearMap.moorePenroseInverse` on `EuclideanSpace`, all four Penrose matrix identities, range
   reconstruction, null-space decomposition, and minimum Euclidean norm characterization.
3. **Condition-number LMI uniqueness along a positive-definite ray**: extreme eigenvalues
   `minPosDefEigenvalue` and `maxPosDefEigenvalue` of a positive-definite matrix `M₀`, Loewner-order
   interval characterizations, and strict uniqueness of the condition-number minimizer
   `α* = λ_min(M₀)⁻¹`, `κ* = λ_max(M₀) / λ_min(M₀)`.

## Main declarations

* `Papers.arxiv_2409_10884.matVec`, `Papers.arxiv_2409_10884.matUnvec`,
  `Papers.arxiv_2409_10884.matVecLinearEquiv`, `Papers.arxiv_2409_10884.rowVecKronecker`,
  `Papers.arxiv_2409_10884.matVech`, `Papers.arxiv_2409_10884.symmOfVech`,
  `Papers.arxiv_2409_10884.duplicationMatrix`,
  `Papers.arxiv_2409_10884.rank_duplicationMatrix`.
* `Papers.arxiv_2409_10884.matrixMoorePenrose`,
  `Papers.arxiv_2409_10884.mul_matrixMoorePenrose_mul`,
  `Papers.arxiv_2409_10884.matrixMoorePenrose_mul_self_mul`,
  `Papers.arxiv_2409_10884.transpose_mul_matrixMoorePenrose`,
  `Papers.arxiv_2409_10884.transpose_matrixMoorePenrose_mul`,
  `Papers.arxiv_2409_10884.mulVec_matrixMoorePenrose_of_mem_range`,
  `Papers.arxiv_2409_10884.norm_toLp_matrixMoorePenrose_mulVec_le`.
* `Papers.arxiv_2409_10884.minPosDefEigenvalue`,
  `Papers.arxiv_2409_10884.maxPosDefEigenvalue`,
  `Papers.arxiv_2409_10884.one_le_smul_posDef_iff`,
  `Papers.arxiv_2409_10884.smul_posDef_le_smul_one_iff`,
  `Papers.arxiv_2409_10884.posDef_ray_condNumber_lmi_unique`.

## Source correspondence

* `\eqref{eq:dpdm}`, `\eqref{dup-mat}`, Appendices `\label{th1-prf}` and `\label{thm2-prf}`:
  `matVec`, `matUnvec`, `matVecLinearEquiv`, `rowVecKronecker`, `rowVecKronecker_mulVec_matVec`,
  `sum_rowVecKronecker_mulVec_matVec`, `rowVecKronecker_eq_submatrix_kronecker`, `matVech`,
  `symmOfVech`, `duplicationMatrix`, `duplicationMatrix_mulVec_matVech`,
  `duplicationMatrix_mulVec_eq_matVec_symmOfVech`, `injective_duplicationMatrix_mulVec`,
  `rank_duplicationMatrix`.
* `\eqref{y-pseudo}`: `matrixMoorePenrose` and Penrose / range / minimum-norm identities.
* Problems `\label{deioc}` and `\label{sim_3Dioc}`: `minPosDefEigenvalue`, `maxPosDefEigenvalue`,
  `posDef_ray_condNumber_lmi_unique`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2409_10884

/-! ### 1. Vectorization, Symmetric Half-Vectorization, Duplication Matrix, and Kronecker Sums -/

section VectorizationAndDuplication

/-- Column-major vectorization of an `r × c` real matrix, indexed by `(col, row)` in
`Fin c × Fin r`. -/
def matVec {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) : Fin c × Fin r → ℝ :=
  fun p ↦ M p.2 p.1

/-- Definitional unfolding of `matVec`. -/
theorem matVec_def {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    matVec M = fun p ↦ M p.2 p.1 := rfl

@[simp, grind =]
theorem matVec_apply {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) (p : Fin c × Fin r) :
    matVec M p = M p.2 p.1 := rfl

/-- Inverse of column-major vectorization `matVec`, reshaping `Fin c × Fin r → ℝ` into an
`r × c` matrix. -/
def matUnvec {r c : ℕ} (v : Fin c × Fin r → ℝ) : Matrix (Fin r) (Fin c) ℝ :=
  Matrix.of fun i j ↦ v (j, i)

/-- Definitional unfolding of `matUnvec`. -/
theorem matUnvec_def {r c : ℕ} (v : Fin c × Fin r → ℝ) :
    matUnvec v = Matrix.of fun i j ↦ v (j, i) := rfl

@[simp, grind =]
theorem matUnvec_apply {r c : ℕ} (v : Fin c × Fin r → ℝ) (i : Fin r) (j : Fin c) :
    matUnvec v i j = v (j, i) := rfl

@[simp, grind =]
theorem matUnvec_matVec {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    matUnvec (matVec M) = M := by
  ext i j
  rfl

@[simp, grind =]
theorem matVec_matUnvec {r c : ℕ} (v : Fin c × Fin r → ℝ) :
    matVec (matUnvec v) = v := by
  ext ⟨j, i⟩
  rfl

@[simp]
theorem matVec_zero {r c : ℕ} : matVec (0 : Matrix (Fin r) (Fin c) ℝ) = 0 := rfl

@[simp]
theorem matVec_add {r c : ℕ} (M N : Matrix (Fin r) (Fin c) ℝ) :
    matVec (M + N) = matVec M + matVec N := rfl

@[simp]
theorem matVec_smul {r c : ℕ} (a : ℝ) (M : Matrix (Fin r) (Fin c) ℝ) :
    matVec (a • M) = a • matVec M := rfl

/-- Linear equivalence between `r × c` real matrices and column-major vectors in
`Fin c × Fin r → ℝ`. -/
def matVecLinearEquiv (r c : ℕ) : Matrix (Fin r) (Fin c) ℝ ≃ₗ[ℝ] (Fin c × Fin r → ℝ) where
  toFun := matVec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := matUnvec
  left_inv := matUnvec_matVec
  right_inv := matVec_matUnvec

/-- Definitional unfolding of `matVecLinearEquiv`. -/
theorem matVecLinearEquiv_def (r c : ℕ) :
    (matVecLinearEquiv r c : Matrix (Fin r) (Fin c) ℝ → (Fin c × Fin r → ℝ)) = matVec := rfl

@[simp, grind =]
theorem matVecLinearEquiv_apply {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    matVecLinearEquiv r c M = matVec M := rfl

@[simp, grind =]
theorem matVecLinearEquiv_symm_apply {r c : ℕ} (v : Fin c × Fin r → ℝ) :
    (matVecLinearEquiv r c).symm v = matUnvec v := rfl

/-- Row-vector Kronecker product `vᵀ ⊗ A` sending `(r, (j, k))` to `v j * A r k`. -/
def rowVecKronecker {ι : Type*} {m : ℕ} (v : Fin m → ℝ) (A : Matrix ι (Fin m) ℝ) :
    Matrix ι (Fin m × Fin m) ℝ :=
  Matrix.of fun r p ↦ v p.1 * A r p.2

/-- Definitional unfolding of `rowVecKronecker`. -/
theorem rowVecKronecker_def {ι : Type*} {m : ℕ} (v : Fin m → ℝ) (A : Matrix ι (Fin m) ℝ) :
    rowVecKronecker v A = Matrix.of fun r p ↦ v p.1 * A r p.2 := rfl

@[simp, grind =]
theorem rowVecKronecker_apply {ι : Type*} {m : ℕ} (v : Fin m → ℝ) (A : Matrix ι (Fin m) ℝ)
    (r : ι) (p : Fin m × Fin m) :
    rowVecKronecker v A r p = v p.1 * A r p.2 := rfl

/-- Fundamental Kronecker-vectorization contraction `(vᵀ ⊗ A) vec(R) = A R v`. -/
@[simp, grind =]
theorem rowVecKronecker_mulVec_matVec {ι : Type*} {m : ℕ} (v : Fin m → ℝ)
    (A : Matrix ι (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    rowVecKronecker v A *ᵥ matVec R = A *ᵥ (R *ᵥ v) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, rowVecKronecker_apply, matVec_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Finite-sum Kronecker-vectorization contraction
`(∑ i, v_iᵀ ⊗ A_i) vec(R) = ∑ i, A_i (R v_i)`. -/
theorem sum_rowVecKronecker_mulVec_matVec {ι : Type*} {N m : ℕ}
    (v : Fin N → Fin m → ℝ) (A : Fin N → Matrix ι (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i : Fin N, rowVecKronecker (v i) (A i)) *ᵥ matVec R =
      ∑ i : Fin N, A i *ᵥ (R *ᵥ v i) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrFun (rowVecKronecker_mulVec_matVec (v i) (A i) R) r

/-- Bridge between `rowVecKronecker` and Mathlib's Kronecker product `⊗ₖ`. -/
theorem rowVecKronecker_eq_submatrix_kronecker {ι : Type*} {m : ℕ}
    (v : Fin m → ℝ) (A : Matrix ι (Fin m) ℝ) :
    rowVecKronecker v A =
      (Matrix.replicateRow (Fin 1) v ⊗ₖ A).submatrix (fun r ↦ ((0 : Fin 1), r)) id := by
  ext r ⟨j, k⟩
  rfl

/-- Symmetric half-vectorization `vech(S)` reading the upper-triangular entries of `S`. -/
def matVech {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) : TauCeti.upperTriangle k → ℝ :=
  fun ij ↦ S ij.1.1 ij.1.2

/-- Definitional unfolding of `matVech`. -/
theorem matVech_def {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) :
    matVech S = fun ij ↦ S ij.1.1 ij.1.2 := rfl

@[simp, grind =]
theorem matVech_apply {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (ij : TauCeti.upperTriangle k) :
    matVech S ij = S ij.1.1 ij.1.2 := rfl

/-- Symmetric matrix reconstructed from its upper-triangular half-vectorization `x`. -/
def symmOfVech {k : ℕ} (x : TauCeti.upperTriangle k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), le_of_not_ge h⟩

/-- Definitional unfolding of `symmOfVech`. -/
theorem symmOfVech_def {k : ℕ} (x : TauCeti.upperTriangle k → ℝ) :
    symmOfVech x =
      Matrix.of fun i j ↦ if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), le_of_not_ge h⟩ := rfl

@[simp, grind =]
theorem symmOfVech_apply {k : ℕ} (x : TauCeti.upperTriangle k → ℝ) (i j : Fin k) :
    symmOfVech x i j = if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), le_of_not_ge h⟩ := rfl

/-- Every matrix reconstructed by `symmOfVech` is symmetric. -/
theorem isSymm_symmOfVech {k : ℕ} (x : TauCeti.upperTriangle k → ℝ) :
    (symmOfVech x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmOfVech_apply]
  split_ifs with hji hij hij'
  · have heq : i = j := le_antisymm hij hji
    subst heq
    rfl
  · rfl
  · rfl
  · exact False.elim (hij' (le_of_not_ge hji))

/-- `matVech` is a left inverse of `symmOfVech`. -/
@[simp, grind =]
theorem matVech_symmOfVech {k : ℕ} (x : TauCeti.upperTriangle k → ℝ) :
    matVech (symmOfVech x) = x := by
  ext ⟨⟨i, j⟩, hij⟩
  simp [matVech_apply, symmOfVech_apply, hij]

/-- On symmetric matrices, `symmOfVech` reconstructs `S` from `matVech S`. -/
theorem symmOfVech_matVech {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsSymm) :
    symmOfVech (matVech S) = S := by
  ext i j
  simp only [symmOfVech_apply, matVech_apply]
  split_ifs with hij
  · rfl
  · exact hS.apply i j

/-- The upper-triangular index set `TauCeti.upperTriangle k` has cardinality `k * (k + 1) / 2`. -/
theorem card_upperTriangle_eq (k : ℕ) :
    Fintype.card (TauCeti.upperTriangle k) = k * (k + 1) / 2 :=
  TauCeti.card_upperTriangle k

/-- The `k² × k(k+1)/2` duplication matrix mapping `vech(S)` to `vec(S)` for symmetric `S`. -/
def duplicationMatrix (k : ℕ) : Matrix (Fin k × Fin k) (TauCeti.upperTriangle k) ℝ :=
  Matrix.of fun p ij ↦
    if (p.2 = ij.1.1 ∧ p.1 = ij.1.2) ∨ (p.2 = ij.1.2 ∧ p.1 = ij.1.1) then 1 else 0

/-- Definitional unfolding of `duplicationMatrix`. -/
theorem duplicationMatrix_def (k : ℕ) :
    duplicationMatrix k = Matrix.of fun p ij ↦
      if (p.2 = ij.1.1 ∧ p.1 = ij.1.2) ∨ (p.2 = ij.1.2 ∧ p.1 = ij.1.1) then 1 else 0 := rfl

@[simp, grind =]
theorem duplicationMatrix_apply (k : ℕ) (p : Fin k × Fin k) (ij : TauCeti.upperTriangle k) :
    duplicationMatrix k p ij =
      if (p.2 = ij.1.1 ∧ p.1 = ij.1.2) ∨ (p.2 = ij.1.2 ∧ p.1 = ij.1.1) then 1 else 0 := rfl

/-- Multiplying `duplicationMatrix k` by any half-vector `x` produces `matVec (symmOfVech x)`. -/
@[simp, grind =]
theorem duplicationMatrix_mulVec_eq_matVec_symmOfVech {k : ℕ} (x : TauCeti.upperTriangle k → ℝ) :
    duplicationMatrix k *ᵥ x = matVec (symmOfVech x) := by
  ext ⟨j, i⟩
  simp only [Matrix.mulVec, dotProduct, duplicationMatrix_apply, matVec_apply, symmOfVech_apply]
  by_cases hij : i ≤ j
  · let target : TauCeti.upperTriangle k := ⟨(i, j), hij⟩
    rw [Finset.sum_eq_single target]
    · simp [target, hij]
    · rintro ⟨⟨u, v⟩, huv_le⟩ _ huv
      have hcond : ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact huv rfl
        · have heq : i = j := le_antisymm hij huv_le
          subst heq
          exact huv rfl
      simp [hcond]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ target))
  · have hji : j ≤ i := le_of_not_ge hij
    let target : TauCeti.upperTriangle k := ⟨(j, i), hji⟩
    rw [Finset.sum_eq_single target]
    · simp [target, hij]
    · rintro ⟨⟨u, v⟩, huv_le⟩ _ huv
      have hcond : ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hij huv_le
        · exact huv rfl
      simp [hcond]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ target))

/-- Duplication matrix identity `D_k vech(S) = vec(S)` for every symmetric matrix `S`. -/
theorem duplicationMatrix_mulVec_matVech {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.IsSymm) :
    duplicationMatrix k *ᵥ matVech S = matVec S := by
  rw [duplicationMatrix_mulVec_eq_matVec_symmOfVech, symmOfVech_matVech hS]

/-- Linear multiplication by `duplicationMatrix k` is injective. -/
theorem injective_duplicationMatrix_mulVec (k : ℕ) :
    Function.Injective (duplicationMatrix k).mulVec := by
  intro x y hxy
  rw [duplicationMatrix_mulVec_eq_matVec_symmOfVech,
    duplicationMatrix_mulVec_eq_matVec_symmOfVech] at hxy
  have hsymm : symmOfVech x = symmOfVech y := by
    simpa only [matUnvec_matVec] using congrArg matUnvec hxy
  simpa only [matVech_symmOfVech] using congrArg matVech hsymm

/-- The duplication matrix `duplicationMatrix k` has full column rank `k * (k + 1) / 2`. -/
@[simp, grind =]
theorem rank_duplicationMatrix (k : ℕ) :
    (duplicationMatrix k).rank = k * (k + 1) / 2 := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (injective_duplicationMatrix_mulVec k),
    Module.finrank_pi, TauCeti.card_upperTriangle]

end VectorizationAndDuplication

/-! ### 2. Matrix Moore–Penrose Pseudoinverse -/

section MoorePenrose

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The real matrix Moore–Penrose pseudoinverse `M⁺ : Matrix κ ι ℝ`, constructed from
`LinearMap.moorePenroseInverse M.toEuclideanLin` on `EuclideanSpace`. -/
noncomputable def matrixMoorePenrose (M : Matrix ι κ ℝ) : Matrix κ ι ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun κ ℝ).toBasis
    M.toEuclideanLin.moorePenroseInverse

/-- Definitional unfolding of `matrixMoorePenrose`. -/
theorem matrixMoorePenrose_def (M : Matrix ι κ ℝ) :
    matrixMoorePenrose M = LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun κ ℝ).toBasis M.toEuclideanLin.moorePenroseInverse := rfl

/-- `toEuclideanLin` of `matrixMoorePenrose M` equals `M.toEuclideanLin.moorePenroseInverse`. -/
@[simp, grind =]
theorem toEuclideanLin_matrixMoorePenrose (M : Matrix ι κ ℝ) :
    (matrixMoorePenrose M).toEuclideanLin = M.toEuclideanLin.moorePenroseInverse := by
  rw [matrixMoorePenrose_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]

/-- Coordinatewise action of `matrixMoorePenrose M *ᵥ b` via `WithLp.toLp 2` and `ofLp`. -/
theorem matrixMoorePenrose_mulVec (M : Matrix ι κ ℝ) (b : ι → ℝ) :
    matrixMoorePenrose M *ᵥ b =
      (M.toEuclideanLin.moorePenroseInverse (WithLp.toLp 2 b)).ofLp := by
  have h := congrArg WithLp.ofLp
    (LinearMap.congr_fun (toEuclideanLin_matrixMoorePenrose M) (WithLp.toLp 2 b))
  exact h

private lemma matrix_mul_toEuclideanLin {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext x i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma toEuclideanLin_injective_real {α β : Type*} [Fintype β] [DecidableEq β] :
    Function.Injective (Matrix.toEuclideanLin : Matrix α β ℝ →
      (EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ α)) := by
  intro A B h
  ext i j
  have hj := congrArg (fun v : EuclideanSpace ℝ α ↦ v.ofLp i)
    (LinearMap.congr_fun h (WithLp.toLp 2 (Pi.single j (1 : ℝ))))
  change (A *ᵥ Pi.single j (1 : ℝ)) i = (B *ᵥ Pi.single j (1 : ℝ)) i at hj
  simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using hj

/-- First Penrose matrix identity: `M * M⁺ * M = M`. -/
@[simp, grind =]
theorem mul_matrixMoorePenrose_mul (M : Matrix ι κ ℝ) :
    M * matrixMoorePenrose M * M = M := by
  apply toEuclideanLin_injective_real
  rw [matrix_mul_toEuclideanLin, matrix_mul_toEuclideanLin, toEuclideanLin_matrixMoorePenrose,
    LinearMap.comp_assoc]
  exact M.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self

/-- Second Penrose matrix identity: `M⁺ * M * M⁺ = M⁺`. -/
@[simp, grind =]
theorem matrixMoorePenrose_mul_self_mul (M : Matrix ι κ ℝ) :
    matrixMoorePenrose M * M * matrixMoorePenrose M = matrixMoorePenrose M := by
  apply toEuclideanLin_injective_real
  rw [matrix_mul_toEuclideanLin, matrix_mul_toEuclideanLin, toEuclideanLin_matrixMoorePenrose,
    LinearMap.comp_assoc]
  exact M.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self'

/-- Third Penrose matrix identity: `(M * M⁺)ᵀ = M * M⁺`. -/
@[grind =]
theorem transpose_mul_matrixMoorePenrose (M : Matrix ι κ ℝ) :
    (M * matrixMoorePenrose M)ᵀ = M * matrixMoorePenrose M := by
  have hsymm : (M * matrixMoorePenrose M).toEuclideanLin.IsSymmetric := by
    rw [matrix_mul_toEuclideanLin, toEuclideanLin_matrixMoorePenrose]
    exact M.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp
  have hherm : (M * matrixMoorePenrose M).IsHermitian :=
    Matrix.isSymmetric_toEuclideanLin_iff.mp hsymm
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hherm.eq

/-- Fourth Penrose matrix identity: `(M⁺ * M)ᵀ = M⁺ * M`. -/
@[grind =]
theorem transpose_matrixMoorePenrose_mul (M : Matrix ι κ ℝ) :
    (matrixMoorePenrose M * M)ᵀ = matrixMoorePenrose M * M := by
  have hsymm : (matrixMoorePenrose M * M).toEuclideanLin.IsSymmetric := by
    rw [matrix_mul_toEuclideanLin, toEuclideanLin_matrixMoorePenrose]
    exact M.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'
  have hherm : (matrixMoorePenrose M * M).IsHermitian :=
    Matrix.isSymmetric_toEuclideanLin_iff.mp hsymm
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hherm.eq

/-- Range reconstruction via `matrixMoorePenrose`: if `b ∈ LinearMap.range M.mulVecLin`, then
`M *ᵥ (matrixMoorePenrose M *ᵥ b) = b`. -/
theorem mulVec_matrixMoorePenrose_of_mem_range {M : Matrix ι κ ℝ} {b : ι → ℝ}
    (hb : b ∈ LinearMap.range M.mulVecLin) :
    M *ᵥ (matrixMoorePenrose M *ᵥ b) = b := by
  rcases hb with ⟨x, rfl⟩
  change M *ᵥ (matrixMoorePenrose M *ᵥ (M *ᵥ x)) = M *ᵥ x
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_matrixMoorePenrose_mul]

/-- Null-space decomposition: for any solution `g` of `M *ᵥ g = b`, the difference
`g - matrixMoorePenrose M *ᵥ b` lies in `LinearMap.ker M.mulVecLin`. -/
theorem sub_matrixMoorePenrose_mulVec_mem_ker {M : Matrix ι κ ℝ} {b : ι → ℝ} {g : κ → ℝ}
    (hg : M *ᵥ g = b) :
    g - matrixMoorePenrose M *ᵥ b ∈ LinearMap.ker M.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hg,
    mulVec_matrixMoorePenrose_of_mem_range ⟨g, hg⟩, sub_self]

/-- Minimum-Euclidean-norm property of the Moore–Penrose solution: for every `g` satisfying
`M *ᵥ g = b`, `‖WithLp.toLp 2 (matrixMoorePenrose M *ᵥ b)‖ ≤ ‖WithLp.toLp 2 g‖`. -/
theorem norm_toLp_matrixMoorePenrose_mulVec_le {M : Matrix ι κ ℝ} {b : ι → ℝ} {g : κ → ℝ}
    (hg : M *ᵥ g = b) :
    ‖WithLp.toLp 2 (matrixMoorePenrose M *ᵥ b)‖ ≤ ‖WithLp.toLp 2 g‖ := by
  let g₀ : EuclideanSpace ℝ κ := WithLp.toLp 2 (matrixMoorePenrose M *ᵥ b)
  let gE : EuclideanSpace ℝ κ := WithLp.toLp 2 g
  have hg₀ : g₀ = (matrixMoorePenrose M * M).toEuclideanLin gE := by
    ext j
    change (matrixMoorePenrose M *ᵥ b) j = ((matrixMoorePenrose M * M) *ᵥ g) j
    rw [← hg, Matrix.mulVec_mulVec]
  have hsymm : (matrixMoorePenrose M * M).toEuclideanLin.IsSymmetric := by
    rw [matrix_mul_toEuclideanLin, toEuclideanLin_matrixMoorePenrose]
    exact M.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'
  have hker : (matrixMoorePenrose M * M).toEuclideanLin (gE - g₀) = 0 := by
    ext j
    change ((matrixMoorePenrose M * M) *ᵥ (g - matrixMoorePenrose M *ᵥ b)) j = 0
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hg,
      mulVec_matrixMoorePenrose_of_mem_range ⟨g, hg⟩, sub_self, Matrix.mulVec_zero,
      Pi.zero_apply]
  have horth : ⟪g₀, gE - g₀⟫_ℝ = 0 := by
    calc ⟪g₀, gE - g₀⟫_ℝ
        = ⟪(matrixMoorePenrose M * M).toEuclideanLin gE, gE - g₀⟫_ℝ := by rw [hg₀]
      _ = ⟪gE, (matrixMoorePenrose M * M).toEuclideanLin (gE - g₀)⟫_ℝ := hsymm gE (gE - g₀)
      _ = 0 := by rw [hker, inner_zero_right]
  have hpyth : ‖gE‖ ^ 2 = ‖g₀‖ ^ 2 + ‖gE - g₀‖ ^ 2 := by
    have hsplit : gE = g₀ + (gE - g₀) := (add_sub_cancel g₀ gE).symm
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hsq : ‖g₀‖ ^ 2 ≤ ‖gE‖ ^ 2 := by
    nlinarith [sq_nonneg ‖gE - g₀‖]
  exact (sq_le_sq₀ (norm_nonneg g₀) (norm_nonneg gE)).mp hsq

end MoorePenrose

/-! ### 3. Condition-Number LMI Uniqueness on a Positive Definite Ray -/

section ConditionNumberLMI

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Minimum eigenvalue of a positive-definite real matrix `M₀ : Matrix ι ι ℝ`. -/
noncomputable def minPosDefEigenvalue {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hM₀.isHermitian.eigenvalues

/-- Definitional unfolding of `minPosDefEigenvalue`. -/
theorem minPosDefEigenvalue_def {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) :
    minPosDefEigenvalue hM₀ =
      Finset.univ.inf' Finset.univ_nonempty hM₀.isHermitian.eigenvalues := rfl

/-- Maximum eigenvalue of a positive-definite real matrix `M₀ : Matrix ι ι ℝ`. -/
noncomputable def maxPosDefEigenvalue {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hM₀.isHermitian.eigenvalues

/-- Definitional unfolding of `maxPosDefEigenvalue`. -/
theorem maxPosDefEigenvalue_def {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) :
    maxPosDefEigenvalue hM₀ =
      Finset.univ.sup' Finset.univ_nonempty hM₀.isHermitian.eigenvalues := rfl

/-- Every positive-definite matrix has a strictly positive minimum eigenvalue. -/
theorem minPosDefEigenvalue_pos {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) :
    0 < minPosDefEigenvalue hM₀ := by
  rw [minPosDefEigenvalue_def, Finset.lt_inf'_iff]
  intro i _
  exact hM₀.eigenvalues_pos i

/-- For every index `i`, `minPosDefEigenvalue hM₀ ≤ hM₀.isHermitian.eigenvalues i`. -/
theorem minPosDefEigenvalue_le_eigenvalues {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) (i : ι) :
    minPosDefEigenvalue hM₀ ≤ hM₀.isHermitian.eigenvalues i :=
  Finset.inf'_le hM₀.isHermitian.eigenvalues (Finset.mem_univ i)

/-- For every index `i`, `hM₀.isHermitian.eigenvalues i ≤ maxPosDefEigenvalue hM₀`. -/
theorem eigenvalues_le_maxPosDefEigenvalue {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) (i : ι) :
    hM₀.isHermitian.eigenvalues i ≤ maxPosDefEigenvalue hM₀ :=
  Finset.le_sup' hM₀.isHermitian.eigenvalues (Finset.mem_univ i)

/-- The minimum eigenvalue of `M₀` is at most its maximum eigenvalue. -/
theorem minPosDefEigenvalue_le_maxPosDefEigenvalue {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) :
    minPosDefEigenvalue hM₀ ≤ maxPosDefEigenvalue hM₀ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (minPosDefEigenvalue_le_eigenvalues hM₀ i₀).trans
    (eigenvalues_le_maxPosDefEigenvalue hM₀ i₀)

/-- Every positive-definite matrix has a strictly positive maximum eigenvalue. -/
theorem maxPosDefEigenvalue_pos {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) :
    0 < maxPosDefEigenvalue hM₀ :=
  (minPosDefEigenvalue_pos hM₀).trans_le (minPosDefEigenvalue_le_maxPosDefEigenvalue hM₀)

omit [Nonempty ι] in
private lemma inner_eigenvectorBasis_self_smul_sub {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef)
    (α β : ℝ) (i : ι) :
    ⟪(hM₀.isHermitian.eigenvectorBasis i : EuclideanSpace ℝ ι),
        (α • M₀ - β • (1 : Matrix ι ι ℝ)).toEuclideanLin
          (hM₀.isHermitian.eigenvectorBasis i)⟫_ℝ =
      α * hM₀.isHermitian.eigenvalues i - β := by
  let b := hM₀.isHermitian.eigenvectorBasis
  have hMvec : M₀.toEuclideanLin (b i) = hM₀.isHermitian.eigenvalues i • b i := by
    ext k
    exact congrFun (hM₀.isHermitian.mulVec_eigenvectorBasis i) k
  have h1vec : (1 : Matrix ι ι ℝ).toEuclideanLin (b i) = b i := by
    ext k
    exact congrFun (Matrix.one_mulVec (b i).ofLp) k
  rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hMvec, h1vec, smul_smul, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, b.inner_eq_one i]
  ring

omit [Nonempty ι] in
private lemma posSemidef_iff_inner_toEuclideanLin_nonneg {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ x : EuclideanSpace ℝ ι, 0 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hA, fun x ↦ ?_⟩⟩
  · have hx := h x.ofLp
    have heq : ⟪x, A.toEuclideanLin x⟫_ℝ = star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    change (0 : ℝ) ≤ star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) at hx
    rwa [heq]
  · have hx := h (WithLp.toLp 2 x)
    have heq : ⟪WithLp.toLp 2 x, A.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = star x ⬝ᵥ (A *ᵥ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    rw [heq] at hx
    exact hx

omit [Nonempty ι] in
private lemma quadratic_form_eigenbasis_expansion {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, M₀.toEuclideanLin x⟫_ℝ =
      ∑ i : ι, hM₀.isHermitian.eigenvalues i * ‖hM₀.isHermitian.eigenvectorBasis.repr x i‖ ^ 2 := by
  let b := hM₀.isHermitian.eigenvectorBasis
  have horth : ∀ i, M₀.toEuclideanLin (b i) = (hM₀.isHermitian.eigenvalues i : ℝ) • b i := by
    intro i
    ext k
    exact congrFun (hM₀.isHermitian.mulVec_eigenvectorBasis i) k
  conv_lhs => rw [← b.sum_repr' x]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_inner, Finset.sum_eq_single i]
  · rw [map_smul, horth i, smul_smul, real_inner_smul_left, real_inner_smul_right,
      b.inner_eq_one i, mul_one, Real.norm_eq_abs, sq_abs, b.repr_apply_apply]
    ring
  · intro j _ hj
    rw [map_smul, horth i, smul_smul, real_inner_smul_left, real_inner_smul_right,
      b.orthonormal.inner_eq_zero hj, mul_zero, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

/-- Loewner lower-bound characterization along a positive-definite ray:
`1 ≤ α • M₀` holds if and only if `1 ≤ α * minPosDefEigenvalue hM₀`. -/
theorem one_le_smul_posDef_iff {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) (α : ℝ) :
    (1 : Matrix ι ι ℝ) ≤ α • M₀ ↔ 1 ≤ α * minPosDefEigenvalue hM₀ := by
  have hherm : (α • M₀ - (1 : Matrix ι ι ℝ)).IsHermitian :=
    (hM₀.isHermitian.smul (IsSelfAdjoint.all α)).sub Matrix.isHermitian_one
  rw [Matrix.le_iff, posSemidef_iff_inner_toEuclideanLin_nonneg hherm]
  constructor
  · intro h
    rw [minPosDefEigenvalue_def]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hM₀.isHermitian.eigenvalues
    rw [hi]
    have hi_nonneg := h (hM₀.isHermitian.eigenvectorBasis i)
    have heq := inner_eigenvectorBasis_self_smul_sub hM₀ α 1 i
    rw [one_smul] at heq
    linarith
  · intro hα x
    let b := hM₀.isHermitian.eigenvectorBasis
    have hquad := quadratic_form_eigenbasis_expansion hM₀ x
    have hnorm : ∑ i : ι, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
      simp_rw [b.repr_apply_apply]
      exact b.sum_sq_norm_inner_right x
    have h1x : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
      ext k
      exact congrFun (Matrix.one_mulVec x.ofLp) k
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1x, inner_sub_right,
      real_inner_smul_right, hquad, real_inner_self_eq_norm_sq, ← hnorm, Finset.mul_sum]
    have hα_pos : 0 < α := by
      have hmin := minPosDefEigenvalue_pos hM₀
      by_contra hnp
      have : α * minPosDefEigenvalue hM₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnp) hmin.le
      linarith
    have hsum : ∑ i : ι, ‖b.repr x i‖ ^ 2 ≤
        ∑ i : ι, α * (hM₀.isHermitian.eigenvalues i * ‖b.repr x i‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle : 1 ≤ α * hM₀.isHermitian.eigenvalues i :=
        hα.trans (mul_le_mul_of_nonneg_left (minPosDefEigenvalue_le_eigenvalues hM₀ i) hα_pos.le)
      nlinarith [sq_nonneg ‖b.repr x i‖]
    linarith

omit [Fintype ι] in
/-- If `(1 : Matrix ι ι ℝ) ≤ α • M₀` for positive-definite `M₀`, then `0 < α`. -/
theorem pos_of_one_le_smul_posDef {M₀ : Matrix ι ι ℝ} [Finite ι] (hM₀ : M₀.PosDef) {α : ℝ}
    (hα : (1 : Matrix ι ι ℝ) ≤ α • M₀) : 0 < α := by
  have : Fintype ι := Fintype.ofFinite ι
  have h1 := (one_le_smul_posDef_iff hM₀ α).mp hα
  have hmin := minPosDefEigenvalue_pos hM₀
  by_contra hnp
  have : α * minPosDefEigenvalue hM₀ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnp) hmin.le
  linarith

/-- Loewner upper-bound characterization along a positive-definite ray: for `0 ≤ α`,
`α • M₀ ≤ κ • 1` holds if and only if `α * maxPosDefEigenvalue hM₀ ≤ κ`. -/
theorem smul_posDef_le_smul_one_iff_of_nonneg {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef)
    {α : ℝ} (hα_nn : 0 ≤ α) (κ : ℝ) :
    α • M₀ ≤ κ • (1 : Matrix ι ι ℝ) ↔ α * maxPosDefEigenvalue hM₀ ≤ κ := by
  have hherm : (κ • (1 : Matrix ι ι ℝ) - α • M₀).IsHermitian :=
    ((Matrix.isHermitian_one (n := ι) (α := ℝ)).smul (IsSelfAdjoint.all κ)).sub
      (hM₀.isHermitian.smul (IsSelfAdjoint.all α))
  rw [Matrix.le_iff, posSemidef_iff_inner_toEuclideanLin_nonneg hherm]
  constructor
  · intro h
    rw [maxPosDefEigenvalue_def]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hM₀.isHermitian.eigenvalues
    rw [hi]
    have hi_nonneg := h (hM₀.isHermitian.eigenvectorBasis i)
    have heq := inner_eigenvectorBasis_self_smul_sub hM₀ (-α) (-κ) i
    have hrew : (-α) • M₀ - (-κ) • (1 : Matrix ι ι ℝ) = κ • (1 : Matrix ι ι ℝ) - α • M₀ := by
      ext r s
      simp [Matrix.sub_apply, Matrix.smul_apply]
      ring
    rw [hrew] at heq
    linarith
  · intro hκ x
    let b := hM₀.isHermitian.eigenvectorBasis
    have hquad := quadratic_form_eigenbasis_expansion hM₀ x
    have hnorm : ∑ i : ι, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
      simp_rw [b.repr_apply_apply]
      exact b.sum_sq_norm_inner_right x
    have h1x : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
      ext k
      exact congrFun (Matrix.one_mulVec x.ofLp) k
    rw [map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, h1x, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hquad, real_inner_self_eq_norm_sq, ← hnorm, Finset.mul_sum, Finset.mul_sum]
    have hsum : ∑ i : ι, α * (hM₀.isHermitian.eigenvalues i * ‖b.repr x i‖ ^ 2) ≤
        ∑ i : ι, κ * ‖b.repr x i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle : α * hM₀.isHermitian.eigenvalues i ≤ κ :=
        (mul_le_mul_of_nonneg_left (eigenvalues_le_maxPosDefEigenvalue hM₀ i) hα_nn).trans hκ
      nlinarith [sq_nonneg ‖b.repr x i‖]
    linarith

/-- Two-sided Loewner LMI characterization along a positive-definite ray:
`1 ≤ α • M₀ ∧ α • M₀ ≤ κ • 1` holds if and only if
`1 ≤ α * minPosDefEigenvalue hM₀ ∧ α * maxPosDefEigenvalue hM₀ ≤ κ`. -/
theorem smul_posDef_le_smul_one_iff {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) (α κ : ℝ) :
    ((1 : Matrix ι ι ℝ) ≤ α • M₀ ∧ α • M₀ ≤ κ • (1 : Matrix ι ι ℝ)) ↔
      (1 ≤ α * minPosDefEigenvalue hM₀ ∧ α * maxPosDefEigenvalue hM₀ ≤ κ) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hpos := pos_of_one_le_smul_posDef hM₀ h1
    exact ⟨(one_le_smul_posDef_iff hM₀ α).mp h1,
      (smul_posDef_le_smul_one_iff_of_nonneg hM₀ hpos.le κ).mp h2⟩
  · rintro ⟨h1, h2⟩
    have h1' : (1 : Matrix ι ι ℝ) ≤ α • M₀ := (one_le_smul_posDef_iff hM₀ α).mpr h1
    have hpos := pos_of_one_le_smul_posDef hM₀ h1'
    exact ⟨h1', (smul_posDef_le_smul_one_iff_of_nonneg hM₀ hpos.le κ).mpr h2⟩

/-- **Condition-number LMI uniqueness on a positive-definite ray**: for `hM₀ : M₀.PosDef`,
`α* = (minPosDefEigenvalue hM₀)⁻¹` and `κ* = maxPosDefEigenvalue hM₀ / minPosDefEigenvalue hM₀`
are feasible for `1 ≤ α* • M₀ ≤ κ* • 1` with `0 < α*` and `1 ≤ κ*`, minimize `κ²` over all
feasible pairs `(α, κ)`, and achieve equality `κ² = (κ*)²` if and only if `α = α* ∧ κ = κ*`. -/
theorem posDef_ray_condNumber_lmi_unique {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) :
    let αStar := (minPosDefEigenvalue hM₀)⁻¹
    let κStar := maxPosDefEigenvalue hM₀ / minPosDefEigenvalue hM₀
    (1 : Matrix ι ι ℝ) ≤ αStar • M₀ ∧
      αStar • M₀ ≤ κStar • (1 : Matrix ι ι ℝ) ∧
      0 < αStar ∧
      1 ≤ κStar ∧
      ∀ α κ : ℝ, (1 : Matrix ι ι ℝ) ≤ α • M₀ → α • M₀ ≤ κ • (1 : Matrix ι ι ℝ) →
        κStar ^ 2 ≤ κ ^ 2 ∧ (κ ^ 2 = κStar ^ 2 ↔ α = αStar ∧ κ = κStar) := by
  intro αStar κStar
  have hmin_pos : 0 < minPosDefEigenvalue hM₀ := minPosDefEigenvalue_pos hM₀
  have hmax_pos : 0 < maxPosDefEigenvalue hM₀ := maxPosDefEigenvalue_pos hM₀
  have hmin_le_max : minPosDefEigenvalue hM₀ ≤ maxPosDefEigenvalue hM₀ :=
    minPosDefEigenvalue_le_maxPosDefEigenvalue hM₀
  have hαStar_pos : 0 < αStar := inv_pos.mpr hmin_pos
  have hκStar_ge_one : 1 ≤ κStar := (one_le_div hmin_pos).mpr hmin_le_max
  have hfeas : (1 : Matrix ι ι ℝ) ≤ αStar • M₀ ∧ αStar • M₀ ≤ κStar • (1 : Matrix ι ι ℝ) := by
    rw [smul_posDef_le_smul_one_iff hM₀]
    refine ⟨by rw [inv_mul_cancel₀ hmin_pos.ne'], le_of_eq ?_⟩
    dsimp [αStar, κStar]
    rw [div_eq_inv_mul]
  refine ⟨hfeas.1, hfeas.2, hαStar_pos, hκStar_ge_one, fun α κ h1 h2 ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := (smul_posDef_le_smul_one_iff hM₀ α κ).mp ⟨h1, h2⟩
  have hα_ge : αStar ≤ α := by
    rw [show αStar = 1 / minPosDefEigenvalue hM₀ from (one_div _).symm, div_le_iff₀ hmin_pos]
    exact hlow
  have hκ_ge : κStar ≤ κ := by
    have hmul : αStar * maxPosDefEigenvalue hM₀ ≤ α * maxPosDefEigenvalue hM₀ :=
      mul_le_mul_of_nonneg_right hα_ge hmax_pos.le
    have heq : αStar * maxPosDefEigenvalue hM₀ = κStar := by
      dsimp [αStar, κStar]
      ring
    linarith
  have hκStar_pos : 0 < κStar := lt_of_lt_of_le zero_lt_one hκStar_ge_one
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκStar_pos hκ_ge
  have hsq_le : κStar ^ 2 ≤ κ ^ 2 :=
    pow_le_pow_left₀ hκStar_pos.le hκ_ge 2
  refine ⟨hsq_le, ?_⟩
  constructor
  · intro hsq_eq
    have hκ_eq : κ = κStar :=
      ((sq_eq_sq₀ hκ_pos.le hκStar_pos.le).mp hsq_eq)
    have hα_le : α ≤ αStar := by
      have h3 : α * maxPosDefEigenvalue hM₀ ≤ αStar * maxPosDefEigenvalue hM₀ := by
        calc α * maxPosDefEigenvalue hM₀ ≤ κ := hhigh
          _ = κStar := hκ_eq
          _ = αStar * maxPosDefEigenvalue hM₀ := by dsimp [αStar, κStar]; ring
      exact le_of_mul_le_mul_right h3 hmax_pos
    exact ⟨le_antisymm hα_le hα_ge, hκ_eq⟩
  · rintro ⟨_, rfl⟩
    rfl

end ConditionNumberLMI

end Papers.arxiv_2409_10884
