module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Karnamohit
   Ranka, Christine M. Isborn, "Incorporating memory into propagation of 1-electron reduced
   density matrices", arXiv:2403.15596, https://arxiv.org/abs/2403.15596, DOI:
   https://doi.org/10.1063/5.0223327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2403_15596.LinearDelay

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Superoperator Dynamics, LvN Spectral Obstruction, Complex SVD, and Schur Rank

This module formalizes four foundational components from
`mainREVISED.tex` (Harish S. Bhat, Hardeep Bassi, Karnamohit Ranka,
and Christine M. Isborn, *Incorporating Memory into Propagation of 1-Electron Reduced Density
Matrices*, `arXiv:2403.15596v2`), proved under standard Lean axioms:

1. **Vectorization & Superoperator TDCI Dynamics** (Section 3.2): column-major vectorization
   `vecCol` / `unvecCol` / `vecColLinearEquiv`, Kronecker product vectorization `vecCol_mul_mul`,
   superoperator Hamiltonian `superHamiltonian`, full TDCI density matrix `fullDensityMatrix` (with
   Hermitian, PSD, unit-trace, and `Matrix.IsDensityMatrix` properties), Liouville–von Neumann and
   superoperator ODEs, Kronecker-sum exponential identity `exp_kronecker_sum`, and unitarity of
   `exp (-i Δt ℋ)`.
2. **Liouville–von Neumann Spectral Obstruction** (Section 1.2): unitary similarity evolution
   `Q t = (U t)ᴴ * Q 0 * U t` for both time-independent and time-dependent Hermitian Hamiltonians,
   invariance of `charpoly` and `eigenvalues₀` under unitary conjugation, spectral obstruction
   theorems, and an explicit `2 × 2` trace-2 witness `lvnObstructionWitnessQ`.
3. **Complex SVD & Singular-Value Thresholded Pseudoinverse** (Section 4.3): existence of complex
   SVD `M = U * svdDiagMatrix r c σ * Vᴴ` via `TauCeti.Analysis.InnerProductSpace.SingularValues`,
   thresholded pseudoinverse `truncatedSvdPinv`, unconditional Penrose `{2,3,4}` properties, and
   exact `{1,2,3,4}` Moore–Penrose left-inverse recovery above relative threshold `rtol`.
4. **Delay Rank Characterization & Schur Complement** (Section 4.5, Appendix A.4): rank collapse
   when `backwardUnitaryProd` reduces to `1`, column-subset Schur complement
   `schurComplementOfColSubset`, and Proposition 7 (`rank_stacked_two_eq_two_mul_sq_of_schur` and
   its `delaySysMatrix` specialization at `l = 1`).

## Main declarations

- `Papers.arxiv_2403_15596.vecCol`, `Papers.arxiv_2403_15596.unvecCol`,
  `Papers.arxiv_2403_15596.vecColLinearEquiv`, `Papers.arxiv_2403_15596.vecCol_mul_mul`
- `Papers.arxiv_2403_15596.superHamiltonian`,
  `Papers.arxiv_2403_15596.superHamiltonian_mulVec_vecCol`
- `Papers.arxiv_2403_15596.fullDensityMatrix`,
  `Papers.arxiv_2403_15596.fullDensityMatrix_isDensityMatrix`
- `Papers.arxiv_2403_15596.hasDerivAt_fullDensityMatrix_lvn`,
  `Papers.arxiv_2403_15596.hasDerivAt_vecCol_fullDensityMatrix_superoperator`
- `Papers.arxiv_2403_15596.exp_kronecker_sum`,
  `Papers.arxiv_2403_15596.exp_neg_I_dt_superHamiltonian`,
  `Papers.arxiv_2403_15596.exp_neg_I_dt_superHamiltonian_mem_unitaryGroup`
- `Papers.arxiv_2403_15596.lvn_solution_eq_unitary_conj_const`,
  `Papers.arxiv_2403_15596.lvn_solution_eq_unitary_conj_td`,
  `Papers.arxiv_2403_15596.not_lvn_const_of_charpoly_ne`,
  `Papers.arxiv_2403_15596.not_lvn_const_of_eigenvalues_ne`,
  `Papers.arxiv_2403_15596.lvnObstructionWitnessQ`
- `Papers.arxiv_2403_15596.exists_complex_svd`,
  `Papers.arxiv_2403_15596.svdSigmaPinv`, `Papers.arxiv_2403_15596.truncatedSvdPinv`,
  `Papers.arxiv_2403_15596.truncatedSvdPinv_outer_inverse`,
  `Papers.arxiv_2403_15596.truncatedSvdPinv_isMoorePenroseInverse`
- `Papers.arxiv_2403_15596.delaySysMatrix_rank_eq_of_eq_one`,
  `Papers.arxiv_2403_15596.schurComplementOfColSubset`,
  `Papers.arxiv_2403_15596.rank_stacked_two_eq_two_mul_sq_of_schur`

## Source correspondence

- `\label{eqn:fulltdciden}`, `\label{eqn:superoperator}`, `\label{eqn:discsuper}`,
  `\label{eqn:kronsum}`: `vecCol`, `unvecCol`, `vecColLinearEquiv`, `vecCol_mul_mul`,
  `superHamiltonian`, `superHamiltonian_mulVec_vecCol`, `fullDensityMatrix`,
  `hasDerivAt_fullDensityMatrix_lvn`, `hasDerivAt_vecCol_fullDensityMatrix_superoperator`,
  `exp_kronecker_sum`, `exp_neg_I_dt_superHamiltonian`.
- `\label{eqn:lvn0}` (Section 1.2): `lvn_solution_eq_unitary_conj_const`,
  `lvn_solution_eq_unitary_conj_td`, `unitary_conj_charpoly_eq`,
  `unitary_conj_eigenvalues₀_eq`, `not_lvn_const_of_charpoly_ne`,
  `not_lvn_const_of_eigenvalues_ne`, `lvnObstructionWitnessQ`.
- `\label{eqn:sigreltol}` (Section 4.3): `svdDiagMatrix`, `exists_complex_svd`, `svdSigmaPinv`,
  `truncatedSvdPinv`, `truncatedSvdPinv_outer_inverse`, `isHermitian_mul_truncatedSvdPinv`,
  `isHermitian_truncatedSvdPinv_mul`, `truncatedSvdPinv_mul_eq_one`,
  `truncatedSvdPinv_isMoorePenroseInverse`.
- Section 4.5, `\label{sect:Schurproof}` (Proposition 7 `Schur`):
  `delaySysMatrix_rank_eq_of_eq_one`, `colSubsetMatrix`, `colComplMatrix`,
  `schurComplementOfColSubset`, `rank_stacked_two_eq_two_mul_sq_of_schur`,
  `rank_delaySysMatrix_one_eq_two_mul_sq_of_schur`.

-/

public section

open scoped Matrix ComplexOrder Kronecker

namespace Papers.arxiv_2403_15596

/-! ### 1. Column-major vectorization, superoperator Hamiltonian, and Kronecker exponentials -/

section Vectorization

/-- Column-major vectorization `vecCol A` of an `m × n` complex matrix `A`, indexed by `n × m`
so that column `j` is stacked in blocks `(j, i)`. -/
def vecCol {m n : Type*} (A : Matrix m n ℂ) : n × m → ℂ :=
  fun ji ↦ A ji.2 ji.1

/-- Definitional unfolding of `vecCol`. -/
theorem vecCol_def {m n : Type*} (A : Matrix m n ℂ) :
    vecCol A = fun ji ↦ A ji.2 ji.1 := by rfl

/-- Entrywise evaluation of `vecCol`. -/
@[simp, grind =] theorem vecCol_apply {m n : Type*} (A : Matrix m n ℂ) (ji : n × m) :
    vecCol A ji = A ji.2 ji.1 := by rfl

/-- Inverse of `vecCol`, reshaping a vector `v : n × m → ℂ` into an `m × n` matrix. -/
def unvecCol {m n : Type*} (v : n × m → ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ v (j, i)

/-- Definitional unfolding of `unvecCol`. -/
theorem unvecCol_def {m n : Type*} (v : n × m → ℂ) :
    unvecCol v = Matrix.of fun i j ↦ v (j, i) := by rfl

/-- Entrywise evaluation of `unvecCol`. -/
@[simp, grind =] theorem unvecCol_apply {m n : Type*} (v : n × m → ℂ) (i : m) (j : n) :
    unvecCol v i j = v (j, i) := by rfl

/-- Left inverse identity `unvecCol (vecCol A) = A`. -/
@[simp, grind =] theorem unvecCol_vecCol {m n : Type*} (A : Matrix m n ℂ) :
    unvecCol (vecCol A) = A := by rfl

/-- Right inverse identity `vecCol (unvecCol v) = v`. -/
@[simp, grind =] theorem vecCol_unvecCol {m n : Type*} (v : n × m → ℂ) :
    vecCol (unvecCol v) = v := by rfl

/-- Additivity of column-major vectorization. -/
@[simp] theorem vecCol_add {m n : Type*} (A B : Matrix m n ℂ) :
    vecCol (A + B) = vecCol A + vecCol B := by rfl

/-- Negation under column-major vectorization. -/
@[simp] theorem vecCol_neg {m n : Type*} (A : Matrix m n ℂ) :
    vecCol (-A) = -vecCol A := by rfl

/-- Subtraction under column-major vectorization. -/
@[simp] theorem vecCol_sub {m n : Type*} (A B : Matrix m n ℂ) :
    vecCol (A - B) = vecCol A - vecCol B := by rfl

/-- Scalar homogeneity of column-major vectorization. -/
@[simp] theorem vecCol_smul {m n : Type*} (c : ℂ) (A : Matrix m n ℂ) :
    vecCol (c • A) = c • vecCol A := by rfl

/-- Column-major vectorization as a `ℂ`-linear equivalence `Matrix m n ℂ ≃ₗ[ℂ] (n × m → ℂ)`. -/
def vecColLinearEquiv (m n : Type*) : Matrix m n ℂ ≃ₗ[ℂ] (n × m → ℂ) where
  toFun := vecCol
  invFun := unvecCol
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  left_inv A := unvecCol_vecCol A
  right_inv v := vecCol_unvecCol v

@[simp, grind =] theorem vecColLinearEquiv_apply (m n : Type*) (A : Matrix m n ℂ) :
    vecColLinearEquiv m n A = vecCol A := by rfl

@[simp, grind =] theorem vecColLinearEquiv_symm_apply (m n : Type*) (v : n × m → ℂ) :
    (vecColLinearEquiv m n).symm v = unvecCol v := by rfl

/-- **Kronecker–vectorization identity**: `vecCol (A * P * B) = (Bᵀ ⊗ₖ A) *ᵥ vecCol P`. -/
theorem vecCol_mul_mul {l m n p : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (P : Matrix m n ℂ) (B : Matrix n p ℂ) :
    vecCol (A * P * B) = (Bᵀ ⊗ₖ A) *ᵥ vecCol P := by
  ext ⟨j, i⟩
  simp only [vecCol_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring

/-- Left-multiplication specialization `vecCol (A * P) = (1 ⊗ₖ A) *ᵥ vecCol P`. -/
theorem vecCol_mul_left {l m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix l m ℂ) (P : Matrix m n ℂ) :
    vecCol (A * P) = ((1 : Matrix n n ℂ) ⊗ₖ A) *ᵥ vecCol P := by
  simpa only [Matrix.mul_one, Matrix.transpose_one] using vecCol_mul_mul A P (1 : Matrix n n ℂ)

/-- Right-multiplication specialization `vecCol (P * B) = (Bᵀ ⊗ₖ 1) *ᵥ vecCol P`. -/
theorem vecCol_mul_right {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (P : Matrix m n ℂ) (B : Matrix n p ℂ) :
    vecCol (P * B) = (Bᵀ ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ vecCol P := by
  simpa only [Matrix.one_mul] using vecCol_mul_mul (1 : Matrix m m ℂ) P B

/-- Superoperator Hamiltonian `ℋ = I ⊗ H - Hᵀ ⊗ I` generating vectorized Liouville–von Neumann
dynamics. -/
def superHamiltonian {n : Type*} [DecidableEq n] (H : Matrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ :=
  (1 : Matrix n n ℂ) ⊗ₖ H - Hᵀ ⊗ₖ (1 : Matrix n n ℂ)

/-- Definitional unfolding of `superHamiltonian`. -/
theorem superHamiltonian_def {n : Type*} [DecidableEq n] (H : Matrix n n ℂ) :
    superHamiltonian H = (1 : Matrix n n ℂ) ⊗ₖ H - Hᵀ ⊗ₖ (1 : Matrix n n ℂ) := by rfl

/-- Entrywise evaluation of `superHamiltonian`. -/
@[simp, grind =] theorem superHamiltonian_apply {n : Type*} [DecidableEq n]
    (H : Matrix n n ℂ) (i j : n × n) :
    superHamiltonian H i j =
      (1 : Matrix n n ℂ) i.1 j.1 * H i.2 j.2 - H j.1 i.1 * (1 : Matrix n n ℂ) i.2 j.2 := by
  rfl

/-- Action of `superHamiltonian H` on `vecCol P` encodes the commutator `[H, P] = H * P - P * H`. -/
theorem superHamiltonian_mulVec_vecCol {n : Type*} [Fintype n] [DecidableEq n]
    (H P : Matrix n n ℂ) :
    superHamiltonian H *ᵥ vecCol P = vecCol (H * P - P * H) := by
  rw [superHamiltonian_def, Matrix.sub_mulVec, ← vecCol_mul_left, ← vecCol_mul_right, vecCol_sub]

/-- Full TDCI density matrix `P = a * aᴴ` associated with a configuration coefficient vector `a`. -/
def fullDensityMatrix {n : Type*} (a : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec a (star a)

/-- Definitional unfolding of `fullDensityMatrix`. -/
theorem fullDensityMatrix_def {n : Type*} (a : n → ℂ) :
    fullDensityMatrix a = Matrix.vecMulVec a (star a) := by rfl

/-- Entrywise evaluation `fullDensityMatrix a i j = a i * star (a j)`. -/
@[simp, grind =] theorem fullDensityMatrix_apply {n : Type*} (a : n → ℂ) (i j : n) :
    fullDensityMatrix a i j = a i * star (a j) := by rfl

/-- `fullDensityMatrix a` is always Hermitian. -/
theorem fullDensityMatrix_isHermitian {n : Type*} (a : n → ℂ) :
    (fullDensityMatrix a).IsHermitian := by
  ext i j
  simp [mul_comm]

/-- `fullDensityMatrix a` is always positive semidefinite. -/
theorem fullDensityMatrix_posSemidef {n : Type*} [Finite n] (a : n → ℂ) :
    (fullDensityMatrix a).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star a

/-- If `a` is normalized (`star a ⬝ᵥ a = 1`), then `(fullDensityMatrix a).trace = 1`. -/
theorem fullDensityMatrix_trace_eq_one {n : Type*} [Fintype n] {a : n → ℂ}
    (ha : star a ⬝ᵥ a = 1) : (fullDensityMatrix a).trace = 1 := by
  simpa only [fullDensityMatrix_def, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply,
    dotProduct, Pi.star_apply, mul_comm] using ha

/-- If `a` is normalized (`star a ⬝ᵥ a = 1`), then `fullDensityMatrix a` is a density matrix. -/
theorem fullDensityMatrix_isDensityMatrix {n : Type*} [Fintype n] {a : n → ℂ}
    (ha : star a ⬝ᵥ a = 1) : (fullDensityMatrix a).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨fullDensityMatrix_posSemidef a, fullDensityMatrix_trace_eq_one ha⟩

end Vectorization

section MatrixCalculusHelpers

open scoped Matrix.Norms.Elementwise

private lemma hasDerivAt_matrix_entry {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℂ} {F' : Matrix m n ℂ} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact (hasDerivAt_pi (φ := fun s i j ↦ F s i j) (φ' := fun i j ↦ F' i j)).trans
    (forall_congr' fun i ↦ hasDerivAt_pi (φ := fun s j ↦ F s i j) (φ' := fun j ↦ F' i j))

private lemma differentiableAt_matrix_entry {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℂ} {t : ℝ} :
    DifferentiableAt ℝ F t ↔ ∀ i j, DifferentiableAt ℝ (fun s ↦ F s i j) t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact (differentiableAt_pi (Φ := fun s i j ↦ F s i j)).trans
    (forall_congr' fun i ↦ differentiableAt_pi (Φ := fun s j ↦ F s i j))

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {F : ℝ → Matrix l m ℂ} {F' : Matrix l m ℂ} {G : ℝ → Matrix m n ℂ} {G' : Matrix m n ℂ}
    {t : ℝ} (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s ↦ F s * G s) (F' * G t + F t * G') t := by
  rw [hasDerivAt_matrix_entry] at hF hG ⊢
  intro i j
  have hsum : HasDerivAt (fun s ↦ ∑ k : m, F s i k * G s k j)
      (∑ k : m, (F' i k * G t k j + F t i k * G' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hF i k).mul (hG k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_conjTranspose {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℂ} {F' : Matrix m n ℂ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s ↦ (F s)ᴴ) F'ᴴ t := by
  rw [hasDerivAt_matrix_entry] at hF ⊢
  intro i j
  have hconj : HasDerivAt (fun s ↦ star (F s j i)) (star (F' j i)) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hF j i)
  exact hconj

end MatrixCalculusHelpers

section SuperoperatorDynamics

section ElementwiseDeriv

open scoped Matrix.Norms.Elementwise

/-- **Liouville–von Neumann equation for the full TDCI density matrix.** If `a` solves the matrix
Schrödinger equation `da/dt = -i H(t) a(t)` with `(H t).IsHermitian`, then
`P(t) = fullDensityMatrix (a t)` satisfies `dP/dt = -i (H(t) P(t) - P(t) H(t))`. -/
theorem hasDerivAt_fullDensityMatrix_lvn {n : Type*} [Fintype n]
    {a : ℝ → n → ℂ} {H : ℝ → Matrix n n ℂ} {t : ℝ}
    (ha : HasDerivAt a (-Complex.I • (H t *ᵥ a t)) t) (hH : (H t).IsHermitian) :
    HasDerivAt (fun s ↦ fullDensityMatrix (a s))
      (-Complex.I • (H t * fullDensityMatrix (a t) - fullDensityMatrix (a t) * H t)) t := by
  rw [hasDerivAt_matrix_entry]
  rw [hasDerivAt_pi] at ha
  intro i j
  have hai := ha i
  have hajStar :
      HasDerivAt (fun s ↦ star (a s j)) (star ((-Complex.I • (H t *ᵥ a t)) j)) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (ha j)
  have hprod := hai.mul hajStar
  refine hprod.congr_deriv ?_
  have hHij : ∀ k : n, star (H t j k) = H t k j := fun k ↦ by
    simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq k) j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, fullDensityMatrix_apply,
    Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, star_mul', star_neg,
    Complex.star_def, Complex.conj_I, neg_neg, star_sum, hHij]
  simp only [Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg]
  rw [← Finset.sum_neg_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring

end ElementwiseDeriv

/-- **Superoperator formulation of the TDCI Liouville–von Neumann equation**:
`d/dt vecCol(P(t)) = -i ℋ(t) vecCol(P(t))`. -/
theorem hasDerivAt_vecCol_fullDensityMatrix_superoperator {n : Type*} [Fintype n] [DecidableEq n]
    {a : ℝ → n → ℂ} {H : ℝ → Matrix n n ℂ} {t : ℝ}
    (ha : HasDerivAt a (-Complex.I • (H t *ᵥ a t)) t) (hH : (H t).IsHermitian) :
    HasDerivAt (fun s ↦ vecCol (fullDensityMatrix (a s)))
      (-Complex.I • (superHamiltonian (H t) *ᵥ vecCol (fullDensityMatrix (a t)))) t := by
  have hlvn : HasDerivAt (fun s ↦ fullDensityMatrix (a s))
      (-Complex.I • (H t * fullDensityMatrix (a t) - fullDensityMatrix (a t) * H t)) t :=
    open scoped Matrix.Norms.Elementwise in hasDerivAt_fullDensityMatrix_lvn ha hH
  open scoped Matrix.Norms.Elementwise in
  rw [hasDerivAt_matrix_entry] at hlvn
  rw [hasDerivAt_pi]
  intro ⟨j, i⟩
  have hji : HasDerivAt (fun s ↦ fullDensityMatrix (a s) i j)
      ((-Complex.I • (H t * fullDensityMatrix (a t) - fullDensityMatrix (a t) * H t)) i j) t :=
    hlvn i j
  exact hji.congr_deriv (by
    simp only [vecCol_apply, superHamiltonian_mulVec_vecCol, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul])

private lemma exp_reindex_comm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : Matrix m m ℂ) :
    NormedSpace.exp (Matrix.reindex e e A) = Matrix.reindex e e (NormedSpace.exp A) := by
  have hpow : ∀ k : ℕ, ∀ i j : n,
      ((Matrix.reindex e e A) ^ k) i j = (Matrix.reindex e e (A ^ k)) i j := by
    intro k i j
    induction k generalizing i j with
    | zero => simp [Matrix.one_apply, e.symm.apply_eq_iff_eq]
    | succ k ih =>
      rw [pow_succ', pow_succ']
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      have hterm : ∀ x : n,
          A (e.symm i) (e.symm x) * ((A.submatrix e.symm e.symm) ^ k) x j =
            A (e.symm i) (e.symm x) * (A ^ k) (e.symm x) (e.symm j) := fun x ↦ by
        have ih' := ih x j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at ih'
        rw [ih']
      simp_rw [hterm]
      exact e.symm.sum_comp fun r ↦ A (e.symm i) r * (A ^ k) r (e.symm j)
  ext i j
  open scoped Matrix.Norms.Operator in
  exact Matrix.exp_apply_eq_of_forall_pow_apply_eq (Matrix.reindex e e A) A i j (e.symm i)
    (e.symm j) (fun k ↦ hpow k i j)

/-- **Kronecker-sum matrix exponential identity**:
`exp (A ⊗ₖ 1 + 1 ⊗ₖ B) = exp A ⊗ₖ exp B`. -/
theorem exp_kronecker_sum {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  have hcomm : Commute (A ⊗ₖ (1 : Matrix n n ℂ)) ((1 : Matrix m m ℂ) ⊗ₖ B) := by
    simp only [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hleft : NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℂ)) =
      NormedSpace.exp A ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [Matrix.kronecker_one, Matrix.exp_blockDiagonal]
    have hexp : NormedSpace.exp (fun _ : n ↦ A) = fun _ : n ↦ NormedSpace.exp A := by
      open scoped Matrix.Norms.Operator in
      convert Pi.exp_def (fun _ : n ↦ A) <;>
        exact (Matrix.linftyOpTopologicalSpace_eq m m ℂ).symm
    rw [hexp, ← Matrix.kronecker_one]
  have hright : NormedSpace.exp ((1 : Matrix m m ℂ) ⊗ₖ B) =
      (1 : Matrix m m ℂ) ⊗ₖ NormedSpace.exp B := by
    rw [Matrix.one_kronecker, exp_reindex_comm (Equiv.prodComm n m), Matrix.exp_blockDiagonal]
    have hexp : NormedSpace.exp (fun _ : m ↦ B) = fun _ : m ↦ NormedSpace.exp B := by
      open scoped Matrix.Norms.Operator in
      convert Pi.exp_def (fun _ : m ↦ B) <;>
        exact (Matrix.linftyOpTopologicalSpace_eq n n ℂ).symm
    rw [hexp, ← Matrix.one_kronecker]
  calc NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B)
      = NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℂ)) *
          NormedSpace.exp ((1 : Matrix m m ℂ) ⊗ₖ B) := Matrix.exp_add_of_commute _ _ hcomm
    _ = (NormedSpace.exp A ⊗ₖ (1 : Matrix n n ℂ)) *
          ((1 : Matrix m m ℂ) ⊗ₖ NormedSpace.exp B) := by rw [hleft, hright]
    _ = NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- For a Hermitian matrix `H` and real scalar `t`, `exp ((I * t) • H)` is unitary. -/
theorem exp_I_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, hH.eq]
  have hstar : star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ)) := by
    simp [mul_comm]
  have hcomm : Commute ((Complex.I * (t : ℂ)) • H) (-((Complex.I * (t : ℂ)) • H)) :=
    (Commute.refl _).neg_right
  rw [hstar, neg_smul, ← Matrix.exp_add_of_commute _ _ hcomm, add_neg_cancel, NormedSpace.exp_zero]

/-- **Discrete superoperator propagator factorization**:
`exp ((-i Δt) • ℋ) = exp ((i Δt) • Hᵀ) ⊗ₖ exp ((-i Δt) • H)`. -/
theorem exp_neg_I_dt_superHamiltonian {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (Δt : ℝ) :
    NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • superHamiltonian H) =
      NormedSpace.exp ((Complex.I * (Δt : ℂ)) • Hᵀ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) := by
  have hsplit : (-Complex.I * (Δt : ℂ)) • superHamiltonian H =
      ((Complex.I * (Δt : ℂ)) • Hᵀ) ⊗ₖ (1 : Matrix n n ℂ) +
        (1 : Matrix n n ℂ) ⊗ₖ ((-Complex.I * (Δt : ℂ)) • H) := by
    rw [superHamiltonian_def, smul_sub, Matrix.kronecker_smul, Matrix.smul_kronecker,
      sub_eq_add_neg, ← neg_smul, add_comm]
    congr 2
    simp
  rw [hsplit, exp_kronecker_sum]

/-- When `H` is Hermitian, the superoperator propagator `exp ((-i Δt) • superHamiltonian H)` is
unitary. -/
theorem exp_neg_I_dt_superHamiltonian_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (Δt : ℝ) :
    NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • superHamiltonian H) ∈
      Matrix.unitaryGroup (n × n) ℂ := by
  rw [exp_neg_I_dt_superHamiltonian]
  have hHt : NormedSpace.exp ((Complex.I * (Δt : ℂ)) • Hᵀ) ∈ Matrix.unitaryGroup n ℂ := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    exact Matrix.transpose_mem_unitaryGroup_iff.mpr (exp_I_smul_mem_unitaryGroup hH Δt)
  have hHneg : NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H) ∈ Matrix.unitaryGroup n ℂ := by
    have hEq : (-Complex.I * (Δt : ℂ)) • H = (Complex.I * ((-Δt : ℝ) : ℂ)) • H := by
      push_cast; ring_nf
    rw [hEq]
    exact exp_I_smul_mem_unitaryGroup hH (-Δt)
  exact Matrix.kronecker_mem_unitary hHt hHneg

end SuperoperatorDynamics

/-! ### 2. Liouville–von Neumann spectral obstruction -/

section ExpSmulDeriv

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_exp_smul_operator {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • X))
      (NormedSpace.exp ((t : ℂ) • X) * X) t := by
  have hfun : (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • X)) =
      fun s : ℝ ↦ NormedSpace.exp (s • X) := by
    ext s; simp
  rw [hfun]
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) X t

private lemma hasDerivAt_exp_smul_entry {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • X) i j)
      ((NormedSpace.exp ((t : ℂ) • X) * X) i j) t := by
  open scoped Matrix.Norms.Operator in
  let e : Matrix n n ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1
      fun M ↦ by
        change ‖M i j‖ ≤ 1 * ‖M‖
        simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M i j
  exact e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_operator X t)

end ExpSmulDeriv

section LvnSpectralObstruction

open scoped Matrix.Norms.Elementwise

private lemma hasDerivAt_exp_I_smul {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • H))
      (Complex.I • (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * H)) t := by
  have hfun : (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • H)) =
      fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • (Complex.I • H)) := by
    ext s
    rw [smul_smul, mul_comm (s : ℂ) Complex.I]
  rw [hfun, ← Matrix.mul_smul]
  rw [hasDerivAt_matrix_entry]
  intro i j
  simpa only [smul_smul, mul_comm (t : ℂ) Complex.I] using
    hasDerivAt_exp_smul_entry (Complex.I • H) t i j

/-- **Time-dependent Liouville–von Neumann unitary similarity law**: if `H(s)` is Hermitian,
`U(s)` is a unitary propagator with `U 0 = 1` and `dU/ds = i U(s) H(s)`, and
`dQ/ds = -i [H(s), Q(s)]`, then `Q t = (U t)ᴴ * Q 0 * U t` for every `t : ℝ`. -/
theorem lvn_solution_eq_unitary_conj_td {n : Type*} [Fintype n] [DecidableEq n]
    {H U Q : ℝ → Matrix n n ℂ}
    (hH : ∀ s : ℝ, (H s).IsHermitian)
    (hU0 : U 0 = 1)
    (hUunit : ∀ s : ℝ, U s ∈ Matrix.unitaryGroup n ℂ)
    (hUderiv : ∀ s : ℝ, HasDerivAt U (Complex.I • (U s * H s)) s)
    (hQderiv : ∀ s : ℝ, HasDerivAt Q (-Complex.I • (H s * Q s - Q s * H s)) s)
    (t : ℝ) :
    Q t = (U t)ᴴ * Q 0 * U t := by
  let W : ℝ → Matrix n n ℂ := fun s ↦ U s * Q s * (U s)ᴴ
  have hWderiv : ∀ s : ℝ, HasDerivAt W 0 s := by
    intro s
    have hUadj : HasDerivAt (fun u ↦ (U u)ᴴ) (-Complex.I • (H s * (U s)ᴴ)) s := by
      have h := hasDerivAt_conjTranspose (hUderiv s)
      rwa [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (hH s).eq,
        Complex.star_def, Complex.conj_I] at h
    have hUQ : HasDerivAt (fun u ↦ U u * Q u)
        (Complex.I • (U s * H s) * Q s + U s * (-Complex.I • (H s * Q s - Q s * H s))) s :=
      hasDerivAt_matrix_mul (hUderiv s) (hQderiv s)
    have hW := hasDerivAt_matrix_mul hUQ hUadj
    refine hW.congr_deriv ?_
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, smul_sub, neg_smul, Matrix.mul_assoc]
    abel
  have hWconst : W t = W 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hWderiv s).differentiableAt)
      (fun s ↦ (hWderiv s).deriv) t 0
  have hW0 : W 0 = Q 0 := by simp [W, hU0]
  have hUnit1 : (U t)ᴴ * U t = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp (hUunit t))
  calc Q t = 1 * Q t * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = ((U t)ᴴ * U t) * Q t * ((U t)ᴴ * U t) := by rw [hUnit1]
    _ = (U t)ᴴ * W t * U t := by simp only [W, Matrix.mul_assoc]
    _ = (U t)ᴴ * Q 0 * U t := by rw [hWconst, hW0]

/-- **Time-independent Liouville–von Neumann unitary similarity law**: if `H` is Hermitian and
`dQ/ds = -i [H, Q(s)]`, then `Q t = (U t)ᴴ * Q 0 * U t` for `U t = exp ((i t) • H)`. -/
theorem lvn_solution_eq_unitary_conj_const {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} {Q : ℝ → Matrix n n ℂ} (hH : H.IsHermitian)
    (hQderiv : ∀ s : ℝ, HasDerivAt Q (-Complex.I • (H * Q s - Q s * H)) s) (t : ℝ) :
    Q t = (NormedSpace.exp ((Complex.I * (t : ℂ)) • H))ᴴ * Q 0 *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) :=
  lvn_solution_eq_unitary_conj_td (H := fun _ ↦ H)
    (U := fun s ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • H))
    (fun _ ↦ hH) (by simp) (exp_I_smul_mem_unitaryGroup hH) (hasDerivAt_exp_I_smul H) hQderiv t

/-- Characteristic polynomial invariance under unitary conjugation `Uᴴ * A * U`. -/
theorem unitary_conj_charpoly_eq {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ)ᴴ * A * (U : Matrix n n ℂ)).charpoly = A.charpoly := by
  have hmul : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.2)
  rw [Matrix.charpoly_mul_comm ((U : Matrix n n ℂ)ᴴ * A) (U : Matrix n n ℂ),
    ← Matrix.mul_assoc, hmul, Matrix.one_mul]

/-- Eigenvalue tuple `eigenvalues` invariance for Hermitian matrices under unitary conjugation. -/
theorem unitary_conj_eigenvalues_eq {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (Matrix.isHermitian_conjTranspose_mul_mul (U : Matrix n n ℂ) hA).eigenvalues =
      hA.eigenvalues :=
  (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (unitary_conj_charpoly_eq U A)

/-- Sorted eigenvalue list `eigenvalues₀` invariance under unitary conjugation. -/
theorem unitary_conj_eigenvalues₀_eq {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (Matrix.isHermitian_conjTranspose_mul_mul (U : Matrix n n ℂ) hA).eigenvalues₀ =
      hA.eigenvalues₀ := by
  rw [← List.ofFn_inj, ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, unitary_conj_charpoly_eq U A]

/-- **Spectral obstruction (characteristic polynomial form)**: if `(Q t).charpoly ≠ (Q 0).charpoly`,
then no Hermitian matrix `H` satisfies the Liouville–von Neumann equation for `Q`. -/
theorem not_lvn_const_of_charpoly_ne {n : Type*} [Fintype n] [DecidableEq n]
    {Q : ℝ → Matrix n n ℂ} {t : ℝ} (hne : (Q t).charpoly ≠ (Q 0).charpoly) :
    ¬ ∃ H : Matrix n n ℂ, H.IsHermitian ∧
      ∀ s : ℝ, HasDerivAt Q (-Complex.I • (H * Q s - Q s * H)) s := by
  rintro ⟨H, hH, hQderiv⟩
  apply hne
  let U : Matrix.unitaryGroup n ℂ :=
    ⟨NormedSpace.exp ((Complex.I * (t : ℂ)) • H), exp_I_smul_mem_unitaryGroup hH t⟩
  have hQt : Q t = (U : Matrix n n ℂ)ᴴ * Q 0 * (U : Matrix n n ℂ) :=
    lvn_solution_eq_unitary_conj_const hH hQderiv t
  rw [hQt]
  exact unitary_conj_charpoly_eq U (Q 0)

/-- **Spectral obstruction (ordered eigenvalues form)**: if `Q 0` and `Q t` are Hermitian with
unequal sorted eigenvalues `eigenvalues₀`, then no Hermitian matrix `H` satisfies the
Liouville–von Neumann equation for `Q`. -/
theorem not_lvn_const_of_eigenvalues_ne {n : Type*} [Fintype n] [DecidableEq n]
    {Q : ℝ → Matrix n n ℂ} {t : ℝ} (hQ0 : (Q 0).IsHermitian) (hQt : (Q t).IsHermitian)
    (hne : hQt.eigenvalues₀ ≠ hQ0.eigenvalues₀) :
    ¬ ∃ H : Matrix n n ℂ, H.IsHermitian ∧
      ∀ s : ℝ, HasDerivAt Q (-Complex.I • (H * Q s - Q s * H)) s := by
  refine not_lvn_const_of_charpoly_ne (t := t) fun hcp ↦ hne ?_
  rw [← List.ofFn_inj, ← hQt.sort_roots_charpoly_eq_eigenvalues₀,
    ← hQ0.sort_roots_charpoly_eq_eigenvalues₀, hcp]

/-- **Time-dependent spectral obstruction (characteristic polynomial form)**: if
`(Q t).charpoly ≠ (Q 0).charpoly`, then no time-dependent Hermitian `H` with unitary propagator
`U` (`U 0 = 1`, `dU/ds = i U H`) satisfies the Liouville–von Neumann equation for `Q`. -/
theorem not_lvn_td_of_charpoly_ne {n : Type*} [Fintype n] [DecidableEq n]
    {Q : ℝ → Matrix n n ℂ} {t : ℝ} (hne : (Q t).charpoly ≠ (Q 0).charpoly) :
    ¬ ∃ H U : ℝ → Matrix n n ℂ,
      (∀ s, (H s).IsHermitian) ∧ U 0 = 1 ∧ (∀ s, U s ∈ Matrix.unitaryGroup n ℂ) ∧
      (∀ s, HasDerivAt U (Complex.I • (U s * H s)) s) ∧
      (∀ s, HasDerivAt Q (-Complex.I • (H s * Q s - Q s * H s)) s) := by
  rintro ⟨H, U, hH, hU0, hUunit, hUderiv, hQderiv⟩
  apply hne
  have hQt := lvn_solution_eq_unitary_conj_td hH hU0 hUunit hUderiv hQderiv t
  rw [hQt]
  exact unitary_conj_charpoly_eq ⟨U t, hUunit t⟩ (Q 0)

/-- **Time-dependent spectral obstruction (ordered eigenvalues form)**: if `Q 0` and `Q t` are
Hermitian with unequal `eigenvalues₀`, then no time-dependent Hermitian `H` with unitary
propagator `U` satisfies the Liouville–von Neumann equation for `Q`. -/
theorem not_lvn_td_of_eigenvalues_ne {n : Type*} [Fintype n] [DecidableEq n]
    {Q : ℝ → Matrix n n ℂ} {t : ℝ} (hQ0 : (Q 0).IsHermitian) (hQt : (Q t).IsHermitian)
    (hne : hQt.eigenvalues₀ ≠ hQ0.eigenvalues₀) :
    ¬ ∃ H U : ℝ → Matrix n n ℂ,
      (∀ s, (H s).IsHermitian) ∧ U 0 = 1 ∧ (∀ s, U s ∈ Matrix.unitaryGroup n ℂ) ∧
      (∀ s, HasDerivAt U (Complex.I • (U s * H s)) s) ∧
      (∀ s, HasDerivAt Q (-Complex.I • (H s * Q s - Q s * H s)) s) := by
  refine not_lvn_td_of_charpoly_ne (t := t) fun hcp ↦ hne ?_
  rw [← List.ofFn_inj, ← hQt.sort_roots_charpoly_eq_eigenvalues₀,
    ← hQ0.sort_roots_charpoly_eq_eigenvalues₀, hcp]

/-- Concrete smooth `2 × 2` Hermitian positive-definite trace-2 witness trajectory
`Q(t) = diag(1 + t^2/(2(1+t^2)), 1 - t^2/(2(1+t^2)))` illustrating the spectral obstruction
to any Liouville–von Neumann evolution. -/
noncomputable def lvnObstructionWitnessQ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let δ : ℝ := t ^ 2 / (2 * (1 + t ^ 2))
  Matrix.diagonal ![(1 + δ : ℂ), (1 - δ : ℂ)]

theorem lvnObstructionWitnessQ_def (t : ℝ) :
    lvnObstructionWitnessQ t =
      Matrix.diagonal ![(1 + (t ^ 2 / (2 * (1 + t ^ 2)) : ℝ) : ℂ),
        (1 - (t ^ 2 / (2 * (1 + t ^ 2)) : ℝ) : ℂ)] := by rfl

/-- `lvnObstructionWitnessQ t` is Hermitian for every `t : ℝ`. -/
theorem lvnObstructionWitnessQ_isHermitian (t : ℝ) :
    (lvnObstructionWitnessQ t).IsHermitian := by
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  ext i
  fin_cases i <;> simp

/-- `lvnObstructionWitnessQ t` is positive definite for every `t : ℝ`. -/
theorem lvnObstructionWitnessQ_posDef (t : ℝ) :
    (lvnObstructionWitnessQ t).PosDef := by
  have hden : 0 < 2 * (1 + t ^ 2) := by positivity
  have hδ1 : t ^ 2 / (2 * (1 + t ^ 2)) < 1 := by
    rw [div_lt_one hden]
    nlinarith [sq_nonneg t]
  have hδ0 : 0 ≤ t ^ 2 / (2 * (1 + t ^ 2)) := by positivity
  have hdiag : lvnObstructionWitnessQ t =
      Matrix.diagonal (RCLike.ofReal ∘ ![1 + t ^ 2 / (2 * (1 + t ^ 2)),
        1 - t ^ 2 / (2 * (1 + t ^ 2))]) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lvnObstructionWitnessQ]
  rw [hdiag, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · change (0 : ℂ) < ((1 + t ^ 2 / (2 * (1 + t ^ 2)) : ℝ) : ℂ)
    rw [Complex.zero_lt_real]
    linarith
  · change (0 : ℂ) < ((1 - t ^ 2 / (2 * (1 + t ^ 2)) : ℝ) : ℂ)
    rw [Complex.zero_lt_real]
    linarith

/-- `lvnObstructionWitnessQ t` has constant trace `2` for every `t : ℝ`. -/
theorem lvnObstructionWitnessQ_trace (t : ℝ) : (lvnObstructionWitnessQ t).trace = 2 := by
  simp only [lvnObstructionWitnessQ, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- `lvnObstructionWitnessQ` is differentiable everywhere on `ℝ`. -/
theorem lvnObstructionWitnessQ_differentiable : Differentiable ℝ lvnObstructionWitnessQ := by
  let δ : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * (1 + t ^ 2))
  have hδ : Differentiable ℝ δ :=
    (differentiable_pow 2).div (differentiable_const _ |>.add (differentiable_pow 2) |>.const_mul _)
      fun t ↦ by positivity
  intro t
  rw [differentiableAt_matrix_entry]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [lvnObstructionWitnessQ_def, δ, Function.comp_def] using
      (differentiableAt_const (1 : ℂ)).add (Complex.ofRealCLM.differentiableAt.comp t (hδ t))
  · simp [lvnObstructionWitnessQ_def]
  · simp [lvnObstructionWitnessQ_def]
  · simpa [lvnObstructionWitnessQ_def, δ, Function.comp_def] using
      (differentiableAt_const (1 : ℂ)).sub (Complex.ofRealCLM.differentiableAt.comp t (hδ t))

/-- `lvnObstructionWitnessQ` has unequal characteristic polynomials at `t = 0` and `t = 1`. -/
theorem lvnObstructionWitnessQ_charpoly_ne :
    (lvnObstructionWitnessQ 1).charpoly ≠ (lvnObstructionWitnessQ 0).charpoly := by
  intro h
  have hev := congrArg (Polynomial.eval (1 : ℂ)) h
  have h0 : lvnObstructionWitnessQ 0 = Matrix.diagonal ![(1 : ℂ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lvnObstructionWitnessQ]
  have h1 : lvnObstructionWitnessQ 1 = Matrix.diagonal ![(5 / 4 : ℂ), 3 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lvnObstructionWitnessQ] <;> norm_num
  rw [h0, h1, Matrix.charpoly_diagonal, Matrix.charpoly_diagonal, Fin.prod_univ_two,
    Fin.prod_univ_two] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hev
  norm_num at hev

/-- `lvnObstructionWitnessQ` has unequal `eigenvalues₀` at `t = 0` and `t = 1`. -/
theorem lvnObstructionWitnessQ_eigenvalues₀_ne :
    (lvnObstructionWitnessQ_isHermitian 1).eigenvalues₀ ≠
      (lvnObstructionWitnessQ_isHermitian 0).eigenvalues₀ := by
  intro h
  have hlist : List.ofFn (lvnObstructionWitnessQ_isHermitian 1).eigenvalues₀ =
      List.ofFn (lvnObstructionWitnessQ_isHermitian 0).eigenvalues₀ := congrArg List.ofFn h
  rw [← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀] at hlist
  have h0 : lvnObstructionWitnessQ 0 = Matrix.diagonal ![(1 : ℂ), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lvnObstructionWitnessQ]
  have h1 : lvnObstructionWitnessQ 1 = Matrix.diagonal ![(5 / 4 : ℂ), 3 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lvnObstructionWitnessQ] <;> norm_num
  have hr0 : (lvnObstructionWitnessQ 0).charpoly.roots = {(1 : ℂ), 1} := by
    rw [h0, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C]
    rfl
  have hr1 : (lvnObstructionWitnessQ 1).charpoly.roots = {(5 / 4 : ℂ), 3 / 4} := by
    rw [h1, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  rw [hr1, hr0] at hlist
  have hmem : (5 / 4 : ℝ) ∈ ((Multiset.map RCLike.re ({(5 / 4 : ℂ), 3 / 4} : Multiset ℂ)).sort
      (· ≥ ·)) := by
    simp
  rw [hlist] at hmem
  simp only [Multiset.mem_sort, Multiset.mem_map] at hmem
  rcases hmem with ⟨z, hz1, hz2⟩
  have hz1' : z = 1 := by simpa using hz1
  subst hz1'
  norm_num at hz2

/-- No Hermitian matrix `H` satisfies the Liouville–von Neumann equation for
`lvnObstructionWitnessQ`. -/
theorem not_exists_lvn_const_lvnObstructionWitnessQ :
    ¬ ∃ H : Matrix (Fin 2) (Fin 2) ℂ, H.IsHermitian ∧
      ∀ s : ℝ, HasDerivAt lvnObstructionWitnessQ
        (-Complex.I • (H * lvnObstructionWitnessQ s - lvnObstructionWitnessQ s * H)) s :=
  not_lvn_const_of_charpoly_ne lvnObstructionWitnessQ_charpoly_ne

/-- No time-dependent Hermitian `H` with unitary propagator `U` satisfies the Liouville–von
Neumann equation for `lvnObstructionWitnessQ`. -/
theorem not_exists_lvn_td_lvnObstructionWitnessQ :
    ¬ ∃ H U : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ s, (H s).IsHermitian) ∧ U 0 = 1 ∧ (∀ s, U s ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ s, HasDerivAt U (Complex.I • (U s * H s)) s) ∧
      (∀ s, HasDerivAt lvnObstructionWitnessQ
        (-Complex.I • (H s * lvnObstructionWitnessQ s - lvnObstructionWitnessQ s * H s)) s) :=
  not_lvn_td_of_charpoly_ne lvnObstructionWitnessQ_charpoly_ne

end LvnSpectralObstruction

/-! ### 3. Complex SVD and singular-value thresholded pseudoinverse -/

section ComplexSvd

/-- Rectangular `r × c` diagonal matrix carrying singular values `σ : Fin (min r c) → ℝ` on its
main diagonal. -/
def svdDiagMatrix (r c : ℕ) (σ : Fin (min r c) → ℝ) : Matrix (Fin r) (Fin c) ℂ :=
  Matrix.of fun (i : Fin r) (j : Fin c) ↦
    if h : (i : ℕ) = j then ((σ ⟨i, lt_min i.isLt (h ▸ j.isLt)⟩ : ℝ) : ℂ) else 0

theorem svdDiagMatrix_def (r c : ℕ) (σ : Fin (min r c) → ℝ) :
    svdDiagMatrix r c σ = Matrix.of fun (i : Fin r) (j : Fin c) ↦
      if h : (i : ℕ) = j then ((σ ⟨i, lt_min i.isLt (h ▸ j.isLt)⟩ : ℝ) : ℂ) else 0 := by rfl

@[simp, grind =] theorem svdDiagMatrix_apply (r c : ℕ) (σ : Fin (min r c) → ℝ)
    (i : Fin r) (j : Fin c) :
    svdDiagMatrix r c σ i j =
      if h : (i : ℕ) = j then ((σ ⟨i, lt_min i.isLt (h ▸ j.isLt)⟩ : ℝ) : ℂ) else 0 := by rfl

/-- Diagonal entry of `svdDiagMatrix` when `(i : ℕ) = j`. -/
theorem svdDiagMatrix_apply_eq (r c : ℕ) (σ : Fin (min r c) → ℝ) {i : Fin r} {j : Fin c}
    (hij : (i : ℕ) = j) :
    svdDiagMatrix r c σ i j = ((σ ⟨i, lt_min i.isLt (hij ▸ j.isLt)⟩ : ℝ) : ℂ) := by
  simp only [svdDiagMatrix_apply, hij, ↓reduceDIte]

/-- Off-diagonal entries of `svdDiagMatrix` vanish. -/
theorem svdDiagMatrix_apply_ne (r c : ℕ) (σ : Fin (min r c) → ℝ) {i : Fin r} {j : Fin c}
    (hij : (i : ℕ) ≠ j) : svdDiagMatrix r c σ i j = 0 := by
  simp only [svdDiagMatrix_apply, hij, ↓reduceDIte]

/-- **Complex Singular Value Decomposition (SVD)**: every `r × c` complex matrix `M` admits unitary
factors `U ∈ U(r)` and `V ∈ U(c)` such that `M = U * svdDiagMatrix r c σ * Vᴴ`, where
`σ i = (Matrix.toEuclideanLin M).singularValues i` is nonnegative and antitone. -/
theorem exists_complex_svd {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℂ) :
    ∃ (U : Matrix.unitaryGroup (Fin r) ℂ) (V : Matrix.unitaryGroup (Fin c) ℂ)
      (σ : Fin (min r c) → ℝ),
      (∀ i : Fin (min r c), σ i = (Matrix.toEuclideanLin M).singularValues i) ∧
      (∀ i : Fin (min r c), 0 ≤ σ i) ∧
      Antitone σ ∧
      M = (U : Matrix (Fin r) (Fin r) ℂ) * svdDiagMatrix r c σ *
        (V : Matrix (Fin c) (Fin c) ℂ)ᴴ := by
  let e := EuclideanSpace.basisFun (Fin c) ℂ
  let f := EuclideanSpace.basisFun (Fin r) ℂ
  obtain ⟨Ulin, Vlin, hlin⟩ :=
    (Matrix.toEuclideanLin M).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let σ : Fin (min r c) → ℝ := fun i ↦ (Matrix.toEuclideanLin M).singularValues i
  let U : Matrix.unitaryGroup (Fin r) ℂ :=
    ⟨Ulin.toMatrix f.toBasis f.toBasis, Ulin.toMatrix_mem_unitaryGroup f f⟩
  let W : Matrix.unitaryGroup (Fin c) ℂ :=
    ⟨Vlin.toMatrix e.toBasis e.toBasis, Vlin.toMatrix_mem_unitaryGroup e e⟩
  let V : Matrix.unitaryGroup (Fin c) ℂ := W⁻¹
  refine ⟨U, V, σ, fun _ ↦ rfl, fun i ↦ LinearMap.singularValues_nonneg _ _,
    fun i j hij ↦ LinearMap.singularValues_antitone _ hij, ?_⟩
  have hcU : (Ulin : EuclideanSpace ℂ (Fin r) →ₗ[ℂ] EuclideanSpace ℂ (Fin r)) =
      Ulin.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (Vlin : EuclideanSpace ℂ (Fin c) →ₗ[ℂ] EuclideanSpace ℂ (Fin c)) =
      Vlin.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hcU, hcV] at hlin
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hlin
  nth_rw 1 [Matrix.toEuclideanLin_eq_toLin_orthonormal] at hmat
  rw [LinearMap.toMatrix_toLin,
    LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
    LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
    LinearMap.toMatrix_toLin] at hmat
  have hVcoe :
      (V : Matrix (Fin c) (Fin c) ℂ)ᴴ = (W : Matrix (Fin c) (Fin c) ℂ) := by
    simp [V, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
  rw [hmat, hVcoe, ← Matrix.mul_assoc]
  congr 2
  ext j i
  by_cases hji : (j : ℕ) = i
  · simp [hji, σ]
  · simp [hji]

/-- Relative-tolerance thresholded diagonal matrix `Σ⁺ : Matrix (Fin c) (Fin r) ℂ`
(`eqn:sigreltol`): diagonal entry `(j, j)` is `(σ j)⁻¹` if `σ j > rtol * σ₀`, else `0`. -/
noncomputable def svdSigmaPinv (r c : ℕ) (σ : Fin (min r c) → ℝ) (rtol : ℝ) :
    Matrix (Fin c) (Fin r) ℂ :=
  let σ0 : ℝ := if h0 : 0 < min r c then σ ⟨0, h0⟩ else 0
  Matrix.of fun (j : Fin c) (i : Fin r) ↦
    if h : (j : ℕ) = i then
      let s := σ ⟨j, lt_min (h ▸ i.isLt) j.isLt⟩
      if s > rtol * σ0 then ((s⁻¹ : ℝ) : ℂ) else 0
    else 0

theorem svdSigmaPinv_def (r c : ℕ) (σ : Fin (min r c) → ℝ) (rtol : ℝ) :
    svdSigmaPinv r c σ rtol =
      let σ0 : ℝ := if h0 : 0 < min r c then σ ⟨0, h0⟩ else 0
      Matrix.of fun (j : Fin c) (i : Fin r) ↦
        if h : (j : ℕ) = i then
          let s := σ ⟨j, lt_min (h ▸ i.isLt) j.isLt⟩
          if s > rtol * σ0 then ((s⁻¹ : ℝ) : ℂ) else 0
        else 0 := by rfl

@[simp, grind =] theorem svdSigmaPinv_apply (r c : ℕ) (σ : Fin (min r c) → ℝ) (rtol : ℝ)
    (j : Fin c) (i : Fin r) :
    svdSigmaPinv r c σ rtol j i =
      let σ0 : ℝ := if h0 : 0 < min r c then σ ⟨0, h0⟩ else 0
      if h : (j : ℕ) = i then
        let s := σ ⟨j, lt_min (h ▸ i.isLt) j.isLt⟩
        if s > rtol * σ0 then ((s⁻¹ : ℝ) : ℂ) else 0
      else 0 := by rfl

private lemma svdSigmaPinv_apply_eq (r c : ℕ) (σ : Fin (min r c) → ℝ) (rtol : ℝ)
    {j : Fin c} {i : Fin r} (hji : (j : ℕ) = i) :
    svdSigmaPinv r c σ rtol j i =
      let σ0 : ℝ := if h0 : 0 < min r c then σ ⟨0, h0⟩ else 0
      let s := σ ⟨j, lt_min (hji ▸ i.isLt) j.isLt⟩
      if s > rtol * σ0 then ((s⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [svdSigmaPinv_apply, hji, ↓reduceDIte]

private lemma svdSigmaPinv_apply_ne (r c : ℕ) (σ : Fin (min r c) → ℝ) (rtol : ℝ)
    {j : Fin c} {i : Fin r} (hji : (j : ℕ) ≠ i) :
    svdSigmaPinv r c σ rtol j i = 0 := by
  simp only [svdSigmaPinv_apply, hji, ↓reduceDIte]

/-- Singular-value thresholded pseudoinverse `G = V * svdSigmaPinv r c σ rtol * Uᴴ`. -/
noncomputable def truncatedSvdPinv {r c : ℕ}
    (U : Matrix.unitaryGroup (Fin r) ℂ) (V : Matrix.unitaryGroup (Fin c) ℂ)
    (σ : Fin (min r c) → ℝ) (rtol : ℝ) : Matrix (Fin c) (Fin r) ℂ :=
  (V : Matrix (Fin c) (Fin c) ℂ) * svdSigmaPinv r c σ rtol * (U : Matrix (Fin r) (Fin r) ℂ)ᴴ

theorem truncatedSvdPinv_def {r c : ℕ}
    (U : Matrix.unitaryGroup (Fin r) ℂ) (V : Matrix.unitaryGroup (Fin c) ℂ)
    (σ : Fin (min r c) → ℝ) (rtol : ℝ) :
    truncatedSvdPinv U V σ rtol =
      (V : Matrix (Fin c) (Fin c) ℂ) * svdSigmaPinv r c σ rtol *
        (U : Matrix (Fin r) (Fin r) ℂ)ᴴ := by rfl

@[simp, grind =] theorem truncatedSvdPinv_apply {r c : ℕ}
    (U : Matrix.unitaryGroup (Fin r) ℂ) (V : Matrix.unitaryGroup (Fin c) ℂ)
    (σ : Fin (min r c) → ℝ) (rtol : ℝ) (j : Fin c) (i : Fin r) :
    truncatedSvdPinv U V σ rtol j i =
      ((V : Matrix (Fin c) (Fin c) ℂ) * svdSigmaPinv r c σ rtol *
        (U : Matrix (Fin r) (Fin r) ℂ)ᴴ) j i := by rfl

private lemma unitary_conjTranspose_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) :
    (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)

private lemma unitary_mul_conjTranspose_self {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) :
    (U : Matrix m m ℂ) * (U : Matrix m m ℂ)ᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.2)

private lemma svdDiagMatrix_mul_svdSigmaPinv_eq_diagonal (r c : ℕ)
    (σ : Fin (min r c) → ℝ) (rtol : ℝ) :
    svdDiagMatrix r c σ * svdSigmaPinv r c σ rtol =
      Matrix.diagonal fun i : Fin r ↦
        if hic : (i : ℕ) < c then
          let s := σ ⟨i, lt_min i.isLt hic⟩
          if s > (if h0 : 0 < min r c then rtol * σ ⟨0, h0⟩ else 0) then
            ((s * s⁻¹ : ℝ) : ℂ) else 0
        else 0 := by
  ext i k
  by_cases hik : i = k
  · subst hik
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
    by_cases hic : (i : ℕ) < c
    · simp only [hic, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨i, hic⟩]
      · have h1 := svdDiagMatrix_apply_eq r c σ (i := i) (j := ⟨i, hic⟩) rfl
        have h2 := svdSigmaPinv_apply_eq r c σ rtol (j := ⟨i, hic⟩) (i := i) rfl
        have h0 : 0 < min r c := by omega
        rw [h1, h2]
        simp only [h0, ↓reduceDIte]
        by_cases hgt : σ ⟨i, lt_min i.isLt hic⟩ > rtol * σ ⟨0, h0⟩
        · simp only [hgt, ↓reduceIte, Complex.ofReal_mul]
        · simp only [hgt, ↓reduceIte, mul_zero]
      · intro j _ hj
        have hij : (i : ℕ) ≠ j := fun heq ↦ hj (Fin.ext heq.symm)
        rw [svdDiagMatrix_apply_ne _ _ _ hij, zero_mul]
      · simp
    · simp only [hic, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hij : (i : ℕ) ≠ j := fun heq ↦ hic (heq ▸ j.isLt)
      rw [svdDiagMatrix_apply_ne _ _ _ hij, zero_mul]
  · rw [Matrix.mul_apply, Matrix.diagonal_apply_ne _ hik]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (i : ℕ) = j
    · have hjk : (j : ℕ) ≠ k := fun heq ↦ hik (Fin.ext (hij.trans heq))
      rw [svdSigmaPinv_apply_ne _ _ _ _ hjk, mul_zero]
    · rw [svdDiagMatrix_apply_ne _ _ _ hij, zero_mul]

private lemma svdSigmaPinv_mul_svdDiagMatrix_eq_diagonal (r c : ℕ)
    (σ : Fin (min r c) → ℝ) (rtol : ℝ) :
    svdSigmaPinv r c σ rtol * svdDiagMatrix r c σ =
      Matrix.diagonal fun j : Fin c ↦
        if hjr : (j : ℕ) < r then
          let s := σ ⟨j, lt_min hjr j.isLt⟩
          if s > (if h0 : 0 < min r c then rtol * σ ⟨0, h0⟩ else 0) then
            ((s⁻¹ * s : ℝ) : ℂ) else 0
        else 0 := by
  ext j k
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq]
    by_cases hjr : (j : ℕ) < r
    · simp only [hjr, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j, hjr⟩]
      · have h1 := svdSigmaPinv_apply_eq r c σ rtol (j := j) (i := ⟨j, hjr⟩) rfl
        have h2 := svdDiagMatrix_apply_eq r c σ (i := ⟨j, hjr⟩) (j := j) rfl
        have h0 : 0 < min r c := by omega
        rw [h1, h2]
        simp only [h0, ↓reduceDIte]
        by_cases hgt : σ ⟨j, lt_min hjr j.isLt⟩ > rtol * σ ⟨0, h0⟩
        · simp only [hgt, ↓reduceIte, Complex.ofReal_mul]
        · simp only [hgt, ↓reduceIte, zero_mul]
      · intro i _ hi
        have hji : (j : ℕ) ≠ i := fun heq ↦ hi (Fin.ext heq.symm)
        rw [svdSigmaPinv_apply_ne _ _ _ _ hji, zero_mul]
      · simp
    · simp only [hjr, ↓reduceDIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hji : (j : ℕ) ≠ i := fun heq ↦ hjr (heq ▸ i.isLt)
      rw [svdSigmaPinv_apply_ne _ _ _ _ hji, zero_mul]
  · rw [Matrix.mul_apply, Matrix.diagonal_apply_ne _ hjk]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hji : (j : ℕ) = i
    · have hik : (i : ℕ) ≠ k := fun heq ↦ hjk (Fin.ext (hji.trans heq))
      rw [svdDiagMatrix_apply_ne _ _ _ hik, mul_zero]
    · rw [svdSigmaPinv_apply_ne _ _ _ _ hji, zero_mul]

private lemma svdSigmaPinv_mul_svdDiagMatrix_mul_svdSigmaPinv (r c : ℕ)
    (σ : Fin (min r c) → ℝ) (rtol : ℝ) :
    svdSigmaPinv r c σ rtol * svdDiagMatrix r c σ * svdSigmaPinv r c σ rtol =
      svdSigmaPinv r c σ rtol := by
  rw [Matrix.mul_assoc, svdDiagMatrix_mul_svdSigmaPinv_eq_diagonal]
  ext j i
  rw [Matrix.mul_diagonal]
  by_cases hji : (j : ℕ) = i
  · rw [svdSigmaPinv_apply_eq _ _ _ _ hji]
    have hic : (i : ℕ) < c := hji ▸ j.isLt
    have h0 : 0 < min r c := by omega
    simp only [hic, h0, ↓reduceDIte]
    have hidx : (⟨(i : ℕ), lt_min i.isLt hic⟩ : Fin (min r c)) =
        ⟨(j : ℕ), lt_min (hji ▸ i.isLt) j.isLt⟩ := Fin.ext hji.symm
    rw [hidx]
    by_cases hgt : σ ⟨j, lt_min (hji ▸ i.isLt) j.isLt⟩ > rtol * σ ⟨0, h0⟩
    · simp only [hgt, ↓reduceIte]
      rw [← Complex.ofReal_mul]
      congr 1
      by_cases hs : σ ⟨j, lt_min (hji ▸ i.isLt) j.isLt⟩ = 0
      · simp [hs]
      · field_simp [hs]
    · simp only [hgt, ↓reduceIte, zero_mul]
  · rw [svdSigmaPinv_apply_ne _ _ _ _ hji, zero_mul]

private lemma isHermitian_svdDiagMatrix_mul_svdSigmaPinv (r c : ℕ)
    (σ : Fin (min r c) → ℝ) (rtol : ℝ) :
    (svdDiagMatrix r c σ * svdSigmaPinv r c σ rtol).IsHermitian := by
  rw [svdDiagMatrix_mul_svdSigmaPinv_eq_diagonal]
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  ext i
  by_cases hic : (i : ℕ) < c
  · simp only [Pi.star_apply, hic, ↓reduceDIte]
    split_ifs <;> simp
  · simp [hic]

private lemma isHermitian_svdSigmaPinv_mul_svdDiagMatrix (r c : ℕ)
    (σ : Fin (min r c) → ℝ) (rtol : ℝ) :
    (svdSigmaPinv r c σ rtol * svdDiagMatrix r c σ).IsHermitian := by
  rw [svdSigmaPinv_mul_svdDiagMatrix_eq_diagonal]
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  ext j
  by_cases hjr : (j : ℕ) < r
  · simp only [Pi.star_apply, hjr, ↓reduceDIte]
    split_ifs <;> simp
  · simp [hjr]

/-- **Penrose `{2}`-inverse identity** `G * M * G = G` for the thresholded SVD pseudoinverse
`G = truncatedSvdPinv U V σ rtol`. -/
theorem truncatedSvdPinv_outer_inverse {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℂ}
    {U : Matrix.unitaryGroup (Fin r) ℂ} {V : Matrix.unitaryGroup (Fin c) ℂ}
    {σ : Fin (min r c) → ℝ} (rtol : ℝ)
    (hM : M = (U : Matrix (Fin r) (Fin r) ℂ) * svdDiagMatrix r c σ *
      (V : Matrix (Fin c) (Fin c) ℂ)ᴴ) :
    let G := truncatedSvdPinv U V σ rtol
    G * M * G = G ∧ Matrix.IsOuterInverse M G := by
  intro G
  let Um : Matrix (Fin r) (Fin r) ℂ := U
  let Vm : Matrix (Fin c) (Fin c) ℂ := V
  have hGMG : G * M * G = G := by
    have hG : G = Vm * svdSigmaPinv r c σ rtol * Umᴴ := truncatedSvdPinv_def U V σ rtol
    have hM' : M = Um * svdDiagMatrix r c σ * Vmᴴ := hM
    calc G * M * G
        = (Vm * svdSigmaPinv r c σ rtol * Umᴴ) * (Um * svdDiagMatrix r c σ * Vmᴴ) *
            (Vm * svdSigmaPinv r c σ rtol * Umᴴ) := by rw [hG, hM']
      _ = Vm * svdSigmaPinv r c σ rtol * ((Umᴴ * Um) * svdDiagMatrix r c σ) *
            ((Vmᴴ * Vm) * (svdSigmaPinv r c σ rtol * Umᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Vm * (svdSigmaPinv r c σ rtol * svdDiagMatrix r c σ * svdSigmaPinv r c σ rtol) *
            Umᴴ := by
          rw [unitary_conjTranspose_mul_self U, unitary_conjTranspose_mul_self V,
            Matrix.one_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = Vm * svdSigmaPinv r c σ rtol * Umᴴ := by
          rw [svdSigmaPinv_mul_svdDiagMatrix_mul_svdSigmaPinv]
      _ = G := hG.symm
  exact ⟨hGMG, Matrix.isOuterInverse_iff.mpr hGMG⟩

/-- **Penrose `{3}`-property**: `(M * truncatedSvdPinv U V σ rtol).IsHermitian`. -/
theorem isHermitian_mul_truncatedSvdPinv {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℂ}
    {U : Matrix.unitaryGroup (Fin r) ℂ} {V : Matrix.unitaryGroup (Fin c) ℂ}
    {σ : Fin (min r c) → ℝ} (rtol : ℝ)
    (hM : M = (U : Matrix (Fin r) (Fin r) ℂ) * svdDiagMatrix r c σ *
      (V : Matrix (Fin c) (Fin c) ℂ)ᴴ) :
    (M * truncatedSvdPinv U V σ rtol).IsHermitian := by
  let Um : Matrix (Fin r) (Fin r) ℂ := U
  let Vm : Matrix (Fin c) (Fin c) ℂ := V
  have hMG : M * truncatedSvdPinv U V σ rtol =
      Um * (svdDiagMatrix r c σ * svdSigmaPinv r c σ rtol) * Umᴴ := by
    rw [hM, truncatedSvdPinv_def]
    calc (Um * svdDiagMatrix r c σ * Vmᴴ) * (Vm * svdSigmaPinv r c σ rtol * Umᴴ)
        = Um * (svdDiagMatrix r c σ * ((Vmᴴ * Vm) * svdSigmaPinv r c σ rtol)) * Umᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Um * (svdDiagMatrix r c σ * svdSigmaPinv r c σ rtol) * Umᴴ := by
          rw [unitary_conjTranspose_mul_self V, Matrix.one_mul]
  rw [hMG]
  exact Matrix.isHermitian_mul_mul_conjTranspose _
    (isHermitian_svdDiagMatrix_mul_svdSigmaPinv r c σ rtol)

/-- **Penrose `{4}`-property**: `(truncatedSvdPinv U V σ rtol * M).IsHermitian`. -/
theorem isHermitian_truncatedSvdPinv_mul {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℂ}
    {U : Matrix.unitaryGroup (Fin r) ℂ} {V : Matrix.unitaryGroup (Fin c) ℂ}
    {σ : Fin (min r c) → ℝ} (rtol : ℝ)
    (hM : M = (U : Matrix (Fin r) (Fin r) ℂ) * svdDiagMatrix r c σ *
      (V : Matrix (Fin c) (Fin c) ℂ)ᴴ) :
    (truncatedSvdPinv U V σ rtol * M).IsHermitian := by
  let Um : Matrix (Fin r) (Fin r) ℂ := U
  let Vm : Matrix (Fin c) (Fin c) ℂ := V
  have hGM : truncatedSvdPinv U V σ rtol * M =
      Vm * (svdSigmaPinv r c σ rtol * svdDiagMatrix r c σ) * Vmᴴ := by
    rw [hM, truncatedSvdPinv_def]
    calc (Vm * svdSigmaPinv r c σ rtol * Umᴴ) * (Um * svdDiagMatrix r c σ * Vmᴴ)
        = Vm * (svdSigmaPinv r c σ rtol * ((Umᴴ * Um) * svdDiagMatrix r c σ)) * Vmᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Vm * (svdSigmaPinv r c σ rtol * svdDiagMatrix r c σ) * Vmᴴ := by
          rw [unitary_conjTranspose_mul_self U, Matrix.one_mul]
  rw [hGM]
  exact Matrix.isHermitian_mul_mul_conjTranspose _
    (isHermitian_svdSigmaPinv_mul_svdDiagMatrix r c σ rtol)

/-- When `c ≤ r`, `0 < c`, `0 ≤ rtol`, and every singular value lies strictly above `rtol * σ₀`,
the thresholded SVD pseudoinverse is an exact left inverse `truncatedSvdPinv U V σ rtol * M = 1`. -/
theorem truncatedSvdPinv_mul_eq_one {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℂ}
    {U : Matrix.unitaryGroup (Fin r) ℂ} {V : Matrix.unitaryGroup (Fin c) ℂ}
    {σ : Fin (min r c) → ℝ} {rtol : ℝ} (hcr : c ≤ r) (hc : 0 < c)
    (hM : M = (U : Matrix (Fin r) (Fin r) ℂ) * svdDiagMatrix r c σ *
      (V : Matrix (Fin c) (Fin c) ℂ)ᴴ)
    (hσ0 : 0 ≤ σ ⟨0, lt_min (Nat.lt_of_lt_of_le hc hcr) hc⟩) (hrtol : 0 ≤ rtol)
    (htol : ∀ i : Fin c,
      rtol * σ ⟨0, lt_min (Nat.lt_of_lt_of_le hc hcr) hc⟩ <
        σ ⟨i, lt_min (Nat.lt_of_lt_of_le i.isLt hcr) i.isLt⟩) :
    truncatedSvdPinv U V σ rtol * M = 1 := by
  let Um : Matrix (Fin r) (Fin r) ℂ := U
  let Vm : Matrix (Fin c) (Fin c) ℂ := V
  have hmin : 0 < min r c := lt_min (Nat.lt_of_lt_of_le hc hcr) hc
  have hSigmaMul : svdSigmaPinv r c σ rtol * svdDiagMatrix r c σ = 1 := by
    rw [svdSigmaPinv_mul_svdDiagMatrix_eq_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext j
    have hjr : (j : ℕ) < r := Nat.lt_of_lt_of_le j.isLt hcr
    have hgt := htol j
    have hpos : 0 < σ ⟨j, lt_min hjr j.isLt⟩ :=
      lt_of_le_of_lt (mul_nonneg hrtol hσ0) hgt
    simp only [hjr, ↓reduceDIte, hmin, ↓reduceDIte, hgt, ↓reduceIte]
    norm_cast
    exact inv_mul_cancel₀ hpos.ne'
  have hM' : M = Um * svdDiagMatrix r c σ * Vmᴴ := hM
  have hG : truncatedSvdPinv U V σ rtol = Vm * svdSigmaPinv r c σ rtol * Umᴴ :=
    truncatedSvdPinv_def U V σ rtol
  calc truncatedSvdPinv U V σ rtol * M
      = (Vm * svdSigmaPinv r c σ rtol * Umᴴ) * (Um * svdDiagMatrix r c σ * Vmᴴ) := by
        rw [hM', hG]
    _ = Vm * (svdSigmaPinv r c σ rtol * ((Umᴴ * Um) * svdDiagMatrix r c σ)) * Vmᴴ := by
        simp only [Matrix.mul_assoc]
    _ = Vm * (svdSigmaPinv r c σ rtol * svdDiagMatrix r c σ) * Vmᴴ := by
        rw [unitary_conjTranspose_mul_self U, Matrix.one_mul]
    _ = Vm * Vmᴴ := by rw [hSigmaMul, Matrix.mul_one]
    _ = 1 := unitary_mul_conjTranspose_self V

/-- Under the hypotheses of `truncatedSvdPinv_mul_eq_one`, `truncatedSvdPinv U V σ rtol` is the
exact Moore–Penrose pseudoinverse of `M`. -/
theorem truncatedSvdPinv_isMoorePenroseInverse {r c : ℕ} {M : Matrix (Fin r) (Fin c) ℂ}
    {U : Matrix.unitaryGroup (Fin r) ℂ} {V : Matrix.unitaryGroup (Fin c) ℂ}
    {σ : Fin (min r c) → ℝ} {rtol : ℝ} (hcr : c ≤ r) (hc : 0 < c)
    (hM : M = (U : Matrix (Fin r) (Fin r) ℂ) * svdDiagMatrix r c σ *
      (V : Matrix (Fin c) (Fin c) ℂ)ᴴ)
    (hσ0 : 0 ≤ σ ⟨0, lt_min (Nat.lt_of_lt_of_le hc hcr) hc⟩) (hrtol : 0 ≤ rtol)
    (htol : ∀ i : Fin c,
      rtol * σ ⟨0, lt_min (Nat.lt_of_lt_of_le hc hcr) hc⟩ <
        σ ⟨i, lt_min (Nat.lt_of_lt_of_le i.isLt hcr) i.isLt⟩) :
    Matrix.IsMoorePenroseInverse M (truncatedSvdPinv U V σ rtol) := by
  rw [Matrix.isMoorePenroseInverse_iff]
  have hGM := truncatedSvdPinv_mul_eq_one hcr hc hM hσ0 hrtol htol
  have hMGM : M * truncatedSvdPinv U V σ rtol * M = M := by
    rw [Matrix.mul_assoc, hGM, Matrix.mul_one]
  exact ⟨hMGM, (truncatedSvdPinv_outer_inverse rtol hM).1,
    isHermitian_mul_truncatedSvdPinv rtol hM, isHermitian_truncatedSvdPinv_mul rtol hM⟩

/-- For any full-column-rank `r × c` complex matrix (`c ≤ r`, `0 < c`, `M.rank = c`) with SVD
`M = U * svdDiagMatrix r c σ * Vᴴ` where `σ` are the singular values of `M.toEuclideanLin`,
there exists a positive relative tolerance `rtol > 0` for which `truncatedSvdPinv U V σ rtol` is
an exact left inverse and Moore–Penrose inverse of `M`. -/
theorem exists_rtol_truncatedSvdPinv_isMoorePenroseInverse {r c : ℕ}
    {M : Matrix (Fin r) (Fin c) ℂ} {U : Matrix.unitaryGroup (Fin r) ℂ}
    {V : Matrix.unitaryGroup (Fin c) ℂ} {σ : Fin (min r c) → ℝ}
    (hcr : c ≤ r) (hc : 0 < c) (hrank : M.rank = c)
    (hM : M = (U : Matrix (Fin r) (Fin r) ℂ) * svdDiagMatrix r c σ *
      (V : Matrix (Fin c) (Fin c) ℂ)ᴴ)
    (hσ : ∀ i : Fin (min r c), σ i = (Matrix.toEuclideanLin M).singularValues i) :
    ∃ rtol : ℝ, 0 < rtol ∧
      truncatedSvdPinv U V σ rtol * M = 1 ∧
      Matrix.IsMoorePenroseInverse M (truncatedSvdPinv U V σ rtol) := by
  have hmin : 0 < min r c := lt_min (Nat.lt_of_lt_of_le hc hcr) hc
  have hrange : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin M)) = c := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin M, hrank]
  have hpos : ∀ i : Fin c,
      0 < σ ⟨i, lt_min (Nat.lt_of_lt_of_le i.isLt hcr) i.isLt⟩ := by
    intro i
    rw [hσ, LinearMap.singularValues_pos_iff_lt_finrank_range, hrange]
    exact i.isLt
  have hanti : Antitone fun i : Fin c ↦
      σ ⟨i, lt_min (Nat.lt_of_lt_of_le i.isLt hcr) i.isLt⟩ := by
    intro i j hij
    simpa only [hσ] using LinearMap.singularValues_antitone (Matrix.toEuclideanLin M) hij
  let s0 := σ ⟨0, hmin⟩
  let sLast := σ ⟨c - 1, lt_min (Nat.lt_of_lt_of_le (Nat.sub_lt hc zero_lt_one) hcr)
    (Nat.sub_lt hc zero_lt_one)⟩
  have hs0 : 0 < s0 := hpos ⟨0, hc⟩
  have hsLast : 0 < sLast := hpos ⟨c - 1, Nat.sub_lt hc zero_lt_one⟩
  let rtol : ℝ := sLast / (2 * s0)
  have hrtol_pos : 0 < rtol := div_pos hsLast (by positivity)
  have htol : ∀ i : Fin c,
      rtol * σ ⟨0, hmin⟩ < σ ⟨i, lt_min (Nat.lt_of_lt_of_le i.isLt hcr) i.isLt⟩ := by
    intro i
    have hi_le : i ≤ ⟨c - 1, Nat.sub_lt hc zero_lt_one⟩ := by
      change (i : ℕ) ≤ c - 1
      omega
    have hsi : sLast ≤ σ ⟨i, lt_min (Nat.lt_of_lt_of_le i.isLt hcr) i.isLt⟩ := hanti hi_le
    have hmul : rtol * s0 = sLast / 2 := by
      simp only [rtol]
      field_simp [hs0.ne']
    rw [show σ ⟨0, hmin⟩ = s0 from rfl, hmul]
    linarith
  exact ⟨rtol, hrtol_pos,
    truncatedSvdPinv_mul_eq_one hcr hc hM hs0.le hrtol_pos.le htol,
    truncatedSvdPinv_isMoorePenroseInverse hcr hc hM hs0.le hrtol_pos.le htol⟩

end ComplexSvd

/-! ### 4. Delay rank characterization and Schur complement (Proposition 7) -/

section DelayRankAndSchur

/-- **Rank collapse when propagators reduce to identity** (Section 4.5): if
`backwardUnitaryProd A t (j.val * k) = 1` for every `j : Fin (l + 1)`, then
`(delaySysMatrix R A l k t).rank = R.rank`. -/
theorem delaySysMatrix_rank_eq_of_eq_one {nIdx mIdx : Type*}
    [Fintype nIdx] [DecidableEq nIdx] [Finite mIdx]
    (R : Matrix mIdx nIdx ℂ) (A : ℕ → Matrix nIdx nIdx ℂ) (l k t : ℕ)
    (hId : ∀ j : Fin (l + 1), backwardUnitaryProd A t (j.val * k) = 1) :
    (delaySysMatrix R A l k t).rank = R.rank := by
  have := Fintype.ofFinite mIdx
  have hrange : Set.range (delaySysMatrix R A l k t).row = Set.range R.row := by
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨⟨j, i⟩, rfl⟩
      refine ⟨i, funext fun col ↦ ?_⟩
      simp [delaySysMatrix_apply, hId j]
    · rintro ⟨i, rfl⟩
      refine ⟨(0, i), funext fun col ↦ ?_⟩
      simp [delaySysMatrix_apply]
  rw [Matrix.rank_eq_finrank_span_row, hrange, ← Matrix.rank_eq_finrank_span_row]

/-- Column-subset submatrix `Z^G` selecting columns in `G : Finset cIdx`. -/
def colSubsetMatrix {rIdx cIdx : Type*} (M : Matrix rIdx cIdx ℂ) (G : Finset cIdx) :
    Matrix rIdx G ℂ :=
  M.submatrix id Subtype.val

theorem colSubsetMatrix_def {rIdx cIdx : Type*} (M : Matrix rIdx cIdx ℂ) (G : Finset cIdx) :
    colSubsetMatrix M G = M.submatrix id Subtype.val := by rfl

@[simp, grind =] theorem colSubsetMatrix_apply {rIdx cIdx : Type*} (M : Matrix rIdx cIdx ℂ)
    (G : Finset cIdx) (i : rIdx) (j : G) :
    colSubsetMatrix M G i j = M i j.1 := by rfl

/-- Complementary column submatrix `Z^{-G}` selecting columns outside `G : Finset cIdx`. -/
def colComplMatrix {rIdx cIdx : Type*} (M : Matrix rIdx cIdx ℂ) (G : Finset cIdx) :
    Matrix rIdx {c : cIdx // c ∉ G} ℂ :=
  M.submatrix id Subtype.val

theorem colComplMatrix_def {rIdx cIdx : Type*} (M : Matrix rIdx cIdx ℂ) (G : Finset cIdx) :
    colComplMatrix M G = M.submatrix id Subtype.val := by rfl

@[simp, grind =] theorem colComplMatrix_apply {rIdx cIdx : Type*} (M : Matrix rIdx cIdx ℂ)
    (G : Finset cIdx) (i : rIdx) (j : {c : cIdx // c ∉ G}) :
    colComplMatrix M G i j = M i j.1 := by rfl

/-- Schur complement `D1^{-G} - D1^G * (Btilde^G)⁺ * Btilde^{-G}` of the column block `Btilde^G`
in the stacked two-block matrix `[Btilde; D1]`. When `Btilde^G` is square and nonsingular,
`(colSubsetMatrix Btilde G).pinv` equals its inverse. -/
noncomputable def schurComplementOfColSubset {rIdx cIdx : Type*} [Fintype rIdx]
    (Btilde D1 : Matrix rIdx cIdx ℂ) (G : Finset cIdx) :
    Matrix rIdx {c : cIdx // c ∉ G} ℂ :=
  colComplMatrix D1 G -
    colSubsetMatrix D1 G * (colSubsetMatrix Btilde G).pinv * colComplMatrix Btilde G

theorem schurComplementOfColSubset_def {rIdx cIdx : Type*} [Fintype rIdx]
    (Btilde D1 : Matrix rIdx cIdx ℂ) (G : Finset cIdx) :
    schurComplementOfColSubset Btilde D1 G =
      colComplMatrix D1 G -
        colSubsetMatrix D1 G * (colSubsetMatrix Btilde G).pinv * colComplMatrix Btilde G := by rfl

@[simp, grind =] theorem schurComplementOfColSubset_apply {rIdx cIdx : Type*} [Fintype rIdx]
    (Btilde D1 : Matrix rIdx cIdx ℂ) (G : Finset cIdx)
    (i : rIdx) (j : {c : cIdx // c ∉ G}) :
    schurComplementOfColSubset Btilde D1 G i j =
      (colComplMatrix D1 G -
        colSubsetMatrix D1 G * (colSubsetMatrix Btilde G).pinv * colComplMatrix Btilde G) i j := by
  rfl

private lemma mul_pinv_eq_one_of_rank_eq_card_rows {rIdx cIdx : Type*}
    [Fintype rIdx] [DecidableEq rIdx] [Fintype cIdx]
    {M : Matrix rIdx cIdx ℂ} (hrank : M.rank = Fintype.card rIdx) :
    M * M.pinv = 1 := by
  have hInj : Function.Injective M.vecMul := (Matrix.rank_eq_card_iff_vecMul_injective M).mp hrank
  have hGram : IsUnit (M * Mᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card M).mpr hrank)
  rw [Matrix.pinv_eq_of_vecMul_injective hInj, ← Matrix.mul_assoc,
    (M * Mᴴ).mul_nonsing_inv hGram]

private lemma of_sum_elim_eq_fromRows {rIdx cIdx : Type*} (Btilde D1 : Matrix rIdx cIdx ℂ) :
    Matrix.of (Sum.elim Btilde D1) = Matrix.fromRows Btilde D1 := by
  ext row col
  rcases row with i | i <;> rfl

/-- Column-reordering equivalence between the stacked matrix `Matrix.of (Sum.elim Btilde D1)` and
the `2 × 2` partitioned block matrix `M̂` of Proposition 7. -/
theorem rank_fromBlocks_colSubset_colCompl {rIdx cIdx : Type*}
    [Finite rIdx] [Fintype cIdx] [DecidableEq cIdx]
    (Btilde D1 : Matrix rIdx cIdx ℂ) (G : Finset cIdx) :
    (Matrix.fromBlocks (colSubsetMatrix Btilde G) (colComplMatrix Btilde G)
        (colSubsetMatrix D1 G) (colComplMatrix D1 G)).rank =
      (Matrix.of (Sum.elim Btilde D1)).rank := by
  have := Fintype.ofFinite rIdx
  let eCol : G ⊕ {c : cIdx // c ∉ G} ≃ cIdx :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun c ↦ if hc : c ∈ G then Sum.inl ⟨c, hc⟩ else Sum.inr ⟨c, hc⟩
      left_inv := fun x ↦ by rcases x with ⟨c, hc⟩ | ⟨c, hc⟩ <;> simp [hc]
      right_inv := fun c ↦ by by_cases hc : c ∈ G <;> simp [hc] }
  rw [of_sum_elim_eq_fromRows]
  have hsub : (Matrix.fromRows Btilde D1).submatrix (Equiv.refl (rIdx ⊕ rIdx)) eCol =
      Matrix.fromBlocks (colSubsetMatrix Btilde G) (colComplMatrix Btilde G)
        (colSubsetMatrix D1 G) (colComplMatrix D1 G) := by
    ext row col
    rcases row with i | i <;> rcases col with ⟨c, hc⟩ | ⟨c, hc⟩ <;> simp [eCol]
  rw [← hsub, Matrix.rank_submatrix]

/-- **Proposition 7 (`Schur`, general index form)**: if `(colSubsetMatrix Btilde G).rank =
Fintype.card rIdx` and `(schurComplementOfColSubset Btilde D1 G).rank = Fintype.card rIdx` (in
particular when `G : Finset cIdx` selects `Fintype.card rIdx` linearly independent columns of
`Btilde`), then the stacked matrix `Matrix.of (Sum.elim Btilde D1)` has full row rank
`2 * Fintype.card rIdx`. -/
theorem rank_stacked_two_eq_of_schur {rIdx cIdx : Type*}
    [Fintype rIdx] [Fintype cIdx] [DecidableEq cIdx]
    {Btilde D1 : Matrix rIdx cIdx ℂ} {G : Finset cIdx}
    (hBG : (colSubsetMatrix Btilde G).rank = Fintype.card rIdx)
    (hSchur : (schurComplementOfColSubset Btilde D1 G).rank = Fintype.card rIdx) :
    (Matrix.of (Sum.elim Btilde D1)).rank = 2 * Fintype.card rIdx := by
  classical
  rw [of_sum_elim_eq_fromRows]
  have hcard : 2 * Fintype.card rIdx = Fintype.card (rIdx ⊕ rIdx) := by
    rw [Fintype.card_sum, two_mul]
  rw [hcard, Matrix.rank_eq_card_iff_vecMul_injective]
  intro u v huv
  dsimp only at huv
  have hzero : (u - v) ᵥ* Matrix.fromRows Btilde D1 = 0 := by
    rw [Matrix.sub_vecMul, huv, sub_self]
  let x : rIdx → ℂ := fun i ↦ (u - v) (Sum.inl i)
  let y : rIdx → ℂ := fun i ↦ (u - v) (Sum.inr i)
  have hxy : x ᵥ* Btilde + y ᵥ* D1 = 0 := by
    ext c
    have hc := congrFun hzero c
    simpa only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Pi.add_apply, Pi.zero_apply, x, y] using hc
  have hG : x ᵥ* colSubsetMatrix Btilde G + y ᵥ* colSubsetMatrix D1 G = 0 := by
    ext ⟨c, hc⟩
    exact congrFun hxy c
  have hBG_right : colSubsetMatrix Btilde G * (colSubsetMatrix Btilde G).pinv = 1 :=
    mul_pinv_eq_one_of_rank_eq_card_rows hBG
  have hx : x = -(y ᵥ* (colSubsetMatrix D1 G * (colSubsetMatrix Btilde G).pinv)) := by
    have hmul : x ᵥ* colSubsetMatrix Btilde G = -(y ᵥ* colSubsetMatrix D1 G) :=
      eq_neg_of_add_eq_zero_left hG
    calc x = x ᵥ* (1 : Matrix rIdx rIdx ℂ) := (Matrix.vecMul_one x).symm
      _ = x ᵥ* (colSubsetMatrix Btilde G * (colSubsetMatrix Btilde G).pinv) := by rw [hBG_right]
      _ = (x ᵥ* colSubsetMatrix Btilde G) ᵥ* (colSubsetMatrix Btilde G).pinv := by
            rw [Matrix.vecMul_vecMul]
      _ = (-(y ᵥ* colSubsetMatrix D1 G)) ᵥ* (colSubsetMatrix Btilde G).pinv := by rw [hmul]
      _ = -(y ᵥ* (colSubsetMatrix D1 G * (colSubsetMatrix Btilde G).pinv)) := by
            rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul]
  have hnotG : x ᵥ* colComplMatrix Btilde G + y ᵥ* colComplMatrix D1 G = 0 := by
    ext ⟨c, hc⟩
    exact congrFun hxy c
  have hy_schur : y ᵥ* schurComplementOfColSubset Btilde D1 G = 0 := by
    calc y ᵥ* schurComplementOfColSubset Btilde D1 G
        = y ᵥ* colComplMatrix D1 G -
            (y ᵥ* (colSubsetMatrix D1 G * (colSubsetMatrix Btilde G).pinv)) ᵥ*
              colComplMatrix Btilde G := by
          rw [schurComplementOfColSubset_def, Matrix.vecMul_sub, Matrix.vecMul_vecMul]
      _ = y ᵥ* colComplMatrix D1 G - (-x) ᵥ* colComplMatrix Btilde G := by
          rw [← neg_eq_iff_eq_neg.mpr hx]
      _ = x ᵥ* colComplMatrix Btilde G + y ᵥ* colComplMatrix D1 G := by
          rw [Matrix.neg_vecMul, sub_neg_eq_add, add_comm]
      _ = 0 := hnotG
  have hInjSchur : Function.Injective (schurComplementOfColSubset Btilde D1 G).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective _).mp hSchur
  have hy0 : y = 0 := hInjSchur (by simpa only [Matrix.zero_vecMul] using hy_schur)
  have hx0 : x = 0 := by simp [hx, hy0]
  have huv0 : u - v = 0 := by
    ext idx
    rcases idx with i | i
    · exact congrFun hx0 i
    · exact congrFun hy0 i
  exact sub_eq_zero.mp huv0

/-- Specialization of `rank_stacked_two_eq_of_schur` to `delaySysMatrix Btilde A 1 k t`. -/
theorem rank_delaySysMatrix_one_eq_of_schur {rIdx cIdx : Type*}
    [Fintype rIdx] [Fintype cIdx] [DecidableEq cIdx]
    {Btilde : Matrix rIdx cIdx ℂ} {A : ℕ → Matrix cIdx cIdx ℂ} {k t : ℕ}
    {G : Finset cIdx}
    (hBG : (colSubsetMatrix Btilde G).rank = Fintype.card rIdx)
    (hSchur : (schurComplementOfColSubset Btilde (Btilde * backwardUnitaryProd A t k) G).rank =
      Fintype.card rIdx) :
    (delaySysMatrix Btilde A 1 k t).rank = 2 * Fintype.card rIdx := by
  let D1 := Btilde * backwardUnitaryProd A t k
  let eRow : Fin (1 + 1) × rIdx ≃ rIdx ⊕ rIdx :=
    { toFun := fun ⟨j, i⟩ ↦ if j = 0 then Sum.inl i else Sum.inr i
      invFun := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i))
      left_inv := fun ⟨j, i⟩ ↦ by fin_cases j <;> simp
      right_inv := fun idx ↦ by rcases idx with i | i <;> simp }
  have hsub : (Matrix.fromRows Btilde D1).submatrix eRow (Equiv.refl cIdx) =
      delaySysMatrix Btilde A 1 k t := by
    ext ⟨j, i⟩ col
    fin_cases j
    · simp [eRow, delaySysMatrix_apply]
    · simp [eRow, delaySysMatrix_apply, D1]
  rw [← hsub, Matrix.rank_submatrix, ← of_sum_elim_eq_fromRows]
  exact rank_stacked_two_eq_of_schur hBG hSchur

/-- **Proposition 7 (`Schur`, `K^2 × N_C^2` form)**: for `Btilde, D1 : Matrix (Fin (K * K))
(Fin (N_C * N_C)) ℂ`, if `(colSubsetMatrix Btilde G).rank = K * K` and
`(schurComplementOfColSubset Btilde D1 G).rank = K * K`, then
`(Matrix.of (Sum.elim Btilde D1)).rank = 2 * (K * K)`. -/
theorem rank_stacked_two_eq_two_mul_sq_of_schur {K N_C : ℕ}
    {Btilde D1 : Matrix (Fin (K * K)) (Fin (N_C * N_C)) ℂ}
    {G : Finset (Fin (N_C * N_C))}
    (hBG : (colSubsetMatrix Btilde G).rank = K * K)
    (hSchur : (schurComplementOfColSubset Btilde D1 G).rank = K * K) :
    (Matrix.of (Sum.elim Btilde D1)).rank = 2 * (K * K) := by
  simpa only [Fintype.card_fin] using
    rank_stacked_two_eq_of_schur (Btilde := Btilde) (D1 := D1) (G := G)
      (by simpa only [Fintype.card_fin] using hBG)
      (by simpa only [Fintype.card_fin] using hSchur)

/-- Specialization of Proposition 7 (`Schur`) to `delaySysMatrix Btilde A 1 k t` of row block
dimension `K * K`. -/
theorem rank_delaySysMatrix_one_eq_two_mul_sq_of_schur {K N_C : ℕ}
    {Btilde : Matrix (Fin (K * K)) (Fin (N_C * N_C)) ℂ}
    {A : ℕ → Matrix (Fin (N_C * N_C)) (Fin (N_C * N_C)) ℂ} {k t : ℕ}
    {G : Finset (Fin (N_C * N_C))}
    (hBG : (colSubsetMatrix Btilde G).rank = K * K)
    (hSchur : (schurComplementOfColSubset Btilde (Btilde * backwardUnitaryProd A t k) G).rank =
      K * K) :
    (delaySysMatrix Btilde A 1 k t).rank = 2 * (K * K) := by
  simpa only [Fintype.card_fin] using
    rank_delaySysMatrix_one_eq_of_schur (Btilde := Btilde) (A := A) (k := k) (t := t) (G := G)
      (by simpa only [Fintype.card_fin] using hBG)
      (by simpa only [Fintype.card_fin] using hSchur)

end DelayRankAndSchur

end Papers.arxiv_2403_15596
