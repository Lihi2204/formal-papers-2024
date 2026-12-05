module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Zi-Han Chen, Chao-Yang Lu,
   Jian-Wei Pan, Ming-Cheng Chen, "A polynomial-time dissipation-based quantum algorithm for
   solving the ground states of a class of classically hard Hamiltonians", arXiv:2401.13946,
   https://arxiv.org/abs/2401.13946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dissipation-Based Ground-State Solving (`arXiv:2401.13946`)

This module defines the fundamental mathematical objects from Section II of
Shang–Chen–Lu–Pan–Chen (`arXiv:2401.13946`):

- Row-major matrix vectorization `vecRow` and the normalized density-matrix pure state `dmState`
  (`Eq. (2)` and `Eq. (4)`), reusing `Cslib.Quantum.IsDensityMatrix` and `Cslib.Quantum.bell`.
- The Lindblad master equation generator `Lindbladian` (`Eq. (1)`), its vectorized Liouvillian
  matrix `Lindbladian.liouvillian` (`Eq. (3)`), and the associated Hermitian ground-state
  Hamiltonian `Lindbladian.groundHamiltonian` ($L^\dagger L$).
- The substitute operator `substituteOp` (`Eq. (6)`) and swap operator `swapMatrix`, together with
  the factorization `substituteOp (M ⊗ₖ N) = swapMatrix * (Nᵀ ⊗ₖ M)`.

## Main definitions

* `Papers.arxiv_2401_13946.vecRow`, `Papers.arxiv_2401_13946.unvecRow`: row-major vectorization
  between `Matrix ι ι ℂ` and `EuclideanSpace ℂ (ι × ι)`.
* `Papers.arxiv_2401_13946.purity`, `Papers.arxiv_2401_13946.dmState`: purity `Tr(ρ²)` and the
  normalized vectorized state `|ρ⟩ = vecRow ρ / ‖vecRow ρ‖`.
* `Papers.arxiv_2401_13946.Lindbladian`: finite-dimensional Lindblad master equation data
  `(H, {F_k}, {λ_k})` with `H` Hermitian and `λ_k ≥ 0`.
* `Papers.arxiv_2401_13946.Lindbladian.apply`, `Lindbladian.liouvillian`,
  `Lindbladian.groundHamiltonian`: superoperator `ℒ[ρ]`, vectorized matrix `L`, and `Lᴴ L`.
* `Papers.arxiv_2401_13946.substituteOp`, `Papers.arxiv_2401_13946.swapMatrix`: substitute
  operator `B_{(i,l),(j,k)} = A_{(i,j),(k,l)}` and bipartite swap matrix.

## Main results

* `Papers.arxiv_2401_13946.dmState_maxMixed_bool`: the maximally mixed 1-qubit density matrix
  maps to the 2-qubit Bell state `Cslib.Quantum.bell` (Sec. II.B).
* `Papers.arxiv_2401_13946.inv_card_le_purity`, `Papers.arxiv_2401_13946.purity_le_one`:
  `1 / |ι| ≤ Tr(ρ²) ≤ 1` for every density matrix `ρ`.
* `Papers.arxiv_2401_13946.Lindbladian.liouvillian_mulVec_vecRow`: equivalence between the
  superoperator LME (`Eq. (1)`) and the vectorized form (`Eq. (2)`–`(3)`).
* `Papers.arxiv_2401_13946.Lindbladian.trace_apply`, `Lindbladian.apply_conjTranspose`: trace
  annihilation and Hermiticity preservation of the Lindblad superoperator.
* `Papers.arxiv_2401_13946.substituteOp_kronecker`:
  `substituteOp (M ⊗ₖ N) = swapMatrix * (Nᵀ ⊗ₖ M)`.
-/

public section

namespace Papers.arxiv_2401_13946

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder Matrix.Norms.Frobenius

variable {ι κ : Type*}

/-! ### Row-major vectorization and normalized DM-states -/

/-- Row-major vectorization `ρ ↦ ∑_{i,j} ρ_{ij} |i⟩|j⟩` (`Eq. (2)` of `arXiv:2401.13946`). -/
noncomputable def vecRow (ρ : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p : ι × ι ↦ ρ p.1 p.2

/-- Inverse of `vecRow`: reshapes a vector on `ι × ι` into an `ι × ι` matrix. -/
def unvecRow (v : EuclideanSpace ℂ (ι × ι)) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ v.ofLp (i, j)

/-- Coordinate formula for `vecRow`. -/
theorem vecRow_apply (ρ : Matrix ι ι ℂ) (p : ι × ι) :
    (vecRow ρ).ofLp p = ρ p.1 p.2 := by rfl

/-- Coordinate formula for `unvecRow`. -/
theorem unvecRow_apply (v : EuclideanSpace ℂ (ι × ι)) (i j : ι) :
    unvecRow v i j = v.ofLp (i, j) := by rfl

@[simp] theorem unvecRow_vecRow (ρ : Matrix ι ι ℂ) : unvecRow (vecRow ρ) = ρ := by
  ext i j
  rfl

@[simp] theorem vecRow_unvecRow (v : EuclideanSpace ℂ (ι × ι)) : vecRow (unvecRow v) = v := by
  ext ⟨i, j⟩
  rfl

@[simp] theorem vecRow_zero : vecRow (0 : Matrix ι ι ℂ) = 0 := by
  ext ⟨i, j⟩
  rfl

@[simp] theorem vecRow_add (A B : Matrix ι ι ℂ) : vecRow (A + B) = vecRow A + vecRow B := by
  ext ⟨i, j⟩
  rfl

@[simp] theorem vecRow_sub (A B : Matrix ι ι ℂ) : vecRow (A - B) = vecRow A - vecRow B := by
  ext ⟨i, j⟩
  rfl

@[simp] theorem vecRow_neg (A : Matrix ι ι ℂ) : vecRow (-A) = -vecRow A := by
  ext ⟨i, j⟩
  rfl

@[simp] theorem vecRow_smul (c : ℂ) (A : Matrix ι ι ℂ) : vecRow (c • A) = c • vecRow A := by
  ext ⟨i, j⟩
  rfl

@[simp] theorem vecRow_sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) :
    vecRow (∑ a ∈ s, f a) = ∑ a ∈ s, vecRow (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `vecRow` as a `ℂ`-linear equivalence `Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι)`. -/
noncomputable def vecRowLinearEquiv (ι : Type*) :
    Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun := vecRow
  invFun := unvecRow
  left_inv := unvecRow_vecRow
  right_inv := vecRow_unvecRow
  map_add' := vecRow_add
  map_smul' := vecRow_smul

/-- `vecRow` is injective. -/
theorem vecRow_injective : Function.Injective (vecRow (ι := ι)) :=
  (vecRowLinearEquiv ι).injective

@[simp] theorem vecRow_eq_zero_iff (ρ : Matrix ι ι ℂ) : vecRow ρ = 0 ↔ ρ = 0 :=
  (vecRowLinearEquiv ι).map_eq_zero_iff

/-- Inner product of vectorized matrices equals the Hilbert–Schmidt inner product `Tr(Aᴴ B)`. -/
theorem inner_vecRow [Fintype ι] (A B : Matrix ι ι ℂ) :
    inner ℂ (vecRow A) (vecRow B) = (Aᴴ * B).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [vecRow_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [Finset.sum_comm]

/-- Squared Euclidean norm of `vecRow ρ` equals `Tr(ρᴴ ρ)` (cast to `ℂ`). -/
theorem norm_vecRow_sq_coe [Fintype ι] (ρ : Matrix ι ι ℂ) :
    ((‖vecRow ρ‖ ^ 2 : ℝ) : ℂ) = (ρᴴ * ρ).trace := by
  rw [← inner_vecRow, inner_self_eq_norm_sq_to_K]
  simp

/-- Squared Euclidean norm of `vecRow ρ` equals `(Tr(ρᴴ ρ)).re`. -/
theorem norm_vecRow_sq [Fintype ι] (ρ : Matrix ι ι ℂ) :
    ‖vecRow ρ‖ ^ 2 = (ρᴴ * ρ).trace.re := by
  have h := congrArg Complex.re (norm_vecRow_sq_coe ρ)
  simpa only [Complex.ofReal_re] using h

/-- Euclidean norm of `vecRow ρ` equals the Frobenius norm `‖ρ‖` (`C_ρ = ‖ρ‖_F`). -/
theorem norm_vecRow_eq_frobenius [Fintype ι] (ρ : Matrix ι ι ℂ) :
    ‖vecRow ρ‖ = ‖ρ‖ := by
  rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Fintype.sum_prod_type, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [vecRow_apply]

/-- Purity `Tr(ρ²)` (real part) of a matrix `ρ`. -/
def purity [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  (ρ * ρ).trace.re

/-- Unfolding identity for `purity`. -/
theorem purity_eq_trace_sq_re [Fintype ι] (ρ : Matrix ι ι ℂ) :
    purity ρ = (ρ * ρ).trace.re := by rfl

/-- For Hermitian `ρ`, `Tr(ρ²)` is real and equals `(purity ρ : ℂ)`. -/
theorem trace_sq_eq_purity [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (ρ * ρ).trace = (purity ρ : ℂ) := by
  have h := norm_vecRow_sq_coe ρ
  rw [hρ.eq] at h
  have hre : ((ρ * ρ).trace).re = ‖vecRow ρ‖ ^ 2 := by
    simpa only [Complex.ofReal_re] using (congrArg Complex.re h).symm
  rw [purity, hre, h]

/-- For Hermitian `ρ`, `‖vecRow ρ‖² = purity ρ`. -/
theorem norm_vecRow_sq_of_isHermitian [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    ‖vecRow ρ‖ ^ 2 = purity ρ := by
  rw [norm_vecRow_sq, hρ.eq, purity]

/-- For Hermitian `ρ`, `‖ρ‖² = purity ρ`. -/
theorem frobenius_norm_sq_of_isHermitian [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    ‖ρ‖ ^ 2 = purity ρ := by
  rw [← norm_vecRow_eq_frobenius, norm_vecRow_sq_of_isHermitian hρ]

/-- Purity of a Hermitian matrix is nonnegative. -/
theorem purity_nonneg_of_isHermitian [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    0 ≤ purity ρ := by
  rw [← norm_vecRow_sq_of_isHermitian hρ]
  positivity

private theorem trace_and_purity_eq_eigenvalues [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hH : ρ.IsHermitian) :
    ρ.trace = ∑ i : ι, (hH.eigenvalues i : ℂ) ∧
    purity ρ = ∑ i : ι, (hH.eigenvalues i) ^ 2 := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      (mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop)
  have hρeq : ρ = U * D * Uᴴ := by
    have hspec := hH.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, mul_assoc] using hspec
  have htr1 : ρ.trace = ∑ i : ι, (hH.eigenvalues i : ℂ) := by
    calc ρ.trace = (U * D * Uᴴ).trace := congrArg Matrix.trace hρeq
      _ = (Uᴴ * U * D).trace := by rw [trace_mul_comm (U * D) Uᴴ, ← mul_assoc]
      _ = D.trace := by rw [hU, one_mul]
      _ = ∑ i : ι, (hH.eigenvalues i : ℂ) := by simp [D, Matrix.trace]
  have htr2 : (ρ * ρ).trace = ∑ i : ι, ((hH.eigenvalues i : ℂ) ^ 2) := by
    have hρ2 : ρ * ρ = U * (D * (Uᴴ * U) * D) * Uᴴ := by
      rw [hρeq]
      simp only [mul_assoc]
    calc (ρ * ρ).trace = (U * (D * (Uᴴ * U) * D) * Uᴴ).trace := congrArg Matrix.trace hρ2
      _ = (U * (D * D) * Uᴴ).trace := by rw [hU, mul_one]
      _ = (Uᴴ * U * (D * D)).trace := by rw [trace_mul_comm (U * (D * D)) Uᴴ, ← mul_assoc]
      _ = (D * D).trace := by rw [hU, one_mul]
      _ = (diagonal fun i ↦ (hH.eigenvalues i : ℂ) ^ 2).trace := by
            rw [diagonal_mul_diagonal]
            congr 1; ext i j; by_cases hij : i = j <;> simp [hij, pow_two]
      _ = ∑ i : ι, ((hH.eigenvalues i : ℂ) ^ 2) := by simp [Matrix.trace]
  refine ⟨htr1, ?_⟩
  rw [purity, htr2]
  norm_cast

private theorem sq_sum_le_card_mul_sum_sq_real [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
      2 * ((Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 - (∑ i : ι, f i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hmul : ∑ i : ι, ∑ j : ι, 2 * f i * f j = 2 * (∑ i : ι, f i) ^ 2 := by
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmul, ← Finset.mul_sum]
    ring
  linarith

/-- For any density matrix `ρ` on a nonempty finite-dimensional space, `1 / |ι| ≤ purity ρ`. -/
theorem inv_card_le_purity [Fintype ι] [Nonempty ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (Fintype.card ι : ℝ)⁻¹ ≤ purity ρ := by
  classical
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  obtain ⟨htr_c, hsq⟩ := trace_and_purity_eq_eigenvalues hH
  have htr : ∑ i : ι, hH.eigenvalues i = 1 := by
    rw [hρ.trace_eq_one] at htr_c
    exact_mod_cast htr_c.symm
  have hcs := sq_sum_le_card_mul_sum_sq_real hH.eigenvalues
  rw [htr, one_pow, ← hsq] at hcs
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_le_iff_one_le_mul₀' hcard]
  exact hcs

/-- Every density matrix has purity at most `1`. -/
theorem purity_le_one [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    purity ρ ≤ 1 := by
  classical
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have heig_nonneg : ∀ i, 0 ≤ hH.eigenvalues i := fun i ↦ hρ.posSemidef.eigenvalues_nonneg i
  obtain ⟨htr_c, hsq⟩ := trace_and_purity_eq_eigenvalues hH
  have htr : ∑ i : ι, hH.eigenvalues i = 1 := by
    rw [hρ.trace_eq_one] at htr_c
    exact_mod_cast htr_c.symm
  have hle : ∀ i, hH.eigenvalues i ≤ 1 := fun i ↦ by
    rw [← htr]
    exact Finset.single_le_sum (fun j _ ↦ heig_nonneg j) (Finset.mem_univ i)
  rw [hsq, ← htr]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  nlinarith [heig_nonneg i, hle i]

/-- Every density matrix on a nonempty finite space has strictly positive purity. -/
theorem purity_pos_of_isDensityMatrix [Fintype ι] [Nonempty ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : 0 < purity ρ :=
  lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (inv_card_le_purity hρ)

/-- Every density matrix on a finite space is nonzero. -/
theorem isDensityMatrix_ne_zero [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : ρ ≠ 0 := by
  intro h0
  have h := hρ.trace_eq_one
  simp [h0] at h

/-- Normalized vectorized density-matrix pure state `|ρ⟩ = vecRow ρ / ‖vecRow ρ‖` (`Eq. (4)`). -/
noncomputable def dmState [Fintype ι] (ρ : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  ((‖vecRow ρ‖⁻¹ : ℝ) : ℂ) • vecRow ρ

/-- Scalar-multiple characterization of `dmState`. -/
theorem dmState_eq_smul_vecRow [Fintype ι] (ρ : Matrix ι ι ℂ) :
    dmState ρ = ((‖vecRow ρ‖⁻¹ : ℝ) : ℂ) • vecRow ρ := by rfl

/-- Coordinate formula for `dmState`. -/
theorem dmState_apply [Fintype ι] (ρ : Matrix ι ι ℂ) (p : ι × ι) :
    (dmState ρ).ofLp p = ((‖vecRow ρ‖⁻¹ : ℝ) : ℂ) * ρ p.1 p.2 := by rfl

/-- `dmState ρ` is a unit vector whenever `ρ ≠ 0`. -/
theorem norm_dmState [Fintype ι] {ρ : Matrix ι ι ℂ} (hρ : ρ ≠ 0) :
    ‖dmState ρ‖ = 1 := by
  have hv : ‖vecRow ρ‖ ≠ 0 := norm_ne_zero_iff.mpr ((vecRow_eq_zero_iff ρ).not.mpr hρ)
  rw [dmState, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hv]

/-- `dmState ρ` is a unit vector for every density matrix `ρ`. -/
theorem norm_dmState_of_isDensityMatrix [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : ‖dmState ρ‖ = 1 :=
  norm_dmState (isDensityMatrix_ne_zero hρ)

/-- Example from Sec. II.B: the single-qubit maximally mixed state `(1/2) I` maps under
`dmState` to the two-qubit Bell state `Cslib.Quantum.bell`. -/
theorem dmState_maxMixed_bool :
    dmState (((2 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ)) = Cslib.Quantum.bell := by
  have hnorm : ‖vecRow (((2 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ))‖ = (Real.sqrt 2)⁻¹ := by
    have hsq : ‖vecRow (((2 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ))‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [norm_vecRow_sq]
      simp [Matrix.trace]
    have hnonneg : 0 ≤ ‖vecRow (((2 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ))‖ := norm_nonneg _
    rw [← Real.sqrt_sq hnonneg, hsq, Real.sqrt_inv]
  have hval : (Real.sqrt 2 : ℂ) * (2 : ℂ)⁻¹ = ((Real.sqrt 2)⁻¹ : ℝ) := by
    have h2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hr : Real.sqrt 2 * (2 : ℝ)⁻¹ = (Real.sqrt 2)⁻¹ := by
      field_simp
      linarith
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using
      congrArg Complex.ofReal hr
  ext ⟨b, c⟩
  rw [dmState_apply, bell_apply, hnorm, inv_inv]
  cases b <;> cases c <;> simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    reduceCtorEq, ↓reduceIte, mul_zero, mul_one, hval]

/-! ### Kronecker–vectorization compatibility -/

/-- Row-major vectorization intertwines Kronecker products with two-sided matrix multiplication:
`(A ⊗ₖ B) *ᵥ vecRow ρ = vecRow (A * ρ * Bᵀ)`. -/
theorem kronecker_mulVec_vecRow [Fintype ι] (A B ρ : Matrix ι ι ℂ) :
    (A ⊗ₖ B) *ᵥ (vecRow ρ).ofLp = (vecRow (A * ρ * Bᵀ)).ofLp := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, vecRow_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-! ### Lindblad master equation and vectorized Liouvillian -/

/-- Finite-dimensional Lindblad master equation data (`Eq. (1)` of `arXiv:2401.13946`):
a Hermitian internal Hamiltonian `H`, jump operators `F_k`, and nonnegative decay rates `λ_k`. -/
structure Lindbladian (ι κ : Type*) where
  /-- Internal Hermitian Hamiltonian `H`. -/
  hamiltonian : Matrix ι ι ℂ
  /-- Hermiticity of the internal Hamiltonian. -/
  hamiltonian_isHermitian : hamiltonian.IsHermitian
  /-- Family of quantum jump operators `F_k`. -/
  jumpOp : κ → Matrix ι ι ℂ
  /-- Nonnegative dissipation rates `λ_k`. -/
  rate : κ → ℝ
  /-- Nonnegativity of all dissipation rates. -/
  rate_nonneg : ∀ k, 0 ≤ rate k

namespace Lindbladian

/-- Dissipator superoperator `F ρ Fᴴ - (1/2) (ρ Fᴴ F + Fᴴ F ρ)` for a single jump operator `F`. -/
noncomputable def dissipator [Fintype ι] (F ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  F * ρ * Fᴴ - ((2 : ℂ)⁻¹) • (ρ * (Fᴴ * F) + (Fᴴ * F) * ρ)

/-- Equation lemma for `Lindbladian.dissipator`. -/
theorem dissipator_eq [Fintype ι] (F ρ : Matrix ι ι ℂ) :
    dissipator F ρ = F * ρ * Fᴴ - ((2 : ℂ)⁻¹) • (ρ * (Fᴴ * F) + (Fᴴ * F) * ρ) := by rfl

/-- Lindblad superoperator `ℒ[ρ]` (`Eq. (1)` of `arXiv:2401.13946`). -/
noncomputable def apply [Fintype ι] [Fintype κ] (ℒ : Lindbladian ι κ) (ρ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (-Complex.I) • (ℒ.hamiltonian * ρ - ρ * ℒ.hamiltonian) +
    ∑ k : κ, (ℒ.rate k : ℂ) • dissipator (ℒ.jumpOp k) ρ

/-- Equation lemma for `Lindbladian.apply`. -/
theorem apply_eq [Fintype ι] [Fintype κ] (ℒ : Lindbladian ι κ) (ρ : Matrix ι ι ℂ) :
    ℒ.apply ρ =
      (-Complex.I) • (ℒ.hamiltonian * ρ - ρ * ℒ.hamiltonian) +
        ∑ k : κ, (ℒ.rate k : ℂ) • dissipator (ℒ.jumpOp k) ρ := by rfl

/-- `ℒ.apply` as a `ℂ`-linear endomorphism of `Matrix ι ι ℂ`. -/
noncomputable def applyLinearMap [Fintype ι] [Fintype κ] (ℒ : Lindbladian ι κ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := ℒ.apply
  map_add' ρ σ := by
    have hdiss : ∀ F : Matrix ι ι ℂ, dissipator F (ρ + σ) = dissipator F ρ + dissipator F σ := by
      intro F
      simp only [dissipator, mul_add, add_mul, smul_add]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    simp only [apply, hdiss, smul_add, Finset.sum_add_distrib, mul_add, add_mul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  map_smul' c ρ := by
    simp only [apply, dissipator, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      smul_sub, Finset.smul_sum]
    congr 1
    · ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Matrix form of the single-channel dissipator `D[F]` (`Eq. (3)` of `arXiv:2401.13946`). -/
noncomputable def dissipatorMatrix [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  F ⊗ₖ F.map star -
    ((2 : ℂ)⁻¹) • ((Fᴴ * F) ⊗ₖ (1 : Matrix ι ι ℂ)) -
    ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) ⊗ₖ (Fᵀ * F.map star))

/-- Equation lemma for `dissipatorMatrix`. -/
theorem dissipatorMatrix_eq [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ) :
    dissipatorMatrix F =
      F ⊗ₖ F.map star -
        ((2 : ℂ)⁻¹) • ((Fᴴ * F) ⊗ₖ (1 : Matrix ι ι ℂ)) -
        ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) ⊗ₖ (Fᵀ * F.map star)) := by rfl

/-- Vectorized Liouvillian matrix `L` (`Eq. (3)` of `arXiv:2401.13946`). -/
noncomputable def liouvillian [Fintype ι] [DecidableEq ι] [Fintype κ] (ℒ : Lindbladian ι κ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  (-Complex.I) • (ℒ.hamiltonian ⊗ₖ (1 : Matrix ι ι ℂ) -
    (1 : Matrix ι ι ℂ) ⊗ₖ ℒ.hamiltonianᵀ) +
    ∑ k : κ, (ℒ.rate k : ℂ) • dissipatorMatrix (ℒ.jumpOp k)

/-- Equation lemma for `liouvillian`. -/
theorem liouvillian_eq [Fintype ι] [DecidableEq ι] [Fintype κ] (ℒ : Lindbladian ι κ) :
    ℒ.liouvillian =
      (-Complex.I) • (ℒ.hamiltonian ⊗ₖ (1 : Matrix ι ι ℂ) -
        (1 : Matrix ι ι ℂ) ⊗ₖ ℒ.hamiltonianᵀ) +
        ∑ k : κ, (ℒ.rate k : ℂ) • dissipatorMatrix (ℒ.jumpOp k) := by rfl

/-- Associated Hermitian ground-state Hamiltonian `Lᴴ L` (Sec. II.A of `arXiv:2401.13946`). -/
noncomputable def groundHamiltonian [Fintype ι] [DecidableEq ι] [Fintype κ] (ℒ : Lindbladian ι κ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  ℒ.liouvillianᴴ * ℒ.liouvillian

/-- Equation lemma for `groundHamiltonian`. -/
theorem groundHamiltonian_eq [Fintype ι] [DecidableEq ι] [Fintype κ] (ℒ : Lindbladian ι κ) :
    ℒ.groundHamiltonian = ℒ.liouvillianᴴ * ℒ.liouvillian := by rfl

/-- A matrix `ρ` is a steady state of `ℒ` if `ℒ[ρ] = 0`. -/
def IsSteadyState [Fintype ι] [Fintype κ] (ℒ : Lindbladian ι κ) (ρ : Matrix ι ι ℂ) : Prop :=
  ℒ.apply ρ = 0

/-- Characterization of `Lindbladian.IsSteadyState`. -/
theorem isSteadyState_iff [Fintype ι] [Fintype κ] (ℒ : Lindbladian ι κ) (ρ : Matrix ι ι ℂ) :
    ℒ.IsSteadyState ρ ↔ ℒ.apply ρ = 0 := by rfl

/-- Vectorization identity for a single dissipator `D[F]`. -/
theorem dissipatorMatrix_mulVec_vecRow [Fintype ι] [DecidableEq ι] (F ρ : Matrix ι ι ℂ) :
    dissipatorMatrix F *ᵥ (vecRow ρ).ofLp = (vecRow (dissipator F ρ)).ofLp := by
  have h1 : (F.map star)ᵀ = Fᴴ := by
    ext i j; rfl
  have h2 : (Fᵀ * F.map star)ᵀ = Fᴴ * F := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, h1]
  simp only [dissipatorMatrix, sub_mulVec, smul_mulVec, kronecker_mulVec_vecRow,
    Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, h1, h2]
  ext ⟨i, j⟩
  simp only [dissipator, Pi.sub_apply, Pi.smul_apply, vecRow_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Equivalence between the Lindblad master equation `Eq. (1)` and its vectorized matrix form
`Eq. (2)`–`(3)`: `L *ᵥ vecRow ρ = vecRow (ℒ[ρ])`. -/
theorem liouvillian_mulVec_vecRow [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) (ρ : Matrix ι ι ℂ) :
    ℒ.liouvillian *ᵥ (vecRow ρ).ofLp = (vecRow (ℒ.apply ρ)).ofLp := by
  simp only [liouvillian, add_mulVec, smul_mulVec, sub_mulVec, sum_mulVec,
    kronecker_mulVec_vecRow, Matrix.transpose_one, Matrix.transpose_transpose,
    Matrix.mul_one, Matrix.one_mul, dissipatorMatrix_mulVec_vecRow, apply]
  ext ⟨i, j⟩
  simp [vecRow_apply, Finset.sum_apply]

/-- `ρ` is a steady state of `ℒ` iff `vecRow ρ` lies in the kernel of `ℒ.liouvillian`. -/
theorem isSteadyState_iff_liouvillian_mulVec_eq_zero [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℒ : Lindbladian ι κ) (ρ : Matrix ι ι ℂ) :
    ℒ.IsSteadyState ρ ↔ ℒ.liouvillian *ᵥ (vecRow ρ).ofLp = 0 := by
  rw [IsSteadyState, liouvillian_mulVec_vecRow]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    apply vecRow_injective
    ext p
    exact congrFun h p

/-- Every Lindblad dissipator is traceless: `Tr(dissipator F ρ) = 0`. -/
theorem trace_dissipator [Fintype ι] (F ρ : Matrix ι ι ℂ) :
    (dissipator F ρ).trace = 0 := by
  simp only [dissipator, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  have h1 : (F * ρ * Fᴴ).trace = (ρ * (Fᴴ * F)).trace := by
    rw [Matrix.trace_mul_comm (F * ρ) Fᴴ, ← mul_assoc, Matrix.trace_mul_comm (Fᴴ * F) ρ]
  have h2 : (Fᴴ * F * ρ).trace = (ρ * (Fᴴ * F)).trace :=
    Matrix.trace_mul_comm (Fᴴ * F) ρ
  rw [h1, h2]
  ring

/-- Every Lindblad superoperator is traceless (`Tr(ℒ[ρ]) = 0`), corresponding to trace
preservation `d/dt Tr(ρ(t)) = 0`. -/
theorem trace_apply [Fintype ι] [Fintype κ] (ℒ : Lindbladian ι κ) (ρ : Matrix ι ι ℂ) :
    (ℒ.apply ρ).trace = 0 := by
  simp only [apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sum,
    trace_dissipator, smul_zero, Finset.sum_const_zero, add_zero]
  rw [Matrix.trace_mul_comm ℒ.hamiltonian ρ, sub_self, smul_zero]

/-- Every Lindblad superoperator commutes with conjugate transpose: `ℒ[ρᴴ] = (ℒ[ρ])ᴴ`. -/
theorem apply_conjTranspose [Fintype ι] [Fintype κ] (ℒ : Lindbladian ι κ) (ρ : Matrix ι ι ℂ) :
    ℒ.apply ρᴴ = (ℒ.apply ρ)ᴴ := by
  have hH : ℒ.hamiltonianᴴ = ℒ.hamiltonian := ℒ.hamiltonian_isHermitian.eq
  simp only [apply, dissipator, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_sum, hH, star_neg, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, neg_neg, map_inv₀, map_ofNat]
  congr 1
  · ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    ring

/-- The Lindblad superoperator preserves Hermiticity. -/
theorem apply_isHermitian [Fintype ι] [Fintype κ] (ℒ : Lindbladian ι κ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) : (ℒ.apply ρ).IsHermitian := by
  rw [Matrix.IsHermitian, ← ℒ.apply_conjTranspose, hρ.eq]

end Lindbladian

/-! ### Substitute operator and bipartite swap matrix -/

/-- The **substitute operator** `B` of a bipartite operator `A` (`Eq. (6)` of `arXiv:2401.13946`),
defined entrywise by `B_{(i,l),(j,k)} = A_{(i,j),(k,l)}`. -/
def substituteOp (A : Matrix (ι × ι) (ι × ι) ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q ↦ A (p.1, q.1) (q.2, p.2)

/-- Entrywise formula `B_{(i,l),(j,k)} = A_{(i,j),(k,l)}` (`Eq. (6)`). -/
theorem substituteOp_apply (A : Matrix (ι × ι) (ι × ι) ℂ) (i l j k : ι) :
    substituteOp A (i, l) (j, k) = A (i, j) (k, l) := by rfl

@[simp] theorem substituteOp_add (A B : Matrix (ι × ι) (ι × ι) ℂ) :
    substituteOp (A + B) = substituteOp A + substituteOp B := by
  ext ⟨i, l⟩ ⟨j, k⟩; rfl

@[simp] theorem substituteOp_smul (c : ℂ) (A : Matrix (ι × ι) (ι × ι) ℂ) :
    substituteOp (c • A) = c • substituteOp A := by
  ext ⟨i, l⟩ ⟨j, k⟩; rfl

@[simp] theorem substituteOp_sum {α : Type*} (s : Finset α)
    (f : α → Matrix (ι × ι) (ι × ι) ℂ) :
    substituteOp (∑ a ∈ s, f a) = ∑ a ∈ s, substituteOp (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨i, l⟩ ⟨j, k⟩; simp [substituteOp_apply]
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `substituteOp` as a `ℂ`-linear endomorphism. -/
def substituteOpLinearMap (ι : Type*) :
    Matrix (ι × ι) (ι × ι) ℂ →ₗ[ℂ] Matrix (ι × ι) (ι × ι) ℂ where
  toFun := substituteOp
  map_add' := substituteOp_add
  map_smul' := substituteOp_smul

/-- The bipartite swap matrix `S` sending `|i⟩|j⟩ ↦ |j⟩|i⟩`. -/
def swapMatrix (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q ↦ if p = q.swap then 1 else 0

/-- Entrywise formula for `swapMatrix` on product indices. -/
theorem swapMatrix_apply_prod [DecidableEq ι] (p q : ι × ι) :
    swapMatrix ι p q = if p = q.swap then 1 else 0 := by rfl

/-- Entrywise formula for `swapMatrix`. -/
theorem swapMatrix_apply [DecidableEq ι] (i j k l : ι) :
    swapMatrix ι (i, j) (k, l) = if i = l ∧ j = k then 1 else 0 := by
  simp [swapMatrix, Prod.swap, Prod.ext_iff]

/-- `swapMatrix` is Hermitian. -/
theorem swapMatrix_isHermitian [DecidableEq ι] : (swapMatrix ι).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.conjTranspose_apply, swapMatrix_apply]
  by_cases h : k = j ∧ l = i
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(i = l ∧ j = k) := fun ⟨h1, h2⟩ ↦ h ⟨h2.symm, h1.symm⟩
    simp [h, h']

/-- `swapMatrix` is an involution: `S * S = 1`. -/
theorem swapMatrix_mul_self [Fintype ι] [DecidableEq ι] :
    swapMatrix ι * swapMatrix ι = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (j, i)]
  · simp [Prod.swap, Prod.ext_iff, and_comm]
  · intro ⟨a, b⟩ _ hne
    have : (i, j) ≠ (b, a) := fun h ↦ hne (by cases h; rfl)
    simp [Prod.swap, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `swapMatrix` is unitary. -/
theorem swapMatrix_mem_unitaryGroup [Fintype ι] [DecidableEq ι] :
    swapMatrix ι ∈ unitaryGroup (ι × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, swapMatrix_isHermitian.eq]
  exact swapMatrix_mul_self

/-- Action of `swapMatrix` on a vector swaps the two subsystem indices. -/
theorem swapMatrix_mulVec [Fintype ι] [DecidableEq ι] (v : ι × ι → ℂ) (i j : ι) :
    (swapMatrix ι *ᵥ v) (i, j) = v (j, i) := by
  simp only [mulVec, dotProduct, swapMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (j, i)]
  · simp [Prod.swap]
  · intro ⟨a, b⟩ _ hne
    have : (i, j) ≠ (b, a) := fun h ↦ hne (by cases h; rfl)
    simp [Prod.swap, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Conjugation by `swapMatrix` swaps the two tensor factors: `S (A ⊗ B) S = B ⊗ A`. -/
theorem swapMatrix_mul_kronecker_mul_swapMatrix [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    swapMatrix ι * (A ⊗ₖ B) * swapMatrix ι = B ⊗ₖ A := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply, kroneckerMap_apply]
  rw [Finset.sum_eq_single (l, k)]
  · rw [Finset.sum_eq_single (j, i)]
    · simp [Prod.swap, mul_comm]
    · intro ⟨a, b⟩ _ hne
      have : (i, j) ≠ (b, a) := fun h ↦ hne (by cases h; rfl)
      simp [Prod.swap, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro ⟨a, b⟩ _ hne
    have : (a, b) ≠ (l, k) := hne
    simp [Prod.swap, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Swap trace identity: `Tr(SWAP * (A ⊗ B)) = Tr(A * B)` for any two square matrices `A, B`. -/
theorem trace_swapMatrix_mul_kronecker_pair [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    (swapMatrix ι * (A ⊗ₖ B)).trace = (A * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    swapMatrix_apply, kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hlj
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hlj.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `toEuclideanCLM` applied to any vector agrees coordinatewise with `mulVec`. -/
theorem toEuclideanCLM_apply_ofLp [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) A v).ofLp i = (A *ᵥ v.ofLp) i := by
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 v.ofLp)).ofLp i = _
  rw [Matrix.toEuclideanCLM_toLp]

/-- Conjugate transpose distributes over Kronecker products of complex matrices. -/
theorem kronecker_conjTranspose (A B : Matrix ι ι ℂ) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.conjTranspose_apply, kroneckerMap_apply, star_mul']

/-- Factorization of `substituteOp` on a Kronecker product:
`substituteOp (M ⊗ₖ N) = swapMatrix * (Nᵀ ⊗ₖ M)`. -/
theorem substituteOp_kronecker [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ) :
    substituteOp (M ⊗ₖ N) = swapMatrix ι * (Nᵀ ⊗ₖ M) := by
  ext ⟨i, l⟩ ⟨j, k⟩
  rw [substituteOp_apply, kroneckerMap_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (l, i)]
  · simp [swapMatrix, Prod.swap, kroneckerMap_apply, Matrix.transpose_apply, mul_comm]
  · intro ⟨a, b⟩ _ hne
    have : (i, l) ≠ (b, a) := fun h ↦ hne (by cases h; rfl)
    simp [swapMatrix, Prod.swap, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Equivalent factorization `substituteOp (M ⊗ₖ N) = (M ⊗ₖ Nᵀ) * swapMatrix`. -/
theorem substituteOp_kronecker_right [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ) :
    substituteOp (M ⊗ₖ N) = (M ⊗ₖ Nᵀ) * swapMatrix ι := by
  ext ⟨i, l⟩ ⟨j, k⟩
  rw [substituteOp_apply, kroneckerMap_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (k, j)]
  · simp [swapMatrix, Prod.swap, kroneckerMap_apply, Matrix.transpose_apply]
  · intro ⟨a, b⟩ _ hne
    have : (a, b) ≠ (k, j) := hne
    simp [swapMatrix, Prod.swap, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `substituteOp (M ⊗ₖ N)` is unitary whenever `M` and `N` are unitary. -/
theorem substituteOp_kronecker_mem_unitaryGroup [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℂ} (hM : M ∈ unitaryGroup ι ℂ) (hN : N ∈ unitaryGroup ι ℂ) :
    substituteOp (M ⊗ₖ N) ∈ unitaryGroup (ι × ι) ℂ := by
  rw [substituteOp_kronecker]
  have hN1 : N * Nᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hN
  have hN2 : Nᴴ * N = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hN
  have hNT : (Nᵀ)ᴴ * Nᵀ = 1 := by
    calc (Nᵀ)ᴴ * Nᵀ = (N * Nᴴ)ᵀ := by
          rw [Matrix.transpose_mul]; congr 1
      _ = 1 := by rw [hN1, Matrix.transpose_one]
  have hM2 : Mᴴ * M = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM
  have hK : Nᵀ ⊗ₖ M ∈ unitaryGroup (ι × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, kronecker_conjTranspose,
      ← Matrix.mul_kronecker_mul, hNT, hM2, Matrix.one_kronecker_one]
  exact Submonoid.mul_mem _ swapMatrix_mem_unitaryGroup hK

end Papers.arxiv_2401_13946
