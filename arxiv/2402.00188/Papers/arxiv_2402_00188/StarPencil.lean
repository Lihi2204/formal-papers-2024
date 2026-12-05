module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee M Gunderson, Gecia Bravo-Hermsdorff,
   Peter Orbanz, "The Graph Pencil Method: Mapping Subgraph Densities to Stochastic Block
   Models", arXiv:2402.00188 (v1), https://arxiv.org/abs/2402.00188v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2402_00188.Defs
public import Papers.arxiv_2402_00188.GluingAlgebra

import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Classical Matrix Pencil and SBM Star Pencil

Formalizes the classical matrix pencil method (Prony's method) for Bernoulli mixture models and
its specialization to stochastic block model star densities (`C_o`, `C^d`) from Sections 3.1,
3.2, and 4.1 of `arXiv:2402.00188v1`:

- `mixtureMoment`, `pencilBaseMatrix`, `pencilShiftMatrix`, `pencilVandermonde`: Hankel moment
  matrices and Vandermonde factorization `C = V diag(π) Vᵀ`, `C' = V diag(π b) Vᵀ`.
- `det_pencilVandermonde_ne_zero_iff`, `isUnit_pencilVandermonde_iff`, `isUnit_pencilBaseMatrix`:
  invertibility under degree/bias separation (`Remark 1`).
- `pencilShiftMatrix_mul_inv`, `charpoly_pencilShiftMatrix_mul_inv`,
  `hasEigenvalue_pencilShiftMatrix_mul_inv_iff`, `pencilShiftMatrix_mul_inv_mulVec_eigenvector`,
  `recover_weights_from_moments`, `mixture_identifiable_of_moments`: spectral diagonalization,
  weight recovery, and uniqueness up to block permutation from moments `0 .. 2K - 1`.
- `starBaseMatrix`, `starShiftMatrix`, `starBaseMatrix_apply_eq_unroot_glue`,
  `starShiftMatrix_apply_eq_unroot_glue`, `starPencil_eq_conj_diagonal`,
  `starDensities_determine_degrees_and_weights`: SBM star pencil bridge, gluing-algebra form,
  and identifiability of `(d, π)` from star densities (`Remark 2`, first half).
- `starBaseMatrix_mul_starShiftMatrix_inv_eq_conj_inv`: verifies that the reversed product
  `C_o (C^d)⁻¹` in `060themethodSubgraphToSBM.tex:556` has eigenvalues `d_k⁻¹` rather than `d_k`.

## Source correspondence

- `060themethodSubgraphToSBM.tex:40-105`: `mixtureMoment`,
  `pencilBaseMatrix`, `pencilShiftMatrix`.
- `060themethodSubgraphToSBM.tex:107-242`: `starBaseMatrix`, `starShiftMatrix`, `pencilVandermonde`,
  Vandermonde factorizations, eigendecomposition, weight recovery.
- `060themethodSubgraphToSBM.tex:482-560`: gluing-algebra
  outer-product form and reversed-product note verification.
- `060themethodSubgraphToSBM.tex:724-727`: star identifiability.

## Formalization notes

- At `060themethodSubgraphToSBM.tex:556` (`arXiv:2402.00188v1`), the prose refers to the spectrum
  of `C_o (C^d)⁻¹` instead of `C^d (C_o)⁻¹` (cf. Equation (10) at line 212). Theorem
  `starBaseMatrix_mul_starShiftMatrix_inv_eq_conj_inv` proves that `C_o (C^d)⁻¹` has eigenvalues
  `d_k⁻¹`.
-/

public section

namespace Papers.arxiv_2402_00188

open scoped Matrix

/-! ### Classical matrix pencil for mixture moments -/

section ClassicalPencil

/-- The `r`-th raw moment `∑ k, π_k b_k^r` of a `K`-component mixture with weights `π` and
parameters `b`. -/
def mixtureMoment {K : ℕ} (π b : Fin K → ℝ) (r : ℕ) : ℝ :=
  ∑ k : Fin K, π k * b k ^ r

/-- Definitional unfolding of `mixtureMoment`. -/
theorem mixtureMoment_def {K : ℕ} (π b : Fin K → ℝ) :
    mixtureMoment π b = fun r ↦ ∑ k : Fin K, π k * b k ^ r := (rfl)

/-- Evaluation formula for `mixtureMoment`. -/
@[simp]
theorem mixtureMoment_apply {K : ℕ} (π b : Fin K → ℝ) (r : ℕ) :
    mixtureMoment π b r = ∑ k : Fin K, π k * b k ^ r := (rfl)

/-- Hankel base moment matrix `C` with `(i, j)`-entry `mixtureMoment π b (i + j)`. -/
def pencilBaseMatrix {K : ℕ} (π b : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ mixtureMoment π b (i.1 + j.1)

/-- Definitional unfolding of `pencilBaseMatrix`. -/
theorem pencilBaseMatrix_def {K : ℕ} (π b : Fin K → ℝ) :
    pencilBaseMatrix π b = Matrix.of fun i j ↦ mixtureMoment π b (i.1 + j.1) := (rfl)

/-- Entrywise evaluation of `pencilBaseMatrix`. -/
@[simp]
theorem pencilBaseMatrix_apply {K : ℕ} (π b : Fin K → ℝ) (i j : Fin K) :
    pencilBaseMatrix π b i j = mixtureMoment π b (i.1 + j.1) := (rfl)

/-- Shifted Hankel moment matrix `C'` with `(i, j)`-entry `mixtureMoment π b (i + j + 1)`. -/
def pencilShiftMatrix {K : ℕ} (π b : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ mixtureMoment π b (i.1 + j.1 + 1)

/-- Definitional unfolding of `pencilShiftMatrix`. -/
theorem pencilShiftMatrix_def {K : ℕ} (π b : Fin K → ℝ) :
    pencilShiftMatrix π b = Matrix.of fun i j ↦ mixtureMoment π b (i.1 + j.1 + 1) := (rfl)

/-- Entrywise evaluation of `pencilShiftMatrix`. -/
@[simp]
theorem pencilShiftMatrix_apply {K : ℕ} (π b : Fin K → ℝ) (i j : Fin K) :
    pencilShiftMatrix π b i j = mixtureMoment π b (i.1 + j.1 + 1) := (rfl)

/-- Column-Vandermonde matrix `V` with `(j, k)`-entry `b_k ^ j`. -/
def pencilVandermonde {K : ℕ} (b : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (Matrix.vandermonde b)ᵀ

/-- Definitional unfolding of `pencilVandermonde`. -/
theorem pencilVandermonde_def {K : ℕ} (b : Fin K → ℝ) :
    pencilVandermonde b = (Matrix.vandermonde b)ᵀ := (rfl)

/-- Entrywise evaluation of `pencilVandermonde`: `V_{j,k} = b_k ^ j`. -/
@[simp]
theorem pencilVandermonde_apply {K : ℕ} (b : Fin K → ℝ) (j k : Fin K) :
    pencilVandermonde b j k = b k ^ (j : ℕ) := by
  rw [pencilVandermonde_def, Matrix.transpose_apply, Matrix.vandermonde_apply]

/-- Vandermonde factorization `C = V * diagonal π * Vᵀ` of the base moment matrix. -/
theorem pencilBaseMatrix_eq_vandermonde {K : ℕ} (π b : Fin K → ℝ) :
    pencilBaseMatrix π b =
      pencilVandermonde b * Matrix.diagonal π * (pencilVandermonde b)ᵀ := by
  ext i j
  simp only [pencilBaseMatrix_apply, mixtureMoment_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, pencilVandermonde_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pow_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Vandermonde factorization `C' = V * diagonal (π * b) * Vᵀ` of the shifted moment matrix. -/
theorem pencilShiftMatrix_eq_vandermonde {K : ℕ} (π b : Fin K → ℝ) :
    pencilShiftMatrix π b =
      pencilVandermonde b * Matrix.diagonal (fun k ↦ π k * b k) * (pencilVandermonde b)ᵀ := by
  ext i j
  simp only [pencilShiftMatrix_apply, mixtureMoment_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, pencilVandermonde_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, pow_add, pow_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `pencilVandermonde b` has nonzero determinant iff `b` is injective. -/
theorem det_pencilVandermonde_ne_zero_iff {K : ℕ} (b : Fin K → ℝ) :
    (pencilVandermonde b).det ≠ 0 ↔ Function.Injective b := by
  rw [pencilVandermonde_def, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]

/-- `pencilVandermonde b` is invertible iff `b` is injective. -/
theorem isUnit_pencilVandermonde_iff {K : ℕ} (b : Fin K → ℝ) :
    IsUnit (pencilVandermonde b) ↔ Function.Injective b := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_pencilVandermonde_ne_zero_iff]

private lemma det_pencilVandermonde_isUnit {K : ℕ} {b : Fin K → ℝ}
    (hb : Function.Injective b) :
    IsUnit (pencilVandermonde b).det :=
  isUnit_iff_ne_zero.mpr ((det_pencilVandermonde_ne_zero_iff b).mpr hb)

/-- The Hankel base matrix `pencilBaseMatrix π b` is invertible whenever all weights `π k` are
nonzero and `b` is injective. -/
theorem isUnit_pencilBaseMatrix {K : ℕ} {π b : Fin K → ℝ}
    (hπ : ∀ k, π k ≠ 0) (hb : Function.Injective b) :
    IsUnit (pencilBaseMatrix π b) := by
  rw [pencilBaseMatrix_eq_vandermonde, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp only [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  have hV : (pencilVandermonde b).det ≠ 0 := (det_pencilVandermonde_ne_zero_iff b).mpr hb
  have hprod : (∏ k : Fin K, π k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hπ k
  exact mul_ne_zero (mul_ne_zero hV hprod) hV

/-- The shifted Hankel matrix `pencilShiftMatrix π b` is invertible whenever all weights `π k`
and parameters `b k` are nonzero and `b` is injective. -/
theorem isUnit_pencilShiftMatrix {K : ℕ} {π b : Fin K → ℝ}
    (hπ : ∀ k, π k ≠ 0) (hb : Function.Injective b) (hb₀ : ∀ k, b k ≠ 0) :
    IsUnit (pencilShiftMatrix π b) := by
  rw [pencilShiftMatrix_eq_vandermonde, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp only [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  have hV : (pencilVandermonde b).det ≠ 0 := (det_pencilVandermonde_ne_zero_iff b).mpr hb
  have hprod : (∏ k : Fin K, π k * b k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ mul_ne_zero (hπ k) (hb₀ k)
  exact mul_ne_zero (mul_ne_zero hV hprod) hV

/-- Spectral diagonalization `C' * C⁻¹ = V * diagonal b * V⁻¹` of the matrix pencil. -/
theorem pencilShiftMatrix_mul_inv {K : ℕ} {π b : Fin K → ℝ}
    (hπ : ∀ k, π k ≠ 0) (hb : Function.Injective b) :
    pencilShiftMatrix π b * (pencilBaseMatrix π b)⁻¹ =
      pencilVandermonde b * Matrix.diagonal b * (pencilVandermonde b)⁻¹ := by
  have hBase : IsUnit (pencilBaseMatrix π b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_pencilBaseMatrix hπ hb)
  have hV : IsUnit (pencilVandermonde b).det := det_pencilVandermonde_isUnit hb
  have hmul :
      pencilVandermonde b * Matrix.diagonal b * (pencilVandermonde b)⁻¹ *
          pencilBaseMatrix π b =
        pencilShiftMatrix π b := by
    rw [pencilBaseMatrix_eq_vandermonde, pencilShiftMatrix_eq_vandermonde]
    calc
      pencilVandermonde b * Matrix.diagonal b * (pencilVandermonde b)⁻¹ *
          (pencilVandermonde b * Matrix.diagonal π * (pencilVandermonde b)ᵀ)
          = pencilVandermonde b * Matrix.diagonal b *
              ((pencilVandermonde b)⁻¹ * pencilVandermonde b) *
              Matrix.diagonal π * (pencilVandermonde b)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = pencilVandermonde b * (Matrix.diagonal b * Matrix.diagonal π) *
            (pencilVandermonde b)ᵀ := by
            rw [Matrix.nonsing_inv_mul _ hV]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = pencilVandermonde b * Matrix.diagonal (fun k ↦ π k * b k) *
            (pencilVandermonde b)ᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp_rw [mul_comm]
  calc
    pencilShiftMatrix π b * (pencilBaseMatrix π b)⁻¹
        = (pencilVandermonde b * Matrix.diagonal b * (pencilVandermonde b)⁻¹ *
            pencilBaseMatrix π b) * (pencilBaseMatrix π b)⁻¹ := by
          rw [hmul]
    _ = pencilVandermonde b * Matrix.diagonal b * (pencilVandermonde b)⁻¹ :=
          Matrix.mul_nonsing_inv_cancel_right _ _ hBase

/-- Characteristic polynomial of the matrix pencil `C' * C⁻¹`. -/
theorem charpoly_pencilShiftMatrix_mul_inv {K : ℕ} {π b : Fin K → ℝ}
    (hπ : ∀ k, π k ≠ 0) (hb : Function.Injective b) :
    (pencilShiftMatrix π b * (pencilBaseMatrix π b)⁻¹).charpoly =
      ∏ k : Fin K, (Polynomial.X - Polynomial.C (b k)) := by
  have hV : IsUnit (pencilVandermonde b).det := det_pencilVandermonde_isUnit hb
  rw [pencilShiftMatrix_mul_inv hπ hb,
    Matrix.charpoly_mul_comm (pencilVandermonde b * Matrix.diagonal b) (pencilVandermonde b)⁻¹,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV, Matrix.one_mul, Matrix.charpoly_diagonal]

/-- The `k`-th column `(b_k ^ j)_j` of `pencilVandermonde b` is an eigenvector of `C' * C⁻¹`
with eigenvalue `b_k`. -/
theorem pencilShiftMatrix_mul_inv_mulVec_eigenvector {K : ℕ} {π b : Fin K → ℝ}
    (hπ : ∀ k, π k ≠ 0) (hb : Function.Injective b) (k : Fin K) :
    (pencilShiftMatrix π b * (pencilBaseMatrix π b)⁻¹) *ᵥ (fun j : Fin K ↦ b k ^ (j : ℕ)) =
      b k • (fun j : Fin K ↦ b k ^ (j : ℕ)) := by
  have hV : IsUnit (pencilVandermonde b).det := det_pencilVandermonde_isUnit hb
  have hcol : (fun j : Fin K ↦ b k ^ (j : ℕ)) = pencilVandermonde b *ᵥ Pi.single k (1 : ℝ) := by
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [pencilShiftMatrix_mul_inv hπ hb, hcol]
  calc
    (pencilVandermonde b * Matrix.diagonal b * (pencilVandermonde b)⁻¹) *ᵥ
        (pencilVandermonde b *ᵥ Pi.single k (1 : ℝ))
        = (pencilVandermonde b * Matrix.diagonal b * (pencilVandermonde b)⁻¹ *
            pencilVandermonde b) *ᵥ Pi.single k (1 : ℝ) :=
          Matrix.mulVec_mulVec _ _ _
    _ = (pencilVandermonde b * Matrix.diagonal b) *ᵥ Pi.single k (1 : ℝ) := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV, Matrix.mul_one]
    _ = pencilVandermonde b *ᵥ (Matrix.diagonal b *ᵥ Pi.single k (1 : ℝ)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = b k • (pencilVandermonde b *ᵥ Pi.single k (1 : ℝ)) := by
          have hsingle : Pi.single k (b k) = b k • Pi.single k (1 : ℝ) := by
            ext i
            simp [Pi.single_apply]
          rw [Matrix.diagonal_mulVec_single, mul_one, hsingle, Matrix.mulVec_smul]

private lemma hasEigenvalue_conj_diagonal {K : ℕ} {V : Matrix (Fin K) (Fin K) ℝ}
    (hV : IsUnit V.det) (d : Fin K → ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (V * Matrix.diagonal d * V⁻¹)) μ ↔
      ∃ k : Fin K, d k = μ := by
  rw [← hasEigenvalue_toLin'_diagonal_iff d]
  constructor
  · intro h
    obtain ⟨v, hv_mem, hv_ne⟩ := h.exists_hasEigenvector
    have hv_apply : (V * Matrix.diagonal d * V⁻¹) *ᵥ v = μ • v :=
      (Module.End.mem_genEigenspace_one).mp hv_mem
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := V⁻¹ *ᵥ v) ⟨?_, ?_⟩
    · rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply]
      calc
        Matrix.diagonal d *ᵥ (V⁻¹ *ᵥ v)
            = (V⁻¹ * V) *ᵥ (Matrix.diagonal d *ᵥ (V⁻¹ *ᵥ v)) := by
              rw [Matrix.nonsing_inv_mul _ hV, Matrix.one_mulVec]
        _ = V⁻¹ *ᵥ ((V * Matrix.diagonal d * V⁻¹) *ᵥ v) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = V⁻¹ *ᵥ (μ • v) := by rw [hv_apply]
        _ = μ • (V⁻¹ *ᵥ v) := Matrix.mulVec_smul _ _ _
    · intro hw
      apply hv_ne
      calc
        v = (V * V⁻¹) *ᵥ v := by rw [Matrix.mul_nonsing_inv _ hV, Matrix.one_mulVec]
        _ = V *ᵥ (V⁻¹ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = V *ᵥ 0 := by rw [hw]
        _ = 0 := Matrix.mulVec_zero _
  · intro h
    obtain ⟨w, hw_mem, hw_ne⟩ := h.exists_hasEigenvector
    have hw_apply : Matrix.diagonal d *ᵥ w = μ • w :=
      (Module.End.mem_genEigenspace_one).mp hw_mem
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := V *ᵥ w) ⟨?_, ?_⟩
    · rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply]
      calc
        (V * Matrix.diagonal d * V⁻¹) *ᵥ (V *ᵥ w)
            = V *ᵥ (Matrix.diagonal d *ᵥ ((V⁻¹ * V) *ᵥ w)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = V *ᵥ (Matrix.diagonal d *ᵥ w) := by
              rw [Matrix.nonsing_inv_mul _ hV, Matrix.one_mulVec]
        _ = V *ᵥ (μ • w) := by rw [hw_apply]
        _ = μ • (V *ᵥ w) := Matrix.mulVec_smul _ _ _
    · intro hv
      apply hw_ne
      calc
        w = (V⁻¹ * V) *ᵥ w := by rw [Matrix.nonsing_inv_mul _ hV, Matrix.one_mulVec]
        _ = V⁻¹ *ᵥ (V *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = V⁻¹ *ᵥ 0 := by rw [hv]
        _ = 0 := Matrix.mulVec_zero _

/-- The eigenvalues of `C' * C⁻¹` are precisely the mixture parameters `b k`. -/
theorem hasEigenvalue_pencilShiftMatrix_mul_inv_iff {K : ℕ} {π b : Fin K → ℝ}
    (hπ : ∀ k, π k ≠ 0) (hb : Function.Injective b) (μ : ℝ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' (pencilShiftMatrix π b * (pencilBaseMatrix π b)⁻¹)) μ ↔
      ∃ k : Fin K, b k = μ := by
  rw [pencilShiftMatrix_mul_inv hπ hb]
  exact hasEigenvalue_conj_diagonal (det_pencilVandermonde_isUnit hb) b μ

/-- Linear system `V *ᵥ π = (mixtureMoment π b j)_{j < K}` relating weights and moments. -/
theorem pencilVandermonde_mulVec_weights {K : ℕ} (π b : Fin K → ℝ) :
    pencilVandermonde b *ᵥ π = fun j : Fin K ↦ mixtureMoment π b j.1 := by
  ext j
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Weight recovery `π = V⁻¹ *ᵥ (mixtureMoment π b j)_{j < K}` when `b` is injective. -/
theorem recover_weights_from_moments {K : ℕ} (π : Fin K → ℝ) {b : Fin K → ℝ}
    (hb : Function.Injective b) :
    (pencilVandermonde b)⁻¹ *ᵥ (fun j : Fin K ↦ mixtureMoment π b j.1) = π := by
  have hV : IsUnit (pencilVandermonde b).det := det_pencilVandermonde_isUnit hb
  rw [← pencilVandermonde_mulVec_weights π b, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hV, Matrix.one_mulVec]

/-- Identifiability of `(π, b)` from the first `2K` moments `0 .. 2K - 1`: when all weights are
nonzero and the parameters `b` are pairwise distinct, `(π, b)` is uniquely determined up to a
unique permutation `σ : Equiv.Perm (Fin K)`. -/
theorem mixture_identifiable_of_moments {K : ℕ} {π₁ π₂ b₁ b₂ : Fin K → ℝ}
    (hπ₁ : ∀ k, π₁ k ≠ 0) (hπ₂ : ∀ k, π₂ k ≠ 0)
    (hb₁ : Function.Injective b₁) (hb₂ : Function.Injective b₂)
    (hm : ∀ r < 2 * K, mixtureMoment π₁ b₁ r = mixtureMoment π₂ b₂ r) :
    ∃! σ : Equiv.Perm (Fin K), (∀ k, b₂ (σ k) = b₁ k) ∧ (∀ k, π₂ (σ k) = π₁ k) := by
  have hBase : pencilBaseMatrix π₁ b₁ = pencilBaseMatrix π₂ b₂ := by
    ext i j
    exact hm (i.1 + j.1) (by omega)
  have hShift : pencilShiftMatrix π₁ b₁ = pencilShiftMatrix π₂ b₂ := by
    ext i j
    exact hm (i.1 + j.1 + 1) (by omega)
  have hchar :
      (∏ k : Fin K, (Polynomial.X - Polynomial.C (b₁ k))) =
        ∏ k : Fin K, (Polynomial.X - Polynomial.C (b₂ k)) := by
    rw [← charpoly_pencilShiftMatrix_mul_inv hπ₁ hb₁,
      ← charpoly_pencilShiftMatrix_mul_inv hπ₂ hb₂, hBase, hShift]
  have hex : ∀ k : Fin K, ∃ k' : Fin K, b₂ k' = b₁ k := by
    intro k
    have heval := congr_arg (Polynomial.eval (b₁ k)) hchar
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at heval
    have hzero : (∏ x : Fin K, (b₁ k - b₁ x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (b₁ k))
    rw [hzero, eq_comm, Finset.prod_eq_zero_iff] at heval
    obtain ⟨k', _, hk'⟩ := heval
    exact ⟨k', (sub_eq_zero.mp hk').symm⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    apply hb₁
    rw [← hf k₁, ← hf k₂, h]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let σ : Equiv.Perm (Fin K) := Equiv.ofBijective f hf_bij
  have hσ_b : ∀ k : Fin K, b₂ (σ k) = b₁ k := fun k ↦ hf k
  have hσ_π : ∀ k : Fin K, π₂ (σ k) = π₁ k := by
    have hvec :
        pencilVandermonde b₁ *ᵥ (π₂ ∘ σ) =
          fun j : Fin K ↦ mixtureMoment π₁ b₁ j.1 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, pencilVandermonde_apply, Function.comp_apply]
      calc
        ∑ k : Fin K, b₁ k ^ (j : ℕ) * π₂ (σ k)
            = ∑ k : Fin K, b₂ (σ k) ^ (j : ℕ) * π₂ (σ k) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hσ_b k]
        _ = ∑ k' : Fin K, b₂ k' ^ (j : ℕ) * π₂ k' :=
              Fintype.sum_equiv σ _ _ fun _ ↦ rfl
        _ = mixtureMoment π₂ b₂ j.1 := by
              simp only [mixtureMoment_apply]
              refine Finset.sum_congr rfl fun k' _ ↦ mul_comm _ _
        _ = mixtureMoment π₁ b₁ j.1 := (hm j.1 (by omega)).symm
    have hV₁ : IsUnit (pencilVandermonde b₁).det := det_pencilVandermonde_isUnit hb₁
    have hrec : π₂ ∘ σ = π₁ := by
      calc
        π₂ ∘ σ = ((pencilVandermonde b₁)⁻¹ * pencilVandermonde b₁) *ᵥ (π₂ ∘ σ) := by
              rw [Matrix.nonsing_inv_mul _ hV₁, Matrix.one_mulVec]
        _ = (pencilVandermonde b₁)⁻¹ *ᵥ (pencilVandermonde b₁ *ᵥ (π₂ ∘ σ)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = (pencilVandermonde b₁)⁻¹ *ᵥ (fun j : Fin K ↦ mixtureMoment π₁ b₁ j.1) := by
              rw [hvec]
        _ = π₁ := recover_weights_from_moments π₁ hb₁
    exact congr_fun hrec
  refine ⟨σ, ⟨hσ_b, hσ_π⟩, ?_⟩
  rintro σ' ⟨hσ'_b, _⟩
  exact Equiv.ext fun k ↦ hb₂ ((hσ'_b k).trans (hσ_b k).symm)

end ClassicalPencil

/-! ### SBM star pencil and degree-weight identifiability -/

section StarPencil

/-- Star Hankel base matrix `C_o` with `(i, j)`-entry equal to the SBM homomorphism density of
the `(i + j)`-edge star `starPattern (i + j)`. -/
def starBaseMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ sbmHomDensity π B hB (starPattern (i.1 + j.1))

/-- Definitional unfolding of `starBaseMatrix`. -/
theorem starBaseMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) :
    starBaseMatrix π B hB =
      Matrix.of fun i j ↦ sbmHomDensity π B hB (starPattern (i.1 + j.1)) := (rfl)

/-- Entrywise evaluation of `starBaseMatrix`. -/
@[simp]
theorem starBaseMatrix_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (i j : Fin K) :
    starBaseMatrix π B hB i j = sbmHomDensity π B hB (starPattern (i.1 + j.1)) := (rfl)

/-- Star Hankel shifted matrix `C^d` with `(i, j)`-entry equal to the SBM homomorphism density of
the `(i + j + 1)`-edge star `starPattern (i + j + 1)`. -/
def starShiftMatrix {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ sbmHomDensity π B hB (starPattern (i.1 + j.1 + 1))

/-- Definitional unfolding of `starShiftMatrix`. -/
theorem starShiftMatrix_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) :
    starShiftMatrix π B hB =
      Matrix.of fun i j ↦ sbmHomDensity π B hB (starPattern (i.1 + j.1 + 1)) := (rfl)

/-- Entrywise evaluation of `starShiftMatrix`. -/
@[simp]
theorem starShiftMatrix_apply {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (i j : Fin K) :
    starShiftMatrix π B hB i j = sbmHomDensity π B hB (starPattern (i.1 + j.1 + 1)) := (rfl)

/-- `starBaseMatrix π B hB` equals the classical Hankel base matrix `pencilBaseMatrix` evaluated
at the normalized block degrees `blockDegree π B`. -/
theorem starBaseMatrix_eq_pencilBaseMatrix {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) :
    starBaseMatrix π B hB = pencilBaseMatrix π (blockDegree π B) := by
  ext i j
  simp [sbmHomDensity_starPattern]

/-- `starShiftMatrix π B hB` equals the classical shifted Hankel matrix `pencilShiftMatrix`
evaluated at the normalized block degrees `blockDegree π B`. -/
theorem starShiftMatrix_eq_pencilShiftMatrix {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) :
    starShiftMatrix π B hB = pencilShiftMatrix π (blockDegree π B) := by
  ext i j
  simp [sbmHomDensity_starPattern]

/-- Gluing-algebra form of `starBaseMatrix`: entry `(i, j)` equals the `π`-weighted dot product
of the Hadamard product of singly-rooted star density vectors for `starPattern i.1` and
`starPattern j.1`. -/
theorem starBaseMatrix_apply_eq_unroot_glue {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (i j : Fin K) :
    starBaseMatrix π B hB i j =
      π ⬝ᵥ fun k ↦ singlyRootedDensity π B hB (starPattern i.1) 0 k *
        singlyRootedDensity π B hB (starPattern j.1) 0 k := by
  simp only [starBaseMatrix_apply, sbmHomDensity_starPattern, dotProduct,
    singlyRootedDensity_starPattern, ← pow_add]

/-- Gluing-algebra form of `starShiftMatrix`: entry `(i, j)` equals the `π`-weighted dot product
of the Hadamard product of singly-rooted star density vectors for `starPattern i.1`,
`starPattern j.1`, and `starPattern 1`. -/
theorem starShiftMatrix_apply_eq_unroot_glue {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) (i j : Fin K) :
    starShiftMatrix π B hB i j =
      π ⬝ᵥ fun k ↦ singlyRootedDensity π B hB (starPattern i.1) 0 k *
        singlyRootedDensity π B hB (starPattern j.1) 0 k *
        singlyRootedDensity π B hB (starPattern 1) 0 k := by
  simp only [starShiftMatrix_apply, sbmHomDensity_starPattern, dotProduct,
    singlyRootedDensity_starPattern, pow_add, pow_one, mul_assoc]

/-- Vandermonde factorization `C_o = V * diagonal π * Vᵀ` for the SBM star base matrix. -/
theorem starBaseMatrix_eq_vandermonde {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) :
    starBaseMatrix π B hB =
      pencilVandermonde (blockDegree π B) * Matrix.diagonal π *
        (pencilVandermonde (blockDegree π B))ᵀ := by
  rw [starBaseMatrix_eq_pencilBaseMatrix, pencilBaseMatrix_eq_vandermonde]

/-- Vandermonde factorization `C^d = V * diagonal (π * d) * Vᵀ` for the SBM star shifted
matrix. -/
theorem starShiftMatrix_eq_vandermonde {K : ℕ} (π : Fin K → ℝ)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) :
    starShiftMatrix π B hB =
      pencilVandermonde (blockDegree π B) *
        Matrix.diagonal (fun k ↦ π k * blockDegree π B k) *
        (pencilVandermonde (blockDegree π B))ᵀ := by
  rw [starShiftMatrix_eq_pencilShiftMatrix, pencilShiftMatrix_eq_vandermonde]

/-- Invertibility of the SBM star base matrix `C_o` when all block weights are nonzero and the
normalized block degrees are distinct. -/
theorem isUnit_starBaseMatrix {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm)
    (hπ : ∀ k, π k ≠ 0) (hd : Function.Injective (blockDegree π B)) :
    IsUnit (starBaseMatrix π B hB) := by
  rw [starBaseMatrix_eq_pencilBaseMatrix]
  exact isUnit_pencilBaseMatrix hπ hd

/-- Invertibility of the SBM star shifted matrix `C^d` when all block weights and normalized
block degrees are nonzero and the normalized block degrees are distinct. -/
theorem isUnit_starShiftMatrix {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm)
    (hπ : ∀ k, π k ≠ 0) (hd : Function.Injective (blockDegree π B))
    (hd₀ : ∀ k, blockDegree π B k ≠ 0) :
    IsUnit (starShiftMatrix π B hB) := by
  rw [starShiftMatrix_eq_pencilShiftMatrix]
  exact isUnit_pencilShiftMatrix hπ hd hd₀

/-- Spectral diagonalization `C^d * C_o⁻¹ = V * diagonal d * V⁻¹` of the SBM star pencil. -/
theorem starPencil_eq_conj_diagonal {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm)
    (hπ : ∀ k, π k ≠ 0) (hd : Function.Injective (blockDegree π B)) :
    starShiftMatrix π B hB * (starBaseMatrix π B hB)⁻¹ =
      pencilVandermonde (blockDegree π B) * Matrix.diagonal (blockDegree π B) *
        (pencilVandermonde (blockDegree π B))⁻¹ := by
  rw [starShiftMatrix_eq_pencilShiftMatrix, starBaseMatrix_eq_pencilBaseMatrix,
    pencilShiftMatrix_mul_inv hπ hd]

/-- Characteristic polynomial of the SBM star pencil `C^d * C_o⁻¹`. -/
theorem charpoly_starPencil {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm)
    (hπ : ∀ k, π k ≠ 0) (hd : Function.Injective (blockDegree π B)) :
    (starShiftMatrix π B hB * (starBaseMatrix π B hB)⁻¹).charpoly =
      ∏ k : Fin K, (Polynomial.X - Polynomial.C (blockDegree π B k)) := by
  rw [starShiftMatrix_eq_pencilShiftMatrix, starBaseMatrix_eq_pencilBaseMatrix,
    charpoly_pencilShiftMatrix_mul_inv hπ hd]

/-- The eigenvalues of `C^d * C_o⁻¹` are precisely the normalized block degrees `blockDegree π B k`.
-/
theorem hasEigenvalue_starPencil_iff {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm)
    (hπ : ∀ k, π k ≠ 0) (hd : Function.Injective (blockDegree π B)) (μ : ℝ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' (starShiftMatrix π B hB * (starBaseMatrix π B hB)⁻¹)) μ ↔
      ∃ k : Fin K, blockDegree π B k = μ := by
  rw [starShiftMatrix_eq_pencilShiftMatrix, starBaseMatrix_eq_pencilBaseMatrix,
    hasEigenvalue_pencilShiftMatrix_mul_inv_iff hπ hd μ]

/-- Eigenvector relation for the SBM star pencil `C^d * C_o⁻¹` at block `k`. -/
theorem starPencil_mulVec_eigenvector {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm)
    (hπ : ∀ k, π k ≠ 0) (hd : Function.Injective (blockDegree π B)) (k : Fin K) :
    (starShiftMatrix π B hB * (starBaseMatrix π B hB)⁻¹) *ᵥ
        (fun j : Fin K ↦ blockDegree π B k ^ (j : ℕ)) =
      blockDegree π B k • (fun j : Fin K ↦ blockDegree π B k ^ (j : ℕ)) := by
  rw [starShiftMatrix_eq_pencilShiftMatrix, starBaseMatrix_eq_pencilBaseMatrix]
  exact pencilShiftMatrix_mul_inv_mulVec_eigenvector hπ hd k

/-- Recovery of the block weights `π` from the first `K` star densities via `V⁻¹`. -/
theorem starPencil_recover_weights {K : ℕ} (π : Fin K → ℝ)
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm)
    (hd : Function.Injective (blockDegree π B)) :
    (pencilVandermonde (blockDegree π B))⁻¹ *ᵥ
        (fun j : Fin K ↦ sbmHomDensity π B hB (starPattern j.1)) = π := by
  have hmom : (fun j : Fin K ↦ sbmHomDensity π B hB (starPattern j.1)) =
      fun j : Fin K ↦ mixtureMoment π (blockDegree π B) j.1 := by
    ext j
    simp [sbmHomDensity_starPattern]
  rw [hmom]
  exact recover_weights_from_moments π hd

/-- Star densities up to `2K - 1` edges uniquely determine the normalized block degrees and block
weights of a degree-separated SBM with nonzero block weights up to a unique block permutation. -/
theorem starDensities_determine_degrees_and_weights {K : ℕ} {π₁ π₂ : Fin K → ℝ}
    {B₁ B₂ : Matrix (Fin K) (Fin K) ℝ} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm)
    (hπ₁ : ∀ k, π₁ k ≠ 0) (hπ₂ : ∀ k, π₂ k ≠ 0)
    (hπ₁_sum : ∑ k, π₁ k = 1) (hπ₂_sum : ∑ k, π₂ k = 1)
    (hd₁ : Function.Injective (blockDegree π₁ B₁))
    (hd₂ : Function.Injective (blockDegree π₂ B₂))
    (hstars : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * K - 1 →
      sbmHomDensity π₁ B₁ hB₁ (starPattern r) = sbmHomDensity π₂ B₂ hB₂ (starPattern r)) :
    ∃! σ : Equiv.Perm (Fin K),
      (∀ k, blockDegree π₂ B₂ (σ k) = blockDegree π₁ B₁ k) ∧ (∀ k, π₂ (σ k) = π₁ k) := by
  refine mixture_identifiable_of_moments hπ₁ hπ₂ hd₁ hd₂ fun r hr ↦ ?_
  simp only [mixtureMoment_apply]
  rw [← sbmHomDensity_starPattern π₁ B₁ hB₁ r, ← sbmHomDensity_starPattern π₂ B₂ hB₂ r]
  rcases r with _ | r
  · simp [hπ₁_sum, hπ₂_sum]
  · exact hstars (r + 1) (by omega) (by omega)

/-- Reversed matrix pencil identity: when all block weights and normalized block degrees are
nonzero and degrees are distinct, `C_o * (C^d)⁻¹` is conjugate to
`diagonal (fun k ↦ (blockDegree π B k)⁻¹)`, so its eigenvalues are the reciprocal degrees
`(blockDegree π B k)⁻¹` rather than `blockDegree π B k`. -/
theorem starBaseMatrix_mul_starShiftMatrix_inv_eq_conj_inv {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm)
    (hπ : ∀ k, π k ≠ 0) (hd : Function.Injective (blockDegree π B))
    (hd₀ : ∀ k, blockDegree π B k ≠ 0) :
    starBaseMatrix π B hB * (starShiftMatrix π B hB)⁻¹ =
      pencilVandermonde (blockDegree π B) *
        Matrix.diagonal (fun k ↦ (blockDegree π B k)⁻¹) *
        (pencilVandermonde (blockDegree π B))⁻¹ := by
  rw [starBaseMatrix_eq_pencilBaseMatrix, starShiftMatrix_eq_pencilShiftMatrix]
  set d := blockDegree π B
  have hV : IsUnit (pencilVandermonde d).det := det_pencilVandermonde_isUnit hd
  have hShift : IsUnit (pencilShiftMatrix π d).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_pencilShiftMatrix hπ hd hd₀)
  have hdiag :
      Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.diagonal (fun k ↦ π k * d k) =
        Matrix.diagonal π := by
    rw [Matrix.diagonal_mul_diagonal]
    ext k j
    by_cases h : k = j
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      rw [mul_left_comm, inv_mul_cancel₀ (hd₀ k), mul_one]
    · simp [h]
  have hmul :
      pencilVandermonde d * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (pencilVandermonde d)⁻¹ *
          pencilShiftMatrix π d =
        pencilBaseMatrix π d := by
    rw [pencilShiftMatrix_eq_vandermonde, pencilBaseMatrix_eq_vandermonde]
    calc
      pencilVandermonde d * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (pencilVandermonde d)⁻¹ *
          (pencilVandermonde d * Matrix.diagonal (fun k ↦ π k * d k) * (pencilVandermonde d)ᵀ)
          = pencilVandermonde d * Matrix.diagonal (fun k ↦ (d k)⁻¹) *
              ((pencilVandermonde d)⁻¹ * pencilVandermonde d) *
              Matrix.diagonal (fun k ↦ π k * d k) * (pencilVandermonde d)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = pencilVandermonde d *
            (Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.diagonal (fun k ↦ π k * d k)) *
            (pencilVandermonde d)ᵀ := by
            rw [Matrix.nonsing_inv_mul _ hV]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = pencilVandermonde d * Matrix.diagonal π * (pencilVandermonde d)ᵀ := by
            rw [hdiag]
  calc
    pencilBaseMatrix π d * (pencilShiftMatrix π d)⁻¹
        = (pencilVandermonde d * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (pencilVandermonde d)⁻¹ *
            pencilShiftMatrix π d) * (pencilShiftMatrix π d)⁻¹ := by
          rw [hmul]
    _ = pencilVandermonde d * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (pencilVandermonde d)⁻¹ :=
          Matrix.mul_nonsing_inv_cancel_right _ _ hShift

/-- Eigenvalue characterization for the reversed product `C_o * (C^d)⁻¹`. -/
theorem hasEigenvalue_starBaseMatrix_mul_starShiftMatrix_inv_iff {K : ℕ} {π : Fin K → ℝ}
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.IsSymm)
    (hπ : ∀ k, π k ≠ 0) (hd : Function.Injective (blockDegree π B))
    (hd₀ : ∀ k, blockDegree π B k ≠ 0) (μ : ℝ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' (starBaseMatrix π B hB * (starShiftMatrix π B hB)⁻¹)) μ ↔
      ∃ k : Fin K, (blockDegree π B k)⁻¹ = μ := by
  rw [starBaseMatrix_mul_starShiftMatrix_inv_eq_conj_inv hB hπ hd hd₀]
  exact hasEigenvalue_conj_diagonal (det_pencilVandermonde_isUnit hd)
    (fun k ↦ (blockDegree π B k)⁻¹) μ

end StarPencil

end Papers.arxiv_2402_00188
