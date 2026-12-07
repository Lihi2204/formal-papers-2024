module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin J. Clark, Pietro Paparella,
   "Polynomials that preserve nonnegative monomial matrices", arXiv:2401.01471,
   https://arxiv.org/abs/2401.01471v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Polynomial.Basic
public import PaperLib.Algebra.Polynomial.PolyaSzego
public import TauCeti.LinearAlgebra.Monomial

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Basic Properties for Monomial-Matrix-Preserving Polynomials

This module formalizes Sections 1 and 2 of Benjamin J. Clark and Pietro Paparella,
*Polynomials that preserve nonnegative monomial matrices* (`arXiv:2401.01471v1`), setting up the
classes $\mathscr{P}_n$ and $\mathscr{P}_n^{\mathrm{mon}}$, monomial matrices $\mathsf{GP}_n$,
cyclic permutation matrices $C_n$, fundamental monomial matrices $K_x = D_x C_n$, and the
$r \bmod n$-parts $p_{(r, n)}$ of a polynomial.

## Main declarations

* `Papers.arxiv_2401_01471.nonnegMatrixPreservingPolys`: the class $\mathscr{P}_n$ of real
  polynomials mapping entrywise nonnegative $n \times n$ matrices to entrywise nonnegative matrices.
* `Papers.arxiv_2401_01471.mem_nonnegMatrixPreservingPolys_one_iff_exists_sq`: the Pólya–Szegő
  characterization of $\mathscr{P}_1$.
* `Papers.arxiv_2401_01471.nonnegMatrixPreservingPolys_anti_succ`: monotonicity
  $\mathscr{P}_{k+1} \subseteq \mathscr{P}_k$.
* `Papers.arxiv_2401_01471.IsMonomialMatrix`,
  `Papers.arxiv_2401_01471.IsNonnegMonomialMatrix`,
  `Papers.arxiv_2401_01471.diagonalProd`,
  `Papers.arxiv_2401_01471.nonnegMonomialPreservingPolys`: monomial matrices $\mathsf{GP}_n$,
  diagonal determinant $\alpha_x = \det D_x$, and $\mathscr{P}_n^{\mathrm{mon}}$.
* `Papers.arxiv_2401_01471.cyclicPermMatrix`, `Papers.arxiv_2401_01471.fundamentalMonomial`:
  cyclic permutation matrix $C_n$ and fundamental monomial matrix $K_x = D_x C_n$.
* `Papers.arxiv_2401_01471.residueIndexSet`, `Papers.arxiv_2401_01471.residueModPart`,
  `Papers.arxiv_2401_01471.residueModPart_of_natDegree_lt`,
  `Papers.arxiv_2401_01471.sum_residueModPart_eq_self`: residue index sets
  $\mathcal{I}_{(m, n, r)}$ and $r \bmod n$-parts $p_{(r, n)}$.

## Source correspondence

* `monomialmatrices.tex` (`arXiv:2401.01471v1`, compiled lines
  1–302; lines 303–408 are commented out in the TeX source and excluded):
  - Section 1 (Introduction, lines 44–62): `nonnegMatrixPreservingPolys`,
    `hasNonnegCoeffs_mem_nonnegMatrixPreservingPolys`,
    `mem_nonnegMatrixPreservingPolys_one_iff`,
    `mem_nonnegMatrixPreservingPolys_one_iff_isPolyaSzego`,
    `mem_nonnegMatrixPreservingPolys_one_iff_exists_sq`,
    `nonnegMatrixPreservingPolys_anti_succ`, `nonnegMatrixPreservingPolys_anti`.
  - Section 2 (Notation, lines 69–102): `permAct`, `permMatrix_mulVec_eq_permAct`,
    `permMatrix_inv_eq_transpose`, `IsMonomialMatrix`, `IsNonnegMonomialMatrix`,
    `diagonalProd`, `det_diagonal_eq_diagonalProd`, `nonnegMonomialPreservingPolys`,
    `cyclicPermMatrix`, `cyclicPermMatrix_fin3_eq`, `fundamentalMonomial`,
    `fundamentalMonomial_fin3_eq`.
  - Definition 2.1 (Equation (3), lines 105–116):
    `residueIndexSet`, `residueModPart`, `coeff_residueModPart`.
  - Remark 2.2 (lines 119–128): `residueIndexSet_eq_empty_of_lt`,
    `residueModPart_of_natDegree_lt`.
  - Observation 2.3 (lines 131–135): `sum_residueModPart_eq_self`.

## Formalization Notes

None for Sections 1–2.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2401_01471

section NonnegPreservingPolys

/-- The set $\mathscr{P}_n$ of univariate real polynomials `p : ℝ[X]` such that `p(A) ≥ 0`
entrywise for every entrywise nonnegative `n × n` real matrix `A`. -/
def nonnegMatrixPreservingPolys (n : ℕ) : Set ℝ[X] :=
  {p : ℝ[X] | ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ A i j) →
    ∀ i j, 0 ≤ Polynomial.aeval A p i j}

/-- Characterization of membership in `nonnegMatrixPreservingPolys n`. -/
@[simp]
theorem mem_nonnegMatrixPreservingPolys_iff {n : ℕ} {p : ℝ[X]} :
    p ∈ nonnegMatrixPreservingPolys n ↔
      ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ A i j) →
        ∀ i j, 0 ≤ Polynomial.aeval A p i j := Iff.rfl

/-- For `n = 0`, every real polynomial preserves nonnegative `0 × 0` matrices vacuously. -/
theorem nonnegMatrixPreservingPolys_zero : nonnegMatrixPreservingPolys 0 = Set.univ := by
  ext p
  simp only [mem_nonnegMatrixPreservingPolys_iff, Set.mem_univ, iff_true]
  intro _ _ i
  exact Fin.elim0 i

/-- Every polynomial with entrywise nonnegative coefficients belongs to `mathscr{P}_n`. -/
theorem hasNonnegCoeffs_mem_nonnegMatrixPreservingPolys (n : ℕ) {p : ℝ[X]}
    (hp : ∀ k : ℕ, 0 ≤ p.coeff k) : p ∈ nonnegMatrixPreservingPolys n := by
  intro A hA i j
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (hp k) (Matrix.pow_apply_nonneg hA k i j)

private lemma aeval_fin1_apply (p : ℝ[X]) (A : Matrix (Fin 1) (Fin 1) ℝ) :
    Polynomial.aeval A p 0 0 = p.eval (A 0 0) := by
  have hpow : ∀ k : ℕ, (A ^ k) 0 0 = A 0 0 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, hpow k]

/-- A real polynomial belongs to `mathscr{P}_1` if and only if `0 ≤ p.eval t` for every `t ≥ 0`. -/
theorem mem_nonnegMatrixPreservingPolys_one_iff {p : ℝ[X]} :
    p ∈ nonnegMatrixPreservingPolys 1 ↔ ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t := by
  constructor
  · intro hp t ht
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ t
    have hA : ∀ i j, 0 ≤ A i j := fun _ _ ↦ ht
    have h00 := hp A hA 0 0
    rwa [aeval_fin1_apply] at h00
  · intro hp A hA i j
    rw [Fin.eq_zero i, Fin.eq_zero j, aeval_fin1_apply]
    exact hp (A 0 0) (hA 0 0)

/-- **Pólya–Szegő characterization of `mathscr{P}_1`**: `p ∈ mathscr{P}_1` if and only if `p`
admits a Pólya–Szegő representation. -/
theorem mem_nonnegMatrixPreservingPolys_one_iff_isPolyaSzego {p : ℝ[X]} :
    p ∈ nonnegMatrixPreservingPolys 1 ↔ PaperLib.Polynomial.IsPolyaSzego p :=
  mem_nonnegMatrixPreservingPolys_one_iff.trans
    PaperLib.Polynomial.isNonnegOnNonneg_iff_isPolyaSzego

/-- **Pólya–Szegő theorem on `mathscr{P}_1`**: `p ∈ mathscr{P}_1` if and only if
`p = (f₁ ^ 2 + f₂ ^ 2) + X * (g₁ ^ 2 + g₂ ^ 2)` for some `f₁, f₂, g₁, g₂ : ℝ[X]`. -/
theorem mem_nonnegMatrixPreservingPolys_one_iff_exists_sq {p : ℝ[X]} :
    p ∈ nonnegMatrixPreservingPolys 1 ↔
      ∃ f₁ f₂ g₁ g₂ : ℝ[X], p = (f₁ ^ 2 + f₂ ^ 2) + Polynomial.X * (g₁ ^ 2 + g₂ ^ 2) :=
  mem_nonnegMatrixPreservingPolys_one_iff_isPolyaSzego

private def embedZeroBorder {k : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun i j ↦
    if hi : i.val < k then
      if hj : j.val < k then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

private lemma embedZeroBorder_castSucc {k : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin k) (Fin k) R) (i j : Fin k) :
    embedZeroBorder A i.castSucc j.castSucc = A i j := by
  simp [embedZeroBorder, i.isLt, j.isLt]

private lemma embedZeroBorder_nonneg {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (i j : Fin (k + 1)) :
    0 ≤ embedZeroBorder A i j := by
  simp only [embedZeroBorder, Matrix.of_apply]
  split_ifs with hi hj
  · exact hA _ _
  · exact le_rfl
  · exact le_rfl

private lemma embedZeroBorder_pow_castSucc {k : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin k) (Fin k) R) (m : ℕ) (i j : Fin k) :
    (embedZeroBorder A ^ m) i.castSucc j.castSucc = (A ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    simp [Matrix.one_apply, Fin.castSucc_inj]
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast : (embedZeroBorder A ^ m) i.castSucc (Fin.last k) *
        embedZeroBorder A (Fin.last k) j.castSucc = 0 := by
      simp [embedZeroBorder]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ih i l, embedZeroBorder_castSucc]

/-- Monotonicity of matrix-preserving polynomial classes: `mathscr{P}_{k + 1} ⊆ mathscr{P}_k`. -/
theorem nonnegMatrixPreservingPolys_anti_succ (k : ℕ) :
    nonnegMatrixPreservingPolys (k + 1) ⊆ nonnegMatrixPreservingPolys k := by
  intro p hp A hA i j
  have hB := hp (embedZeroBorder A) (embedZeroBorder_nonneg A hA) i.castSucc j.castSucc
  have heq : Polynomial.aeval (embedZeroBorder A) p i.castSucc j.castSucc =
      Polynomial.aeval A p i j := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_apply,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      embedZeroBorder_pow_castSucc]
  rwa [heq] at hB

/-- Monotonicity of `mathscr{P}_n`: if `k ≤ n`, then `mathscr{P}_n ⊆ mathscr{P}_k`. -/
theorem nonnegMatrixPreservingPolys_anti {k n : ℕ} (hkn : k ≤ n) :
    nonnegMatrixPreservingPolys n ⊆ nonnegMatrixPreservingPolys k := by
  induction hkn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact (nonnegMatrixPreservingPolys_anti_succ _).trans ih

end NonnegPreservingPolys

section MonomialDefinitions

/-- Action of a permutation `σ : Equiv.Perm (Fin n)` on a vector `x : Fin n → α`, given by
`(permAct σ x) i = x (σ i)`. -/
def permAct {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n)) (x : Fin n → α) : Fin n → α :=
  x ∘ σ

@[simp]
theorem permAct_apply {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n)) (x : Fin n → α) (i : Fin n) :
    permAct σ x i = x (σ i) := by rfl

@[simp]
theorem permAct_one {n : ℕ} {α : Type*} (x : Fin n → α) :
    permAct (1 : Equiv.Perm (Fin n)) x = x := by rfl

theorem permAct_mul {n : ℕ} {α : Type*} (σ τ : Equiv.Perm (Fin n)) (x : Fin n → α) :
    permAct (σ * τ) x = permAct τ (permAct σ x) := by rfl

/-- Multiplying a vector on the left by `σ.permMatrix R` yields `permAct σ x`. -/
theorem permMatrix_mulVec_eq_permAct {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (x : Fin n → R) :
    σ.permMatrix R *ᵥ x = permAct σ x :=
  Matrix.permMatrix_mulVec σ

/-- The inverse of a permutation matrix equals its transpose
(`(σ⁻¹).permMatrix R = (σ.permMatrix R)ᵀ`). -/
theorem permMatrix_inv_eq_transpose {n : ℕ} {R : Type*} [Zero R] [One R]
    (σ : Equiv.Perm (Fin n)) :
    (σ⁻¹).permMatrix R = (σ.permMatrix R)ᵀ :=
  (Matrix.transpose_permMatrix σ).symm

/-- Entry formula for a permutation matrix: `(σ.permMatrix R) i j = if σ i = j then 1 else 0`. -/
theorem permMatrix_apply_eq {n : ℕ} {R : Type*} [Zero R] [One R]
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_def, Option.some.injEq]

/-- A square matrix `A : Matrix (Fin n) (Fin n) R` is a *monomial matrix* (generalized permutation
matrix, $\mathsf{GP}_n$) if `A = Matrix.diagonal x * σ.permMatrix R` for some invertible diagonal
entries `x : Fin n → R` (`∀ i, IsUnit (x i)`) and permutation `σ : Equiv.Perm (Fin n)`. -/
def IsMonomialMatrix {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (x : Fin n → R) (σ : Equiv.Perm (Fin n)),
    (∀ i, IsUnit (x i)) ∧ A = Matrix.diagonal x * σ.permMatrix R

theorem isMonomialMatrix_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    IsMonomialMatrix A =
      (∃ (x : Fin n → R) (σ : Equiv.Perm (Fin n)),
        (∀ i, IsUnit (x i)) ∧ A = Matrix.diagonal x * σ.permMatrix R) := by rfl

@[simp]
theorem isMonomialMatrix_iff {n : ℕ} {R : Type*} [CommRing R] {A : Matrix (Fin n) (Fin n) R} :
    IsMonomialMatrix A ↔
      ∃ (x : Fin n → R) (σ : Equiv.Perm (Fin n)),
        (∀ i, IsUnit (x i)) ∧ A = Matrix.diagonal x * σ.permMatrix R := Iff.rfl

/-- Over a field `K`, `A` is a monomial matrix if and only if
`A = Matrix.diagonal x * σ.permMatrix K` with `∀ i, x i ≠ 0`. -/
theorem isMonomialMatrix_iff_field {n : ℕ} {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K} :
    IsMonomialMatrix A ↔
      ∃ (x : Fin n → K) (σ : Equiv.Perm (Fin n)),
        (∀ i, x i ≠ 0) ∧ A = Matrix.diagonal x * σ.permMatrix K := by
  simp only [isMonomialMatrix_iff, isUnit_iff_ne_zero]

/-- **TauCeti Bridge**: every monomial matrix `A : Matrix (Fin n) (Fin n) R` induces an element of
`TauCeti.monomialGroup R (Fin n)`. -/
theorem IsMonomialMatrix.exists_mem_monomialGroup {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsMonomialMatrix A) :
    ∃ f ∈ TauCeti.monomialGroup R (Fin n), Matrix.toLin' A = f.toLinearMap := by
  rcases hA with ⟨x, σ, hx, rfl⟩
  let u : Fin n → Rˣ := fun j ↦ (hx (σ⁻¹ j)).unit
  refine ⟨TauCeti.monomialEquiv u σ⁻¹, TauCeti.monomialEquiv_mem_monomialGroup u σ⁻¹, ?_⟩
  apply LinearMap.toMatrix'.injective
  rw [LinearMap.toMatrix'_toLin']
  ext i j
  rw [TauCeti.toMatrix'_monomialEquiv, Matrix.diagonal_mul, permMatrix_apply_eq,
    mul_ite, mul_one, mul_zero]
  by_cases h : σ i = j
  · subst h
    have hinv : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
    simp [u, hinv]
  · have hinv : Equiv.symm σ j ≠ i := fun h1 ↦ h (by rw [← h1]; exact σ.apply_symm_apply j)
    simp [h, hinv]

/-- A square matrix `A : Matrix (Fin n) (Fin n) R` over an ordered commutative ring `R` is a
*nonnegative monomial matrix* if `A = Matrix.diagonal x * σ.permMatrix R` for some invertible
nonnegative diagonal entries `x : Fin n → R` (`∀ i, IsUnit (x i)` and `∀ i, 0 ≤ x i`) and
permutation `σ : Equiv.Perm (Fin n)` (equivalently, `IsMonomialMatrix A` and `∀ i j, 0 ≤ A i j`).
-/
def IsNonnegMonomialMatrix {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (x : Fin n → R) (σ : Equiv.Perm (Fin n)),
    (∀ i, IsUnit (x i)) ∧ (∀ i, 0 ≤ x i) ∧ A = Matrix.diagonal x * σ.permMatrix R

theorem isNonnegMonomialMatrix_def {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    (A : Matrix (Fin n) (Fin n) R) :
    IsNonnegMonomialMatrix A =
      (∃ (x : Fin n → R) (σ : Equiv.Perm (Fin n)),
        (∀ i, IsUnit (x i)) ∧ (∀ i, 0 ≤ x i) ∧ A = Matrix.diagonal x * σ.permMatrix R) := by rfl

@[simp]
theorem isNonnegMonomialMatrix_iff {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} :
    IsNonnegMonomialMatrix A ↔
      ∃ (x : Fin n → R) (σ : Equiv.Perm (Fin n)),
        (∀ i, IsUnit (x i)) ∧ (∀ i, 0 ≤ x i) ∧ A = Matrix.diagonal x * σ.permMatrix R := Iff.rfl

/-- Every nonnegative monomial matrix is a monomial matrix. -/
theorem IsNonnegMonomialMatrix.isMonomialMatrix {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsNonnegMonomialMatrix A) :
    IsMonomialMatrix A := by
  rcases hA with ⟨x, σ, hx_unit, _, rfl⟩
  exact ⟨x, σ, hx_unit, rfl⟩

/-- Every nonnegative monomial matrix over a partially ordered commutative ring is entrywise
nonnegative. -/
theorem IsNonnegMonomialMatrix.nonneg {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsNonnegMonomialMatrix A) :
    ∀ i j, 0 ≤ A i j := by
  rcases hA with ⟨x, σ, _, hx, rfl⟩
  intro i j
  rw [Matrix.diagonal_mul, permMatrix_apply_eq, mul_ite, mul_one, mul_zero]
  split_ifs
  · exact hx i
  · exact le_rfl

/-- A matrix is a nonnegative monomial matrix if and only if it is a monomial matrix and
entrywise nonnegative. -/
theorem isNonnegMonomialMatrix_iff_isMonomialMatrix_and_nonneg {n : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] {A : Matrix (Fin n) (Fin n) R} :
    IsNonnegMonomialMatrix A ↔ IsMonomialMatrix A ∧ ∀ i j, 0 ≤ A i j := by
  constructor
  · intro hA
    exact ⟨hA.isMonomialMatrix, hA.nonneg⟩
  · rintro ⟨⟨x, σ, hx_unit, rfl⟩, hnonneg⟩
    refine ⟨x, σ, hx_unit, fun i ↦ ?_, rfl⟩
    have hi := hnonneg i (σ i)
    rwa [Matrix.diagonal_mul, permMatrix_apply_eq, ite_eq_left rfl, mul_one] at hi

/-- Over a partially ordered field `K` (such as `ℝ`), `A` is a nonnegative monomial matrix if and
only if `A = Matrix.diagonal x * σ.permMatrix K` with strictly positive diagonal entries
`∀ i, 0 < x i`. -/
theorem isNonnegMonomialMatrix_iff_pos {n : ℕ} {K : Type*} [Field K] [PartialOrder K]
    {A : Matrix (Fin n) (Fin n) K} :
    IsNonnegMonomialMatrix A ↔
      ∃ (x : Fin n → K) (σ : Equiv.Perm (Fin n)),
        (∀ i, 0 < x i) ∧ A = Matrix.diagonal x * σ.permMatrix K := by
  constructor
  · rintro ⟨x, σ, hx_unit, hx_nonneg, rfl⟩
    exact ⟨x, σ, fun i ↦ lt_of_le_of_ne (hx_nonneg i) (hx_unit i).ne_zero.symm, rfl⟩
  · rintro ⟨x, σ, hx_pos, rfl⟩
    exact ⟨x, σ, fun i ↦ (hx_pos i).ne'.isUnit, fun i ↦ (hx_pos i).le, rfl⟩

/-- The product $\alpha_x = \det D_x = \prod_{k=1}^n x_k$ of the entries of a vector
`x : Fin n → R`. -/
def diagonalProd {n : ℕ} {R : Type*} [CommMonoid R] (x : Fin n → R) : R :=
  ∏ k : Fin n, x k

theorem diagonalProd_def {n : ℕ} {R : Type*} [CommMonoid R] (x : Fin n → R) :
    diagonalProd x = ∏ k : Fin n, x k := by rfl

/-- $\alpha_x = \det D_x$ for any vector `x : Fin n → R` over a commutative ring `R`. -/
theorem det_diagonal_eq_diagonalProd {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    (Matrix.diagonal x).det = diagonalProd x :=
  Matrix.det_diagonal

/-- If every entry of `x : Fin n → R` is strictly positive, then `0 < diagonalProd x`. -/
theorem diagonalProd_pos_of_pos {n : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {x : Fin n → R} (hx : ∀ i, 0 < x i) :
    0 < diagonalProd x :=
  Finset.prod_pos fun i _ ↦ hx i

/-- If every entry of `x : Fin n → R` is nonnegative, then `0 ≤ diagonalProd x`. -/
theorem diagonalProd_nonneg_of_nonneg {n : ℕ} {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {x : Fin n → R} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ diagonalProd x :=
  Finset.prod_nonneg fun i _ ↦ hx i

/-- Permuting the entries of `x` leaves `diagonalProd x` invariant. -/
@[simp]
theorem diagonalProd_permAct {n : ℕ} {R : Type*} [CommMonoid R]
    (σ : Equiv.Perm (Fin n)) (x : Fin n → R) :
    diagonalProd (permAct σ x) = diagonalProd x :=
  Equiv.prod_comp σ x

/-- The set $\mathscr{P}_n^{\mathrm{mon}}$ of univariate real polynomials `p : ℝ[X]` such that
`p(A) ≥ 0` entrywise for every nonnegative `n × n` real monomial matrix `A`. -/
def nonnegMonomialPreservingPolys (n : ℕ) : Set ℝ[X] :=
  {p : ℝ[X] | ∀ A : Matrix (Fin n) (Fin n) ℝ, IsNonnegMonomialMatrix A →
    ∀ i j, 0 ≤ Polynomial.aeval A p i j}

@[simp]
theorem mem_nonnegMonomialPreservingPolys_iff {n : ℕ} {p : ℝ[X]} :
    p ∈ nonnegMonomialPreservingPolys n ↔
      ∀ A : Matrix (Fin n) (Fin n) ℝ, IsNonnegMonomialMatrix A →
        ∀ i j, 0 ≤ Polynomial.aeval A p i j := Iff.rfl

/-- Every polynomial preserving all nonnegative matrices preserves all nonnegative monomial
matrices: `mathscr{P}_n ⊆ mathscr{P}_n^{\mathrm{mon}}`. -/
theorem nonnegMatrixPreservingPolys_subset_nonnegMonomialPreservingPolys (n : ℕ) :
    nonnegMatrixPreservingPolys n ⊆ nonnegMonomialPreservingPolys n :=
  fun _ hp A hA ↦ hp A hA.nonneg

/-- The `n × n` cyclic permutation matrix $C_n$ corresponding to $\pi_n = \mathrm{finRotate}\ n$. -/
def cyclicPermMatrix (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  (finRotate n).permMatrix R

theorem cyclicPermMatrix_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    cyclicPermMatrix R n = (finRotate n).permMatrix R := by rfl

@[simp]
theorem cyclicPermMatrix_apply {R : Type*} [Zero R] [One R] {n : ℕ} (i j : Fin n) :
    cyclicPermMatrix R n i j = if finRotate n i = j then 1 else 0 := by
  rw [cyclicPermMatrix_def, permMatrix_apply_eq]

/-- Explicit `3 × 3` cyclic permutation matrix $C_3$ from Section 2. -/
theorem cyclicPermMatrix_fin3_eq (R : Type*) [Zero R] [One R] :
    cyclicPermMatrix R 3 =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 1 => (1 : R)
        | 1, 2 => 1
        | 2, 0 => 1
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyclicPermMatrix_apply]

/-- The fundamental monomial matrix $K_x = D_x C_n \in \mathsf{M}_n(R)$ associated to a vector
`x : Fin n → R` (Equation (2)). -/
def fundamentalMonomial {n : ℕ} (R : Type*) [Semiring R] (x : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal x * cyclicPermMatrix R n

theorem fundamentalMonomial_def {n : ℕ} (R : Type*) [Semiring R] (x : Fin n → R) :
    fundamentalMonomial R x = Matrix.diagonal x * cyclicPermMatrix R n := by rfl

@[simp]
theorem fundamentalMonomial_apply {n : ℕ} {R : Type*} [Semiring R] (x : Fin n → R) (i j : Fin n) :
    fundamentalMonomial R x i j = if finRotate n i = j then x i else 0 := by
  rw [fundamentalMonomial_def, Matrix.diagonal_mul, cyclicPermMatrix_apply, mul_ite, mul_one,
    mul_zero]

/-- Explicit `3 × 3` fundamental monomial matrix $K_x$ from Section 2. -/
theorem fundamentalMonomial_fin3_eq {R : Type*} [Semiring R] (x : Fin 3 → R) :
    fundamentalMonomial R x =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 1 => x 0
        | 1, 2 => x 1
        | 2, 0 => x 2
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fundamentalMonomial_apply]

/-- If every entry of `x` is nonnegative, then `fundamentalMonomial R x` is entrywise
nonnegative. -/
theorem fundamentalMonomial_nonneg {n : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    {x : Fin n → R} (hx : ∀ i, 0 ≤ x i) :
    ∀ i j, 0 ≤ fundamentalMonomial R x i j := by
  intro i j
  rw [fundamentalMonomial_apply]
  split_ifs
  · exact hx i
  · exact le_rfl

/-- If every entry of `x` is a unit and nonnegative, then `fundamentalMonomial R x` is a
nonnegative monomial matrix. -/
theorem fundamentalMonomial_isNonnegMonomialMatrix {n : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] {x : Fin n → R} (hx_unit : ∀ i, IsUnit (x i)) (hx : ∀ i, 0 ≤ x i) :
    IsNonnegMonomialMatrix (fundamentalMonomial R x) :=
  ⟨x, finRotate n, hx_unit, hx, rfl⟩

/-- Over a partially ordered field `K`, if every entry of `x` is strictly positive, then
`fundamentalMonomial K x` is a nonnegative monomial matrix. -/
theorem fundamentalMonomial_isNonnegMonomialMatrix_of_pos {n : ℕ} {K : Type*} [Field K]
    [PartialOrder K] {x : Fin n → K} (hx : ∀ i, 0 < x i) :
    IsNonnegMonomialMatrix (fundamentalMonomial K x) :=
  isNonnegMonomialMatrix_iff_pos.mpr ⟨x, finRotate n, hx, rfl⟩

/-- If every entry of `x` is a unit, then `fundamentalMonomial R x` is a monomial matrix. -/
theorem fundamentalMonomial_isMonomialMatrix {n : ℕ} {R : Type*} [CommRing R]
    {x : Fin n → R} (hx : ∀ i, IsUnit (x i)) :
    IsMonomialMatrix (fundamentalMonomial R x) :=
  ⟨x, finRotate n, hx, rfl⟩

end MonomialDefinitions

section ResidueModParts

/-- The residue index set $\mathcal{I}_{(m, n, r)} = \{k \in \{0, \ldots, m\} \mid k \bmod n = r\}$
(Definition 2.1). -/
def residueIndexSet (m n r : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun k ↦ k % n = r

theorem residueIndexSet_def (m n r : ℕ) :
    residueIndexSet m n r = (Finset.range (m + 1)).filter fun k ↦ k % n = r := by rfl

@[simp]
theorem mem_residueIndexSet_iff {m n r k : ℕ} :
    k ∈ residueIndexSet m n r ↔ k ≤ m ∧ k % n = r := by
  simp [residueIndexSet]

/-- The $r \bmod n$-part $p_{(r, n)}(t) = \sum_{k \in \mathcal{I}_{(m, n, r)}} a_k t^k$ of a
polynomial `p : R[X]` of degree `m = p.natDegree` (Definition 2.1). -/
noncomputable def residueModPart {R : Type*} [Semiring R] (p : R[X]) (n r : ℕ) : R[X] :=
  ∑ k ∈ residueIndexSet p.natDegree n r, Polynomial.C (p.coeff k) * Polynomial.X ^ k

theorem residueModPart_def {R : Type*} [Semiring R] (p : R[X]) (n r : ℕ) :
    residueModPart p n r =
      ∑ k ∈ residueIndexSet p.natDegree n r, Polynomial.C (p.coeff k) * Polynomial.X ^ k := by rfl

/-- Coefficient formula for `residueModPart p n r`: the `k`-th coefficient is `p.coeff k` when
`k % n = r` and `0` otherwise. -/
@[simp]
theorem coeff_residueModPart {R : Type*} [Semiring R] (p : R[X]) (n r k : ℕ) :
    (residueModPart p n r).coeff k = if k % n = r then p.coeff k else 0 := by
  rw [residueModPart_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hmod : k % n = r
  · rw [ite_eq_left hmod]
    by_cases hle : k ≤ p.natDegree
    · have hmem : k ∈ residueIndexSet p.natDegree n r :=
        mem_residueIndexSet_iff.mpr ⟨hle, hmod⟩
      rw [Finset.sum_eq_single k (fun b _ hbk ↦ ite_eq_right hbk.symm)
        (fun h ↦ absurd hmem h), ite_eq_left rfl]
    · have hsum0 : (∑ b ∈ residueIndexSet p.natDegree n r, if k = b then p.coeff b else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          have hb_le : b ≤ p.natDegree := (mem_residueIndexSet_iff.mp hb).1
          split_ifs with hkb
          · exact absurd (hkb ▸ hb_le) hle
          · rfl
      rw [hsum0, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hle)]
  · rw [ite_eq_right hmod]
    exact Finset.sum_eq_zero fun b hb ↦ by
      have hb_mod : b % n = r := (mem_residueIndexSet_iff.mp hb).2
      split_ifs with hkb
      · exact absurd (hkb ▸ hb_mod) hmod
      · rfl

/-- If `m < r`, then the residue index set $\mathcal{I}_{(m, n, r)}$ is empty (Remark 2.2). -/
theorem residueIndexSet_eq_empty_of_lt {m n r : ℕ} (hmr : m < r) :
    residueIndexSet m n r = ∅ := by
  ext k
  simp only [mem_residueIndexSet_iff, Finset.notMem_empty, iff_false, not_and]
  intro hkm hmod
  have hle : k % n ≤ k := Nat.mod_le k n
  omega

/-- Explicit formula for `residueModPart p n r` when `p.natDegree < n - 1` and `r ≤ n - 1`
(Remark 2.2): it equals `C (p.coeff r) * X ^ r` if `r ≤ p.natDegree`, and `0` if `p.natDegree < r`.
-/
theorem residueModPart_of_natDegree_lt {R : Type*} [Semiring R] (p : R[X]) {n r : ℕ}
    (hm : p.natDegree < n - 1) (hr : r ≤ n - 1) :
    residueModPart p n r =
      if r ≤ p.natDegree then Polynomial.C (p.coeff r) * Polynomial.X ^ r else 0 := by
  have hrn : r < n := by omega
  ext k
  rw [coeff_residueModPart]
  by_cases hkr : k = r
  · subst hkr
    rw [Nat.mod_eq_of_lt hrn, ite_eq_left rfl]
    split_ifs with hr_le
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hr_le)]
  · have hrhs :
        (if r ≤ p.natDegree then Polynomial.C (p.coeff r) * Polynomial.X ^ r
          else (0 : R[X])).coeff k = 0 := by
      split_ifs
      · rw [Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right hkr
      · simp
    rw [hrhs]
    split_ifs with hmod
    · have hnk : n ≤ k := by
        by_contra hlt
        exact hkr ((Nat.mod_eq_of_lt (not_le.mp hlt)).symm.trans hmod)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl

/-- Observation 2.3: for every `n > 0` and polynomial `p : R[X]`,
$p(t) = \sum_{r=0}^{n-1} p_{(r, n)}(t)$. -/
theorem sum_residueModPart_eq_self {R : Type*} [Semiring R] (p : R[X]) {n : ℕ} (hn : 0 < n) :
    ∑ r ∈ Finset.range n, residueModPart p n r = p := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_residueModPart, Finset.sum_ite_eq, Finset.mem_range, Nat.mod_lt k hn, ↓reduceIte]

end ResidueModParts

end Papers.arxiv_2401_01471
