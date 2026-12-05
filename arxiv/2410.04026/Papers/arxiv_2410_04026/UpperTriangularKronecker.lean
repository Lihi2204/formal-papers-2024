module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Y. Al-Dweik, Abdallah Sayyed-Ahmad,
   "Efficient tensor-based approach to solving linear systems involving Kronecker sum of
   matrices", arXiv:2410.04026 (v1), https://arxiv.org/abs/2410.04026. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Mathlib.Algebra.Ring.GeomSum
public import Papers.arxiv_2410_04026.TensorCalculus

/-!
# Upper-Triangular Kronecker-Sum Splitting and Nilpotent Inversion

This module formalizes the upper-triangular splitting `T = diagPart T + strictUpperPart T`,
column-major strict upper-triangularity, nilpotency bound `d ≤ n₁ * n₂ * n₃`, and finite-series
Neumann inversion formula for Kronecker sums of upper-triangular matrices from Ahmad Y. Al-Dweik
and Abdallah Sayyed-Ahmad, *"Efficient tensor-based approach to solving linear systems involving
Kronecker sum of matrices"* (`arXiv:2410.04026v1`).

## Main declarations

* `Papers.arxiv_2410_04026.strictUpperPart`,
  `Papers.arxiv_2410_04026.diagPart_add_strictUpperPart`: decomposition
  `T = Matrix.diagPart T + T̃` of an upper-triangular matrix into its canonical diagonal part
  `Matrix.diagPart` and strictly upper-triangular part `strictUpperPart`.
* `Papers.arxiv_2410_04026.isStrictlyUpperTriangular_reindex_kroneckerSum3`,
  `Papers.arxiv_2410_04026.isStrictlyUpperTriangular_reindex_strictUpperKronSum3_inv_mul`,
  `Papers.arxiv_2410_04026.pow_card_strictUpperKronSum3_inv_mul_eq_zero`,
  `Papers.arxiv_2410_04026.isNilpotent_strictUpperKronSum3_inv_mul`,
  `Papers.arxiv_2410_04026.nilpotencyClass_le_strictUpperKronSum3_inv_mul`: strict upper
  triangularity (under column-major `prod3ToFinEquiv` order) and nilpotency bound
  `d ≤ n₁ * n₂ * n₃` for `N = (Λ⁽³⁾ ⊕ Λ⁽²⁾ ⊕ Λ⁽¹⁾)⁻¹ (T̃⁽³⁾ ⊕ T̃⁽²⁾ ⊕ T̃⁽¹⁾)`.
* `Papers.arxiv_2410_04026.inv_kroneckerSum3_upperTriangular`,
  `Papers.arxiv_2410_04026.isUnit_kroneckerSum3_upperTriangular`: explicit finite-sum inversion
  formula `(T⁽³⁾ ⊕ T⁽²⁾ ⊕ T⁽¹⁾)⁻¹ = (∑ j < d, (-1)^j N^j) * (Λ⁽³⁾ ⊕ Λ⁽²⁾ ⊕ Λ⁽¹⁾)⁻¹` with
  `d = nilpotencyClass N ≤ n₁ * n₂ * n₃`.

## Source correspondence

* Section 4.2, Lemma `\label{lemma3}` (`arXiv:2410.04026v1`, lines 262–306).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04026

open Matrix
open scoped BigOperators Kronecker

section UpperTriangularSplitting

/-- Off-diagonal strictly upper-triangular part `T - Matrix.diagPart T`. -/
def strictUpperPart {n : Type*} [DecidableEq n] {R : Type*} [Ring R] (T : Matrix n n R) :
    Matrix n n R :=
  T - Matrix.diagPart T

/-- Definitional expansion of `strictUpperPart`. -/
theorem strictUpperPart_def {n : Type*} [DecidableEq n] {R : Type*} [Ring R]
    (T : Matrix n n R) :
    strictUpperPart T = T - Matrix.diagPart T := by
  rfl

/-- Entrywise formula for `strictUpperPart`. -/
@[simp]
theorem strictUpperPart_apply {n : Type*} [DecidableEq n] {R : Type*} [Ring R]
    (T : Matrix n n R) (i j : n) :
    strictUpperPart T i j = if i = j then 0 else T i j := by
  by_cases h : i = j
  · subst h; simp [strictUpperPart, Matrix.diagPart_def]
  · simp [strictUpperPart, Matrix.diagPart_def, h]

/-- Decomposition `Matrix.diagPart T + strictUpperPart T = T`. -/
theorem diagPart_add_strictUpperPart {n : Type*} [DecidableEq n] {R : Type*} [Ring R]
    (T : Matrix n n R) : Matrix.diagPart T + strictUpperPart T = T := by
  simp [strictUpperPart]

/-- `T - diag(T)` is strictly upper-triangular whenever `T` is upper-triangular. -/
theorem isStrictlyUpperTriangular_strictUpperPart {n : Type*} [LinearOrder n] {R : Type*} [Ring R]
    {T : Matrix n n R} (hT : T.IsUpperTriangular) :
    (strictUpperPart T).IsStrictlyUpperTriangular := by
  rw [Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ by simp⟩
  rw [strictUpperPart_apply]
  split_ifs with h
  · rfl
  · exact hT hji

private lemma kroneckerSum3_add_left_right {n₁ n₂ n₃ : ℕ} {R : Type*} [Ring R]
    (A₃ B₃ : Matrix (Fin n₃) (Fin n₃) R)
    (A₂ B₂ : Matrix (Fin n₂) (Fin n₂) R)
    (A₁ B₁ : Matrix (Fin n₁) (Fin n₁) R) :
    kroneckerSum3 (A₃ + B₃) (A₂ + B₂) (A₁ + B₁) =
      kroneckerSum3 A₃ A₂ A₁ + kroneckerSum3 B₃ B₂ B₁ := by
  ext ⟨⟨k₁, j₁⟩, i₁⟩ ⟨⟨k₂, j₂⟩, i₂⟩
  simp only [Matrix.add_apply, kroneckerSum3_apply]
  split_ifs <;> abel

private lemma prod3ToFinEquiv_strictMono_k {n₁ n₂ n₃ : ℕ}
    {k₁ k₂ : Fin n₃} (hk : k₁ < k₂) (j : Fin n₂) (i : Fin n₁) :
    prod3ToFinEquiv n₁ n₂ n₃ ((k₁, j), i) < prod3ToFinEquiv n₁ n₂ n₃ ((k₂, j), i) := by
  rw [Fin.lt_def, prod3ToFinEquiv_apply, prod3ToFinEquiv_apply]
  have hn2 : 0 < n₂ := Fin.pos j
  have hn1 : 0 < n₁ := Fin.pos i
  have hlt : k₁.1 * (n₁ * n₂) < k₂.1 * (n₁ * n₂) :=
    Nat.mul_lt_mul_of_pos_right hk (Nat.mul_pos hn1 hn2)
  have h12 : n₁ * n₂ ≤ (k₂.1 - k₁.1) * (n₁ * n₂) :=
    Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hk)
  omega

private lemma prod3ToFinEquiv_strictMono_j {n₁ n₂ n₃ : ℕ}
    (k : Fin n₃) {j₁ j₂ : Fin n₂} (hj : j₁ < j₂) (i : Fin n₁) :
    prod3ToFinEquiv n₁ n₂ n₃ ((k, j₁), i) < prod3ToFinEquiv n₁ n₂ n₃ ((k, j₂), i) := by
  rw [Fin.lt_def, prod3ToFinEquiv_apply, prod3ToFinEquiv_apply]
  have hn1 : 0 < n₁ := Fin.pos i
  have hlt : j₁.1 * n₁ < j₂.1 * n₁ := Nat.mul_lt_mul_of_pos_right hj hn1
  omega

private lemma prod3ToFinEquiv_strictMono_i {n₁ n₂ n₃ : ℕ}
    (k : Fin n₃) (j : Fin n₂) {i₁ i₂ : Fin n₁} (hi : i₁ < i₂) :
    prod3ToFinEquiv n₁ n₂ n₃ ((k, j), i₁) < prod3ToFinEquiv n₁ n₂ n₃ ((k, j), i₂) := by
  rw [Fin.lt_def, prod3ToFinEquiv_apply, prod3ToFinEquiv_apply]
  omega

/-- Reindexing `kroneckerSum3 S₃ S₂ S₁` along `prod3ToFinEquiv` produces a strictly
upper-triangular matrix on `Fin (n₁ * n₂ * n₃)` whenever `S₁, S₂, S₃` are strictly upper
triangular. -/
theorem isStrictlyUpperTriangular_reindex_kroneckerSum3 {n₁ n₂ n₃ : ℕ} {R : Type*} [Ring R]
    {S₁ : Matrix (Fin n₁) (Fin n₁) R} {S₂ : Matrix (Fin n₂) (Fin n₂) R}
    {S₃ : Matrix (Fin n₃) (Fin n₃) R}
    (hS₁ : S₁.IsStrictlyUpperTriangular) (hS₂ : S₂.IsStrictlyUpperTriangular)
    (hS₃ : S₃.IsStrictlyUpperTriangular) :
    ((kroneckerSum3 S₃ S₂ S₁).reindex
      (prod3ToFinEquiv n₁ n₂ n₃) (prod3ToFinEquiv n₁ n₂ n₃)).IsStrictlyUpperTriangular := by
  rw [Matrix.isStrictlyUpperTriangular_iff_le]
  intro p q hpq
  obtain ⟨⟨⟨k₁, j₁⟩, i₁⟩, rfl⟩ := (prod3ToFinEquiv n₁ n₂ n₃).surjective p
  obtain ⟨⟨⟨k₂, j₂⟩, i₂⟩, rfl⟩ := (prod3ToFinEquiv n₁ n₂ n₃).surjective q
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kroneckerSum3_apply]
  have t3 : (if i₁ = i₂ then if j₁ = j₂ then S₃ k₁ k₂ else 0 else 0) = 0 := by
    split_ifs with hi hj
    · subst hi hj
      by_cases hk : k₁ < k₂
      · exact False.elim (not_lt_of_ge hpq (prod3ToFinEquiv_strictMono_k hk j₁ i₁))
      · exact hS₃ hk
    · rfl
    · rfl
  have t2 : (if i₁ = i₂ then if k₁ = k₂ then S₂ j₁ j₂ else 0 else 0) = 0 := by
    split_ifs with hi hk
    · subst hi hk
      by_cases hj : j₁ < j₂
      · exact False.elim (not_lt_of_ge hpq (prod3ToFinEquiv_strictMono_j k₁ hj i₁))
      · exact hS₂ hj
    · rfl
    · rfl
  have t1 : (if j₁ = j₂ then if k₁ = k₂ then S₁ i₁ i₂ else 0 else 0) = 0 := by
    split_ifs with hj hk
    · subst hj hk
      by_cases hi : i₁ < i₂
      · exact False.elim (not_lt_of_ge hpq (prod3ToFinEquiv_strictMono_i k₁ j₁ hi))
      · exact hS₁ hi
    · rfl
    · rfl
  have hzero3 : (if i₁ = i₂ then (if j₁ = j₂ then S₃ k₁ k₂ else 0) +
      (if k₁ = k₂ then S₂ j₁ j₂ else 0) else 0) = 0 := by
    by_cases hi : i₁ = i₂
    · subst hi
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have h3 : (if j₁ = j₂ then S₃ k₁ k₂ else 0) = 0 := by
        by_cases hj : j₁ = j₂
        · subst hj; simpa using t3
        · simp [hj]
      have h2 : (if k₁ = k₂ then S₂ j₁ j₂ else 0) = 0 := by
        by_cases hk : k₁ = k₂
        · subst hk; simpa using t2
        · simp [hk]
      rw [h3, h2, add_zero]
    · simp [hi]
  have hzero1 : (if (k₁, j₁) = (k₂, j₂) then S₁ i₁ i₂ else 0) = 0 := by
    by_cases hkj : (k₁, j₁) = (k₂, j₂)
    · rcases Prod.mk.inj hkj with ⟨rfl, rfl⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simpa using t1
    · simp [hkj]
  rw [hzero3, hzero1, add_zero]

private lemma reindex_diagonal_blockTriangular {ι κ R : Type*} [DecidableEq ι] [LinearOrder κ]
    [CommSemiring R] (e : ι ≃ κ) (d : ι → R) :
    ((diagonal d).reindex e e).BlockTriangular id := by
  intro p q hqp
  simp only [reindex_apply, submatrix_apply]
  exact Matrix.diagonal_apply_ne d fun h ↦ (ne_of_gt hqp) (e.symm.injective h)

private lemma reindex_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R : Type*} [NonUnitalNonAssocSemiring R] (e : ι ≃ κ) (A B : Matrix ι ι R) :
    (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp fun k ↦ A (e.symm i) k * B k (e.symm j)).symm

private lemma reindex_pow {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Type*} [Semiring R] (e : ι ≃ κ) (A : Matrix ι ι R) (k : ℕ) :
    (A ^ k).reindex e e = (A.reindex e e) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, e.symm_apply_eq]
  | succ k ih =>
    rw [pow_succ, pow_succ, reindex_mul, ih]

private lemma reindex_eq_zero_iff {ι κ : Type*} {R : Type*} [Zero R]
    (e : ι ≃ κ) (A : Matrix ι ι R) : A.reindex e e = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h (e i)) (e j)
    simpa [reindex_apply] using hij
  · rintro rfl; ext i j; simp

/-- Inverse of `kroneckerSum3 (diagPart T₃) (diagPart T₂) (diagPart T₁)` when all diagonal
triple sums are nonzero. -/
theorem inv_kroneckerSum3_diagPart {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K]
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₃ : Matrix (Fin n₃) (Fin n₃) K)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0) :
    (kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁))⁻¹ =
      diagonal (vec3 fun i j k ↦ (T₁ i i + T₂ j j + T₃ k k)⁻¹) := by
  rw [Matrix.diagPart_def, Matrix.diagPart_def, Matrix.diagPart_def]
  exact inv_kroneckerSum3_diagonal (diag T₁) (diag T₂) (diag T₃) hsum

/-- Invertibility of `kroneckerSum3 (diagPart T₃) (diagPart T₂) (diagPart T₁)` when all diagonal
triple sums are nonzero. -/
theorem isUnit_kroneckerSum3_diagPart {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K]
    (T₁ : Matrix (Fin n₁) (Fin n₁) K) (T₂ : Matrix (Fin n₂) (Fin n₂) K)
    (T₃ : Matrix (Fin n₃) (Fin n₃) K)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0) :
    IsUnit (kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁)) := by
  rw [Matrix.diagPart_def, Matrix.diagPart_def, Matrix.diagPart_def]
  exact isUnit_kroneckerSum3_diagonal (diag T₁) (diag T₂) (diag T₃) hsum

/-- The matrix `N = (Λ₃ ⊕ Λ₂ ⊕ Λ₁)⁻¹ * (T̃₃ ⊕ T̃₂ ⊕ T̃₁)` becomes strictly upper-triangular after
column-major reindexing along `prod3ToFinEquiv`. -/
theorem isStrictlyUpperTriangular_reindex_strictUpperKronSum3_inv_mul
    {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K]
    {T₁ : Matrix (Fin n₁) (Fin n₁) K} {T₂ : Matrix (Fin n₂) (Fin n₂) K}
    {T₃ : Matrix (Fin n₃) (Fin n₃) K}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular) (hT₃ : T₃.IsUpperTriangular)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0) :
    (((kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁))⁻¹ *
        kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)).reindex
      (prod3ToFinEquiv n₁ n₂ n₃) (prod3ToFinEquiv n₁ n₂ n₃)).IsStrictlyUpperTriangular := by
  let e := prod3ToFinEquiv n₁ n₂ n₃
  rw [reindex_mul]
  apply Matrix.IsStrictlyUpperTriangular.mul_left
  · rw [inv_kroneckerSum3_diagPart T₁ T₂ T₃ hsum]
    exact reindex_diagonal_blockTriangular (R := K) e _
  · exact isStrictlyUpperTriangular_reindex_kroneckerSum3
      (isStrictlyUpperTriangular_strictUpperPart hT₁)
      (isStrictlyUpperTriangular_strictUpperPart hT₂)
      (isStrictlyUpperTriangular_strictUpperPart hT₃)

/-- Nilpotency power bound for `N = (Λ₃ ⊕ Λ₂ ⊕ Λ₁)⁻¹ * (T̃₃ ⊕ T̃₂ ⊕ T̃₁)`:
`((Λ₃ ⊕ Λ₂ ⊕ Λ₁)⁻¹ * (T̃₃ ⊕ T̃₂ ⊕ T̃₁)) ^ (n₁ * n₂ * n₃) = 0`. -/
theorem pow_card_strictUpperKronSum3_inv_mul_eq_zero {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K]
    {T₁ : Matrix (Fin n₁) (Fin n₁) K} {T₂ : Matrix (Fin n₂) (Fin n₂) K}
    {T₃ : Matrix (Fin n₃) (Fin n₃) K}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular) (hT₃ : T₃.IsUpperTriangular)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0) :
    ((kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁))⁻¹ *
        kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂)
          (strictUpperPart T₁)) ^ (n₁ * n₂ * n₃) = 0 := by
  let e := prod3ToFinEquiv n₁ n₂ n₃
  rw [← reindex_eq_zero_iff e, reindex_pow]
  have hstrict := isStrictlyUpperTriangular_reindex_strictUpperKronSum3_inv_mul
    hT₁ hT₂ hT₃ hsum
  simpa only [Fintype.card_fin] using hstrict.pow_card_eq_zero

/-- `N = (Λ₃ ⊕ Λ₂ ⊕ Λ₁)⁻¹ * (T̃₃ ⊕ T̃₂ ⊕ T̃₁)` is nilpotent (`IsNilpotent N`). -/
theorem isNilpotent_strictUpperKronSum3_inv_mul {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K]
    {T₁ : Matrix (Fin n₁) (Fin n₁) K} {T₂ : Matrix (Fin n₂) (Fin n₂) K}
    {T₃ : Matrix (Fin n₃) (Fin n₃) K}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular) (hT₃ : T₃.IsUpperTriangular)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0) :
    IsNilpotent ((kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂)
        (Matrix.diagPart T₁))⁻¹ *
      kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)) :=
  ⟨n₁ * n₂ * n₃, pow_card_strictUpperKronSum3_inv_mul_eq_zero hT₁ hT₂ hT₃ hsum⟩

/-- Upper bound `nilpotencyClass N ≤ n₁ * n₂ * n₃` for the off-diagonal splitting operator `N`. -/
theorem nilpotencyClass_le_strictUpperKronSum3_inv_mul {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K]
    {T₁ : Matrix (Fin n₁) (Fin n₁) K} {T₂ : Matrix (Fin n₂) (Fin n₂) K}
    {T₃ : Matrix (Fin n₃) (Fin n₃) K}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular) (hT₃ : T₃.IsUpperTriangular)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0) :
    nilpotencyClass ((kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂)
        (Matrix.diagPart T₁))⁻¹ *
      kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)) ≤
      n₁ * n₂ * n₃ :=
  Nat.sInf_le (pow_card_strictUpperKronSum3_inv_mul_eq_zero hT₁ hT₂ hT₃ hsum)

private lemma neg_one_smul_pow_eq_neg_pow {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (N : Matrix ι ι R) (j : ℕ) :
    (-1 : R) ^ j • N ^ j = (-N) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ, pow_succ, ← ih]
    simp

private lemma one_add_mul_altGeomSum {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (N : Matrix ι ι K) {m : ℕ} (hm : N ^ m = 0) :
    (1 + N) * (∑ j ∈ Finset.range m, (-1 : K) ^ j • N ^ j) = 1 ∧
      (∑ j ∈ Finset.range m, (-1 : K) ^ j • N ^ j) * (1 + N) = 1 := by
  have hsum : (∑ j ∈ Finset.range m, (-1 : K) ^ j • N ^ j) =
      ∑ j ∈ Finset.range m, (-N) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ neg_one_smul_pow_eq_neg_pow N j
  have hnegm : (-N) ^ m = 0 := by rw [neg_pow, hm, mul_zero]
  rw [hsum, show (1 + N : Matrix ι ι K) = 1 - (-N) by rw [sub_neg_eq_add]]
  exact ⟨by rw [mul_neg_geom_sum, hnegm, sub_zero], by rw [geom_sum_mul_neg, hnegm, sub_zero]⟩

/-- Finite-truncation Neumann inverse for `kroneckerSum3 T₃ T₂ T₁`:
for any matrices `T₁, T₂, T₃` with `T₁ i i + T₂ j j + T₃ k k ≠ 0` and any `m` with `N ^ m = 0`,
`(T₃ ⊕ T₂ ⊕ T₁)⁻¹ = (∑ j ∈ Finset.range m, (-1)^j • N^j) * (Λ₃ ⊕ Λ₂ ⊕ Λ₁)⁻¹`. -/
theorem inv_kroneckerSum3_upperTriangular_of_pow_eq_zero {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K]
    {T₁ : Matrix (Fin n₁) (Fin n₁) K} {T₂ : Matrix (Fin n₂) (Fin n₂) K}
    {T₃ : Matrix (Fin n₃) (Fin n₃) K}
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0)
    {m : ℕ}
    (hm : ((kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁))⁻¹ *
      kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)) ^ m = 0) :
    (kroneckerSum3 T₃ T₂ T₁)⁻¹ =
      (∑ j ∈ Finset.range m,
        (-1 : K) ^ j •
          ((kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁))⁻¹ *
            kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂)
              (strictUpperPart T₁)) ^ j) *
      (kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁))⁻¹ := by
  let D := kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁)
  let N := D⁻¹ * kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)
  let S := ∑ j ∈ Finset.range m, (-1 : K) ^ j • N ^ j
  have hD_unit : IsUnit D := isUnit_kroneckerSum3_diagPart T₁ T₂ T₃ hsum
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD_unit
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_det
  have hsplit : kroneckerSum3 T₃ T₂ T₁ = D * (1 + N) := by
    calc kroneckerSum3 T₃ T₂ T₁
        = kroneckerSum3 (Matrix.diagPart T₃ + strictUpperPart T₃)
            (Matrix.diagPart T₂ + strictUpperPart T₂)
            (Matrix.diagPart T₁ + strictUpperPart T₁) := by
          simp only [diagPart_add_strictUpperPart]
      _ = D + kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁) :=
          kroneckerSum3_add_left_right _ _ _ _ _ _
      _ = D * 1 + (D * D⁻¹) *
            kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁) := by
          rw [Matrix.mul_one, hDDinv, Matrix.one_mul]
      _ = D * (1 + N) := by
          rw [Matrix.mul_add, Matrix.mul_assoc]
  obtain ⟨hRS, _⟩ := one_add_mul_altGeomSum N hm
  apply Matrix.inv_eq_right_inv
  calc kroneckerSum3 T₃ T₂ T₁ * (S * D⁻¹)
      = D * ((1 + N) * S) * D⁻¹ := by rw [hsplit]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hRS, Matrix.mul_one, hDDinv]

/-- Inverse of a three-factor Kronecker sum of upper-triangular matrices:
for upper-triangular `T₁, T₂, T₃` with `T₁ i i + T₂ j j + T₃ k k ≠ 0`,
`N = (Λ₃ ⊕ Λ₂ ⊕ Λ₁)⁻¹ * (T̃₃ ⊕ T̃₂ ⊕ T̃₁)` has nilpotency index
`d = nilpotencyClass N ≤ n₁ * n₂ * n₃`, and
`(T₃ ⊕ T₂ ⊕ T₁)⁻¹ = (∑ j ∈ Finset.range d, (-1)^j • N^j) * (Λ₃ ⊕ Λ₂ ⊕ Λ₁)⁻¹`. -/
theorem inv_kroneckerSum3_upperTriangular {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K]
    {T₁ : Matrix (Fin n₁) (Fin n₁) K} {T₂ : Matrix (Fin n₂) (Fin n₂) K}
    {T₃ : Matrix (Fin n₃) (Fin n₃) K}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular) (hT₃ : T₃.IsUpperTriangular)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0) :
    let D := kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁)
    let N := D⁻¹ * kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)
    let d := nilpotencyClass N
    d ≤ n₁ * n₂ * n₃ ∧
      (kroneckerSum3 T₃ T₂ T₁)⁻¹ = (∑ j ∈ Finset.range d, (-1 : K) ^ j • N ^ j) * D⁻¹ := by
  refine ⟨nilpotencyClass_le_strictUpperKronSum3_inv_mul hT₁ hT₂ hT₃ hsum, ?_⟩
  exact inv_kroneckerSum3_upperTriangular_of_pow_eq_zero hsum
    (pow_nilpotencyClass (isNilpotent_strictUpperKronSum3_inv_mul hT₁ hT₂ hT₃ hsum))

/-- Invertibility (`IsUnit`) of `kroneckerSum3 T₃ T₂ T₁` for upper-triangular `T₁, T₂, T₃` when
all diagonal triples have nonzero sum `T₁ i i + T₂ j j + T₃ k k ≠ 0`. -/
theorem isUnit_kroneckerSum3_upperTriangular {n₁ n₂ n₃ : ℕ} {K : Type*} [Field K]
    {T₁ : Matrix (Fin n₁) (Fin n₁) K} {T₂ : Matrix (Fin n₂) (Fin n₂) K}
    {T₃ : Matrix (Fin n₃) (Fin n₃) K}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular) (hT₃ : T₃.IsUpperTriangular)
    (hsum : ∀ i j k, T₁ i i + T₂ j j + T₃ k k ≠ 0) :
    IsUnit (kroneckerSum3 T₃ T₂ T₁) := by
  let D := kroneckerSum3 (Matrix.diagPart T₃) (Matrix.diagPart T₂) (Matrix.diagPart T₁)
  let N := D⁻¹ * kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁)
  let S := ∑ j ∈ Finset.range (n₁ * n₂ * n₃), (-1 : K) ^ j • N ^ j
  have hm := pow_card_strictUpperKronSum3_inv_mul_eq_zero hT₁ hT₂ hT₃ hsum
  obtain ⟨hRS, hSR⟩ := one_add_mul_altGeomSum N hm
  have hD_unit : IsUnit D := isUnit_kroneckerSum3_diagPart T₁ T₂ T₃ hsum
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD_unit
  have hDDinv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_det
  have hDinvD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD_det
  have hsplit : kroneckerSum3 T₃ T₂ T₁ = D * (1 + N) := by
    calc kroneckerSum3 T₃ T₂ T₁
        = kroneckerSum3 (Matrix.diagPart T₃ + strictUpperPart T₃)
            (Matrix.diagPart T₂ + strictUpperPart T₂)
            (Matrix.diagPart T₁ + strictUpperPart T₁) := by
          simp only [diagPart_add_strictUpperPart]
      _ = D + kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁) :=
          kroneckerSum3_add_left_right _ _ _ _ _ _
      _ = D * 1 + (D * D⁻¹) *
            kroneckerSum3 (strictUpperPart T₃) (strictUpperPart T₂) (strictUpperPart T₁) := by
          rw [Matrix.mul_one, hDDinv, Matrix.one_mul]
      _ = D * (1 + N) := by
          rw [Matrix.mul_add, Matrix.mul_assoc]
  refine ⟨⟨kroneckerSum3 T₃ T₂ T₁, S * D⁻¹, ?_, ?_⟩, rfl⟩
  · calc kroneckerSum3 T₃ T₂ T₁ * (S * D⁻¹)
        = D * ((1 + N) * S) * D⁻¹ := by rw [hsplit]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRS, Matrix.mul_one, hDDinv]
  · calc (S * D⁻¹) * kroneckerSum3 T₃ T₂ T₁
        = S * ((D⁻¹ * D) * (1 + N)) := by rw [hsplit]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, Matrix.one_mul, hSR]

end UpperTriangularSplitting

end Papers.arxiv_2410_04026
