module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samapti Pratihar, K. C. Sivakumar, "Inverse
   $Z$-matrices with the bi-diagonal south-west structure", arXiv:2412.00003,
   https://arxiv.org/abs/2412.00003. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_00003/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Matrix.Minor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inverse cyclic matrices

This module formalizes the class of inverse cyclic matrices over a field `K` (including `ℝ`),
along with their equivalent `2 × 2` minor and path-product characterizations, one-step column
recurrence relations, the diagonal and cyclic products `diagProd` and `cyclicProd`, the exact
determinant formula, and inheritance under principal submatrices.

## Main declarations

* `Papers.arxiv_2412_00003.IsInverseCyclic`: the inverse cyclic property for square matrices
  over a field `K`.
* `Papers.arxiv_2412_00003.isInverseCyclic_iff_minor_sub` and
  `Papers.arxiv_2412_00003.isInverseCyclic_iff_pairMinor`: equivalence with the vanishing of
  the defining `2 × 2` minors.
* `Papers.arxiv_2412_00003.isInverseCyclic_iff_path_products`: equivalence with the explicit
  path-product ratios in terms of main-diagonal, super-diagonal, and south-west corner entries.
* `Papers.arxiv_2412_00003.IsInverseCyclic.apply_zero_of_ne_zero` and
  `Papers.arxiv_2412_00003.IsInverseCyclic.apply_of_ne_of_pos`: one-step column recurrences.
* `Papers.arxiv_2412_00003.diagProd` and `Papers.arxiv_2412_00003.cyclicProd`: the product
  of the main diagonal entries and the cyclic product along the simple `n`-cycle.
* `Papers.arxiv_2412_00003.example22Matrix`: concrete `4 × 4` real inverse cyclic matrix.
* `Papers.arxiv_2412_00003.det_eq_of_isInverseCyclic`: determinant formula
  `A.det = (diagProd A - cyclicProd A) ^ (n - 1) / (diagProd A) ^ (n - 2)` for `2 ≤ n`.
* `Papers.arxiv_2412_00003.IsInverseCyclic.submatrix_of_strictMono`: inheritance of the
  inverse cyclic property by principal submatrices.

## Source correspondence

Formalizes Section 2 (first part) of Pratihar–Sivakumar (`arXiv:2412.00003`): Definition 2.1 and
eq. (2.1), eq. (2.2), Example 2.2, Theorem 2.3, eqs. (2.8)–(2.10), and the principal submatrix
property from Remark 2.13.
-/

@[expose] public section

namespace Papers.arxiv_2412_00003

section Definitions

variable {n : ℕ} {K : Type*} [Field K]

/-- A square matrix `A` over a field `K` has the inverse cyclic property if all its diagonal
entries are nonzero and its off-diagonal entries satisfy the upper, lower non-last-row, and
last-row multiplicative cyclic relations. -/
def IsInverseCyclic (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i : Fin n, A i i ≠ 0) ∧
    (∀ i k j : Fin n, i < k → k < j → A i j = A i k * A k j / A k k) ∧
    (∀ i j : Fin n, j < i → (h : (i : ℕ) + 1 < n) →
      A i j = A i ⟨n - 1, by omega⟩ * A ⟨n - 1, by omega⟩ j /
        A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) ∧
    (∀ i j : Fin n, j < i → (hi : (i : ℕ) + 1 = n) →
      A i j = A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j / A ⟨0, by omega⟩ ⟨0, by omega⟩)

/-- Definitional equality for `IsInverseCyclic`. -/
theorem isInverseCyclic_def (A : Matrix (Fin n) (Fin n) K) :
    IsInverseCyclic A =
      ((∀ i : Fin n, A i i ≠ 0) ∧
        (∀ i k j : Fin n, i < k → k < j → A i j = A i k * A k j / A k k) ∧
        (∀ i j : Fin n, j < i → (h : (i : ℕ) + 1 < n) →
          A i j = A i ⟨n - 1, by omega⟩ * A ⟨n - 1, by omega⟩ j /
            A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) ∧
        (∀ i j : Fin n, j < i → (hi : (i : ℕ) + 1 = n) →
          A i j = A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j /
            A ⟨0, by omega⟩ ⟨0, by omega⟩)) := rfl

/-- Characterization of `IsInverseCyclic` by its four defining conditions. -/
@[simp, grind =]
theorem isInverseCyclic_iff (A : Matrix (Fin n) (Fin n) K) :
    IsInverseCyclic A ↔
      (∀ i : Fin n, A i i ≠ 0) ∧
        (∀ i k j : Fin n, i < k → k < j → A i j = A i k * A k j / A k k) ∧
        (∀ i j : Fin n, j < i → (h : (i : ℕ) + 1 < n) →
          A i j = A i ⟨n - 1, by omega⟩ * A ⟨n - 1, by omega⟩ j /
            A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) ∧
        (∀ i j : Fin n, j < i → (hi : (i : ℕ) + 1 = n) →
          A i j = A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j /
            A ⟨0, by omega⟩ ⟨0, by omega⟩) := Iff.rfl

/-- Every diagonal entry of an inverse cyclic matrix is nonzero. -/
theorem IsInverseCyclic.diag_ne_zero {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A)
    (i : Fin n) : A i i ≠ 0 :=
  hA.1 i

/-- Upper-triangular multiplicative relation for an inverse cyclic matrix. -/
theorem IsInverseCyclic.upper_eq {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A)
    {i k j : Fin n} (hik : i < k) (hkj : k < j) :
    A i j = A i k * A k j / A k k :=
  hA.2.1 i k j hik hkj

/-- Lower non-last-row multiplicative relation for an inverse cyclic matrix. -/
theorem IsInverseCyclic.lower_ne_last_eq {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A)
    {i j : Fin n} (hji : j < i) (hi : (i : ℕ) + 1 < n) :
    A i j = A i ⟨n - 1, by omega⟩ * A ⟨n - 1, by omega⟩ j /
      A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ :=
  hA.2.2.1 i j hji hi

/-- Last-row multiplicative relation for an inverse cyclic matrix. -/
theorem IsInverseCyclic.last_row_eq {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A)
    {i j : Fin n} (hji : j < i) (hi : (i : ℕ) + 1 = n) :
    A i j = A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j / A ⟨0, by omega⟩ ⟨0, by omega⟩ :=
  hA.2.2.2 i j hji hi

/-- Given nonzero diagonal entries, `IsInverseCyclic A` is equivalent to the vanishing of the
cross-product differences corresponding to the three defining cases. -/
theorem isInverseCyclic_iff_minor_sub (A : Matrix (Fin n) (Fin n) K)
    (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    IsInverseCyclic A ↔
      (∀ i k j : Fin n, i < k → k < j → A i j * A k k - A i k * A k j = 0) ∧
        (∀ i j : Fin n, j < i → (h : (i : ℕ) + 1 < n) →
          A i j * A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ -
            A i ⟨n - 1, by omega⟩ * A ⟨n - 1, by omega⟩ j = 0) ∧
        (∀ i j : Fin n, j < i → (hi : (i : ℕ) + 1 = n) →
          A i j * A ⟨0, by omega⟩ ⟨0, by omega⟩ -
            A i ⟨0, by omega⟩ * A ⟨0, by omega⟩ j = 0) := by
  rw [isInverseCyclic_iff]
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ⟨hdiag, ?_, ?_, ?_⟩⟩
  · intro i k j hik hkj
    rw [h.2.1 i k j hik hkj, div_mul_cancel₀ _ (hdiag k), sub_self]
  · intro i j hji hi
    rw [h.2.2.1 i j hji hi, div_mul_cancel₀ _ (hdiag ⟨n - 1, by omega⟩), sub_self]
  · intro i j hji hi
    rw [h.2.2.2 i j hji hi, div_mul_cancel₀ _ (hdiag ⟨0, by omega⟩), sub_self]
  · intro i k j hik hkj
    exact (eq_div_iff (hdiag k)).2 (sub_eq_zero.1 (h.1 i k j hik hkj))
  · intro i j hji hi
    exact (eq_div_iff (hdiag ⟨n - 1, by omega⟩)).2 (sub_eq_zero.1 (h.2.1 i j hji hi))
  · intro i j hji hi
    exact (eq_div_iff (hdiag ⟨0, by omega⟩)).2 (sub_eq_zero.1 (h.2.2 i j hji hi))

/-- Given nonzero diagonal entries, `IsInverseCyclic A` is equivalent to the vanishing of the
corresponding `2 × 2` pair minors of `A`. -/
theorem isInverseCyclic_iff_pairMinor (A : Matrix (Fin n) (Fin n) K)
    (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    IsInverseCyclic A ↔
      (∀ i k j : Fin n, i < k → k < j → Matrix.pairMinor A (i, k) (k, j) = 0) ∧
        (∀ i j : Fin n, j < i → (h : (i : ℕ) + 1 < n) →
          Matrix.pairMinor A (i, ⟨n - 1, by omega⟩) (j, ⟨n - 1, by omega⟩) = 0) ∧
        (∀ i j : Fin n, j < i → (hi : (i : ℕ) + 1 = n) →
          Matrix.pairMinor A (⟨0, by omega⟩, i) (⟨0, by omega⟩, j) = 0) := by
  rw [isInverseCyclic_iff_minor_sub A hdiag]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩⟩
  · intro i k j hik hkj
    rw [Matrix.pairMinor_eq]
    linear_combination -(h1 i k j hik hkj)
  · intro i j hji hi
    rw [Matrix.pairMinor_eq]
    exact h2 i j hji hi
  · intro i j hji hi
    rw [Matrix.pairMinor_eq]
    linear_combination h3 i j hji hi
  · intro i k j hik hkj
    have hm := h1 i k j hik hkj
    rw [Matrix.pairMinor_eq] at hm
    linear_combination -hm
  · intro i j hji hi
    have hm := h2 i j hji hi
    rw [Matrix.pairMinor_eq] at hm
    exact hm
  · intro i j hji hi
    have hm := h3 i j hji hi
    rw [Matrix.pairMinor_eq] at hm
    linear_combination hm

end Definitions

section PathProducts

variable {n : ℕ} {R : Type*} [CommMonoid R]

private def superProd (A : Matrix (Fin n) (Fin n) R) (a b : ℕ) : R :=
  ∏ m ∈ Finset.Ico a b, if hm : m + 1 < n then A ⟨m, by omega⟩ ⟨m + 1, hm⟩ else 1

private def diagIcoProd (A : Matrix (Fin n) (Fin n) R) (a b : ℕ) : R :=
  ∏ m ∈ Finset.Ico a b, if hm : m < n then A ⟨m, hm⟩ ⟨m, hm⟩ else 1

private def diagIooProd (A : Matrix (Fin n) (Fin n) R) (a b : ℕ) : R :=
  ∏ m ∈ Finset.Ioo a b, if hm : m < n then A ⟨m, hm⟩ ⟨m, hm⟩ else 1

private def diagIocProd (A : Matrix (Fin n) (Fin n) R) (a b : ℕ) : R :=
  ∏ m ∈ Finset.Ioc a b, if hm : m < n then A ⟨m, hm⟩ ⟨m, hm⟩ else 1

private theorem superProd_succ_right (A : Matrix (Fin n) (Fin n) R) {a b : ℕ} (hab : a ≤ b)
    (hb : b + 1 < n) :
    superProd A a (b + 1) = superProd A a b * A ⟨b, by omega⟩ ⟨b + 1, hb⟩ := by
  rw [superProd, superProd, Finset.prod_Ico_succ_top hab]
  split_ifs
  rfl

private theorem superProd_succ_left (A : Matrix (Fin n) (Fin n) R) {a b : ℕ} (hab : a < b)
    (ha : a + 1 < n) :
    superProd A a b = A ⟨a, by omega⟩ ⟨a + 1, ha⟩ * superProd A (a + 1) b := by
  rw [superProd, superProd, Finset.prod_eq_prod_Ico_succ_bot hab]
  split_ifs
  rfl

private theorem superProd_consecutive (A : Matrix (Fin n) (Fin n) R) {a k b : ℕ}
    (hak : a ≤ k) (hkb : k ≤ b) :
    superProd A a k * superProd A k b = superProd A a b := by
  rw [superProd, superProd, superProd, Finset.prod_Ico_consecutive _ hak hkb]

private theorem superProd_singleton (A : Matrix (Fin n) (Fin n) R) {a : ℕ} (ha : a + 1 < n) :
    superProd A a (a + 1) = A ⟨a, by omega⟩ ⟨a + 1, ha⟩ := by
  rw [superProd, Nat.Ico_succ_singleton, Finset.prod_singleton]
  split_ifs
  rfl

private theorem diagIcoProd_consecutive (A : Matrix (Fin n) (Fin n) R) {a k b : ℕ}
    (hak : a ≤ k) (hkb : k ≤ b) :
    diagIcoProd A a k * diagIcoProd A k b = diagIcoProd A a b := by
  rw [diagIcoProd, diagIcoProd, diagIcoProd, Finset.prod_Ico_consecutive _ hak hkb]

private theorem diagIooProd_eq_diagIcoProd (A : Matrix (Fin n) (Fin n) R) (a b : ℕ) :
    diagIooProd A a b = diagIcoProd A (a + 1) b := by
  have hset : Finset.Ioo a b = Finset.Ico (a + 1) b := by
    ext x
    simp only [Finset.mem_Ioo, Finset.mem_Ico]
    omega
  rw [diagIooProd, diagIcoProd, hset]

private theorem diagIcoProd_succ_left (A : Matrix (Fin n) (Fin n) R) {a b : ℕ} (hab : a < b)
    (ha : a < n) :
    diagIcoProd A a b = A ⟨a, ha⟩ ⟨a, ha⟩ * diagIcoProd A (a + 1) b := by
  rw [diagIcoProd, diagIcoProd, Finset.prod_eq_prod_Ico_succ_bot hab]
  split_ifs
  rfl

private theorem diagIcoProd_eq_mul_diagIooProd (A : Matrix (Fin n) (Fin n) R) {a b : ℕ}
    (hab : a < b) (ha : a < n) :
    diagIcoProd A a b = A ⟨a, ha⟩ ⟨a, ha⟩ * diagIooProd A a b := by
  rw [diagIooProd_eq_diagIcoProd, diagIcoProd_succ_left A hab ha]

private theorem diagIooProd_succ_right (A : Matrix (Fin n) (Fin n) R) {a b : ℕ}
    (hab : a < b) (hb : b < n) :
    diagIooProd A a (b + 1) = diagIooProd A a b * A ⟨b, hb⟩ ⟨b, hb⟩ := by
  rw [diagIooProd_eq_diagIcoProd, diagIooProd_eq_diagIcoProd, diagIcoProd, diagIcoProd,
    Finset.prod_Ico_succ_top hab]
  split_ifs
  rfl

private theorem diagIocProd_eq_diagIooProd_mul (A : Matrix (Fin n) (Fin n) R) {a b : ℕ}
    (hab : a < b) (hb : b < n) :
    diagIocProd A a b = diagIooProd A a b * A ⟨b, hb⟩ ⟨b, hb⟩ := by
  have hmem : b ∈ Finset.Ioc a b := Finset.mem_Ioc.2 ⟨hab, le_rfl⟩
  have herase : (Finset.Ioc a b).erase b = Finset.Ioo a b := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Ioc, Finset.mem_Ioo]
    omega
  rw [diagIocProd, ← Finset.mul_prod_erase (Finset.Ioc a b) _ hmem, herase]
  split_ifs
  change A ⟨b, hb⟩ ⟨b, hb⟩ * diagIooProd A a b = diagIooProd A a b * A ⟨b, hb⟩ ⟨b, hb⟩
  exact mul_comm _ _

private theorem diagIooProd_split (A : Matrix (Fin n) (Fin n) R) {a k b : ℕ}
    (hak : a < k) (hkb : k < b) (hk : k < n) :
    diagIooProd A a b = diagIooProd A a k * A ⟨k, hk⟩ ⟨k, hk⟩ * diagIooProd A k b := by
  rw [diagIooProd_eq_diagIcoProd, diagIooProd_eq_diagIcoProd, diagIooProd_eq_diagIcoProd,
    ← diagIcoProd_consecutive A (a := a + 1) (k := k) (b := b) (by omega) (by omega),
    diagIcoProd_succ_left A hkb hk, mul_assoc]

private theorem diagIooProd_singleton (A : Matrix (Fin n) (Fin n) R) {a : ℕ} (ha : a + 1 < n) :
    diagIooProd A a (a + 2) = A ⟨a + 1, ha⟩ ⟨a + 1, ha⟩ := by
  rw [diagIooProd_eq_diagIcoProd, diagIcoProd, Nat.Ico_succ_singleton, Finset.prod_singleton]
  split_ifs
  rfl

private theorem diagIocProd_singleton (A : Matrix (Fin n) (Fin n) R) {a : ℕ} (ha : a + 1 < n) :
    diagIocProd A a (a + 1) = A ⟨a + 1, ha⟩ ⟨a + 1, ha⟩ := by
  rw [diagIocProd, Nat.Ioc_succ_singleton, Finset.prod_singleton]
  split_ifs
  rfl

private theorem diagIcoProd_ne_zero {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) (a b : ℕ) :
    diagIcoProd A a b ≠ 0 := by
  rw [diagIcoProd, Finset.prod_ne_zero_iff]
  intro m _
  split_ifs with hm
  · exact hdiag ⟨m, hm⟩
  · exact one_ne_zero

private theorem diagIooProd_ne_zero {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) (a b : ℕ) :
    diagIooProd A a b ≠ 0 := by
  rw [diagIooProd_eq_diagIcoProd]
  exact diagIcoProd_ne_zero hdiag (a + 1) b

private theorem diagIocProd_ne_zero {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, A i i ≠ 0) (a b : ℕ) :
    diagIocProd A a b ≠ 0 := by
  rw [diagIocProd, Finset.prod_ne_zero_iff]
  intro m _
  split_ifs with hm
  · exact hdiag ⟨m, hm⟩
  · exact one_ne_zero

private theorem upper_path_of_isInverseCyclic {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A) :
    ∀ d : ℕ, ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 2 + d →
      A i j = superProd A (i : ℕ) (j : ℕ) / diagIooProd A (i : ℕ) (j : ℕ)
  | 0, i, j, hij => by
    have hik : i < ⟨(i : ℕ) + 1, by omega⟩ := Fin.lt_def.2 (by dsimp; omega)
    have hkj : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) < j := Fin.lt_def.2 (by dsimp; omega)
    rw [hA.upper_eq hik hkj, hij,
      superProd_succ_left A (by omega) (by omega),
      superProd_singleton A (by omega),
      diagIooProd_singleton A (by omega)]
    have h1 : A i ⟨(i : ℕ) + 1, by omega⟩ =
        A ⟨(i : ℕ), i.isLt⟩ ⟨(i : ℕ) + 1, by omega⟩ := rfl
    have h2 : A ⟨(i : ℕ) + 1, by omega⟩ j =
        A ⟨(i : ℕ) + 1, by omega⟩ ⟨(i : ℕ) + 1 + 1, by omega⟩ := by
      congr 1; exact Fin.ext (by dsimp; omega)
    rw [h1, h2]
  | d + 1, i, j, hij => by
    let k : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    have hik : i < k := Fin.lt_def.2 (by dsimp [k]; omega)
    have hkj : k < j := Fin.lt_def.2 (by dsimp [k]; omega)
    have ih := upper_path_of_isInverseCyclic hA d i k (by dsimp [k]; omega)
    rw [hA.upper_eq hik hkj, ih, hij]
    have hk_pos : (i : ℕ) < (k : ℕ) := by dsimp [k]; omega
    have hj_lt : (k : ℕ) + 1 < n := by omega
    have hsup : superProd A (i : ℕ) ((i : ℕ) + 2 + (d + 1)) =
        superProd A (i : ℕ) (k : ℕ) * A k j := by
      have h1 : (i : ℕ) + 2 + (d + 1) = (k : ℕ) + 1 := by dsimp [k]; omega
      rw [h1, superProd_succ_right A (by omega) hj_lt]
      have hk_eta : (⟨(k : ℕ), by omega⟩ : Fin n) = k := Fin.eta k (by omega)
      have hj_eq : (⟨(k : ℕ) + 1, hj_lt⟩ : Fin n) = j := Fin.ext (by dsimp [k]; omega)
      rw [hk_eta, hj_eq]
    have hden : diagIooProd A (i : ℕ) ((i : ℕ) + 2 + (d + 1)) =
        diagIooProd A (i : ℕ) (k : ℕ) * A k k := by
      have h1 : (i : ℕ) + 2 + (d + 1) = (k : ℕ) + 1 := by dsimp [k]; omega
      rw [h1, diagIooProd_succ_right A hk_pos k.isLt]
    rw [hsup, hden]
    have hd1 : diagIooProd A (i : ℕ) (k : ℕ) ≠ 0 := diagIooProd_ne_zero hA.diag_ne_zero _ _
    have hd2 : A k k ≠ 0 := hA.diag_ne_zero k
    field_simp

/-- An inverse cyclic matrix is equivalently characterized by the path-product expressions
for all entries beyond the main diagonal and super-diagonal. -/
theorem isInverseCyclic_iff_path_products {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    IsInverseCyclic A ↔
      (∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) →
        A i j =
          (∏ m ∈ Finset.Ico (i : ℕ) (j : ℕ),
            if hm : m + 1 < n then A ⟨m, by omega⟩ ⟨m + 1, hm⟩ else 1) /
          (∏ m ∈ Finset.Ioo (i : ℕ) (j : ℕ),
            if hm : m < n then A ⟨m, hm⟩ ⟨m, hm⟩ else 1)) ∧
      (∀ i j : Fin n, j < i → (hi : (i : ℕ) + 1 < n) →
        A i j =
          ((∏ m ∈ Finset.Ico (i : ℕ) (n - 1),
              if hm : m + 1 < n then A ⟨m, by omega⟩ ⟨m + 1, hm⟩ else 1) *
            A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ *
            (∏ m ∈ Finset.Ico 0 (j : ℕ),
              if hm : m + 1 < n then A ⟨m, by omega⟩ ⟨m + 1, hm⟩ else 1)) /
          ((∏ m ∈ Finset.Ioc (i : ℕ) (n - 1),
              if hm : m < n then A ⟨m, hm⟩ ⟨m, hm⟩ else 1) *
            (∏ m ∈ Finset.Ico 0 (j : ℕ),
              if hm : m < n then A ⟨m, hm⟩ ⟨m, hm⟩ else 1))) ∧
      (∀ i j : Fin n, j < i → (hi : (i : ℕ) + 1 = n) →
        A i j =
          (A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ *
            (∏ m ∈ Finset.Ico 0 (j : ℕ),
              if hm : m + 1 < n then A ⟨m, by omega⟩ ⟨m + 1, hm⟩ else 1)) /
          (∏ m ∈ Finset.Ico 0 (j : ℕ),
            if hm : m < n then A ⟨m, hm⟩ ⟨m, hm⟩ else 1)) := by
  change IsInverseCyclic A ↔
    (∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) →
      A i j = superProd A (i : ℕ) (j : ℕ) / diagIooProd A (i : ℕ) (j : ℕ)) ∧
    (∀ i j : Fin n, j < i → (hi : (i : ℕ) + 1 < n) →
      A i j =
        (superProd A (i : ℕ) (n - 1) * A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ *
          superProd A 0 (j : ℕ)) /
        (diagIocProd A (i : ℕ) (n - 1) * diagIcoProd A 0 (j : ℕ))) ∧
    (∀ i j : Fin n, j < i → (hi : (i : ℕ) + 1 = n) →
      A i j =
        (A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ * superProd A 0 (j : ℕ)) /
        diagIcoProd A 0 (j : ℕ))
  refine ⟨fun hA => ?_, fun ⟨hUp, hLow, hLast⟩ => ?_⟩
  · have hUp' : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) →
        A i j = superProd A (i : ℕ) (j : ℕ) / diagIooProd A (i : ℕ) (j : ℕ) := by
      intro i j hij
      exact upper_path_of_isInverseCyclic hA ((j : ℕ) - (i : ℕ) - 2) i j (by omega)
    have hLast' : ∀ i j : Fin n, j < i → (hi : (i : ℕ) + 1 = n) →
        A i j = (A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ * superProd A 0 (j : ℕ)) /
          diagIcoProd A 0 (j : ℕ) := by
      intro i j hji hi
      have hji' : (j : ℕ) < (i : ℕ) := Fin.lt_def.1 hji
      have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hAi0 : A i ⟨0, by omega⟩ = A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by congr 1
      have hAij : A i j = A ⟨n - 1, by omega⟩ j := by congr 1
      by_cases hj0 : (j : ℕ) = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hAij, hjeq]
        dsimp
        simp only [superProd, diagIcoProd, Finset.Ico_self, Finset.prod_empty, mul_one, div_one]
      · by_cases hj1 : (j : ℕ) = 1
        · rw [hA.last_row_eq hji hi, hAi0, hj1,
            superProd_singleton A (by omega), diagIcoProd, Nat.Ico_zero_eq_range,
            Finset.prod_range_one]
          split_ifs with h0
          · have hj_eq : (⟨0 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            rw [hj_eq]
          · exact absurd (by omega : 0 < n) h0
        · have hjgt : (⟨0, by omega⟩ : Fin n).1 + 1 < (j : ℕ) := by dsimp; omega
          have h0j := hUp' ⟨0, by omega⟩ j hjgt
          rw [hA.last_row_eq hji hi, h0j, hAi0]
          rw [diagIcoProd_eq_mul_diagIooProd A (by omega) (by omega)]
          have hd0 : A ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := hdiag _
          have hd1 : diagIooProd A 0 (j : ℕ) ≠ 0 := diagIooProd_ne_zero hdiag _ _
          field_simp
    refine ⟨hUp', ?_, hLast'⟩
    intro i j hji hi
    have hji' : (j : ℕ) < (i : ℕ) := Fin.lt_def.1 hji
    have hlast_n : j < ⟨n - 1, by omega⟩ := Fin.lt_def.2 (by dsimp; omega)
    have hnj := hLast' ⟨n - 1, by omega⟩ j hlast_n (by dsimp; omega)
    rw [hA.lower_ne_last_eq hji hi, hnj]
    by_cases him : (i : ℕ) + 1 = n - 1
    · have hsup : superProd A (i : ℕ) (n - 1) = A i ⟨n - 1, by omega⟩ := by
        calc
          superProd A (i : ℕ) (n - 1)
              = superProd A (i : ℕ) ((i : ℕ) + 1) := by congr 1; exact him.symm
          _ = A ⟨(i : ℕ), i.isLt⟩ ⟨(i : ℕ) + 1, by omega⟩ := superProd_singleton A (by omega)
          _ = A i ⟨n - 1, by omega⟩ := by
              congr 1; exact Fin.ext (by dsimp; exact him)
      have hden : diagIocProd A (i : ℕ) (n - 1) = A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
        have h1 : n - 1 = (i : ℕ) + 1 := by omega
        calc
          diagIocProd A (i : ℕ) (n - 1)
              = diagIocProd A (i : ℕ) ((i : ℕ) + 1) := by rw [h1]
          _ = A ⟨(i : ℕ) + 1, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ :=
              diagIocProd_singleton A (by omega)
          _ = A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
              congr 1 <;> exact Fin.ext h1.symm
      rw [hsup, hden]
      have hd1 : A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := hdiag _
      have hd2 : diagIcoProd A 0 (j : ℕ) ≠ 0 := diagIcoProd_ne_zero hdiag _ _
      field_simp
    · have hilt : (i : ℕ) + 1 < (⟨n - 1, by omega⟩ : Fin n).1 := by dsimp; omega
      have hin := hUp' i ⟨n - 1, by omega⟩ hilt
      rw [hin, diagIocProd_eq_diagIooProd_mul A (by omega) (by omega)]
      have hd1 : diagIooProd A (i : ℕ) (n - 1) ≠ 0 := diagIooProd_ne_zero hdiag _ _
      have hd2 : A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := hdiag _
      have hd3 : diagIcoProd A 0 (j : ℕ) ≠ 0 := diagIcoProd_ne_zero hdiag _ _
      field_simp
  · rw [isInverseCyclic_iff]
    refine ⟨hdiag, ?_, ?_, ?_⟩
    · intro i k j hik hkj
      have hikv : (i : ℕ) < (k : ℕ) := Fin.lt_def.1 hik
      have hkjv : (k : ℕ) < (j : ℕ) := Fin.lt_def.1 hkj
      have hij : (i : ℕ) + 1 < (j : ℕ) := by omega
      rw [hUp i j hij]
      by_cases hik1 : (i : ℕ) + 1 = (k : ℕ) <;> by_cases hkj1 : (k : ℕ) + 1 = (j : ℕ)
      · have hij2 : (j : ℕ) = (i : ℕ) + 2 := by omega
        rw [hij2, superProd_succ_left A (by omega) (by omega),
          superProd_singleton A (by omega), diagIooProd_singleton A (by omega)]
        have hi_eq : (⟨(i : ℕ), i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
        have hk_eq : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; exact hik1)
        have hj_eq : (⟨(i : ℕ) + 1 + 1, by omega⟩ : Fin n) = j := by
          exact Fin.ext (by dsimp; omega)
        rw [hi_eq, hk_eq, hj_eq]
      · have hkj' : (k : ℕ) + 1 < (j : ℕ) := by omega
        rw [hUp k j hkj', ← hik1, superProd_succ_left A (by omega) (by omega)]
        have heq_ik : A ⟨(i : ℕ), by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ = A i k := by
          have hi_eq : (⟨(i : ℕ), by omega⟩ : Fin n) = i := Fin.eta i (by omega)
          have hk_eq : (⟨(i : ℕ) + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; exact hik1)
          rw [hi_eq, hk_eq]
        rw [heq_ik, diagIooProd_eq_diagIcoProd, hik1, diagIcoProd,
          Finset.prod_eq_prod_Ico_succ_bot hkjv]
        split_ifs with hkn
        · change A i k * superProd A (k : ℕ) (j : ℕ) /
              (A ⟨(k : ℕ), hkn⟩ ⟨(k : ℕ), hkn⟩ * diagIcoProd A ((k : ℕ) + 1) (j : ℕ)) =
            A i k * (superProd A (k : ℕ) (j : ℕ) / diagIooProd A (k : ℕ) (j : ℕ)) / A k k
          rw [diagIooProd_eq_diagIcoProd]
          have hk_eta : (⟨(k : ℕ), hkn⟩ : Fin n) = k := Fin.eta k hkn
          rw [hk_eta]
          have hd1 : A k k ≠ 0 := hdiag k
          have hd2 : diagIcoProd A ((k : ℕ) + 1) (j : ℕ) ≠ 0 := diagIcoProd_ne_zero hdiag _ _
          field_simp
        · exact absurd k.isLt hkn
      · have hik' : (i : ℕ) + 1 < (k : ℕ) := by omega
        rw [hUp i k hik', ← hkj1, superProd_succ_right A (by omega) (by omega),
          diagIooProd_succ_right A (by omega) k.isLt]
        have heq_kj : A ⟨(k : ℕ), by omega⟩ ⟨(k : ℕ) + 1, by omega⟩ = A k j := by
          have hk_eq : (⟨(k : ℕ), by omega⟩ : Fin n) = k := Fin.eta k (by omega)
          have hj_eq : (⟨(k : ℕ) + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; exact hkj1)
          rw [hk_eq, hj_eq]
        rw [heq_kj]
        have hd1 : A k k ≠ 0 := hdiag k
        have hd2 : diagIooProd A (i : ℕ) (k : ℕ) ≠ 0 := diagIooProd_ne_zero hdiag _ _
        field_simp
      · have hik' : (i : ℕ) + 1 < (k : ℕ) := by omega
        have hkj' : (k : ℕ) + 1 < (j : ℕ) := by omega
        rw [hUp i k hik', hUp k j hkj',
          ← superProd_consecutive A (by omega : (i : ℕ) ≤ (k : ℕ)) (by omega : (k : ℕ) ≤ (j : ℕ)),
          diagIooProd_split A hikv hkjv k.isLt]
        have hd1 : A k k ≠ 0 := hdiag k
        have hd2 : diagIooProd A (i : ℕ) (k : ℕ) ≠ 0 := diagIooProd_ne_zero hdiag _ _
        have hd3 : diagIooProd A (k : ℕ) (j : ℕ) ≠ 0 := diagIooProd_ne_zero hdiag _ _
        field_simp
    · intro i j hji hi
      have hji' : (j : ℕ) < (i : ℕ) := Fin.lt_def.1 hji
      rw [hLow i j hji hi]
      have hlast_n : j < ⟨n - 1, by omega⟩ := Fin.lt_def.2 (by dsimp; omega)
      rw [hLast ⟨n - 1, by omega⟩ j hlast_n (by dsimp; omega)]
      by_cases him : (i : ℕ) + 1 = n - 1
      · have hsup : superProd A (i : ℕ) (n - 1) = A i ⟨n - 1, by omega⟩ := by
          calc
            superProd A (i : ℕ) (n - 1)
                = superProd A (i : ℕ) ((i : ℕ) + 1) := by congr 1; exact him.symm
            _ = A ⟨(i : ℕ), i.isLt⟩ ⟨(i : ℕ) + 1, by omega⟩ := superProd_singleton A (by omega)
            _ = A i ⟨n - 1, by omega⟩ := by
                congr 1; exact Fin.ext (by dsimp; exact him)
        have hden : diagIocProd A (i : ℕ) (n - 1) = A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
          have h1 : n - 1 = (i : ℕ) + 1 := by omega
          calc
            diagIocProd A (i : ℕ) (n - 1)
                = diagIocProd A (i : ℕ) ((i : ℕ) + 1) := by rw [h1]
            _ = A ⟨(i : ℕ) + 1, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ :=
                diagIocProd_singleton A (by omega)
            _ = A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
                congr 1 <;> exact Fin.ext h1.symm
        rw [hsup, hden]
        have hd1 : A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := hdiag _
        have hd2 : diagIcoProd A 0 (j : ℕ) ≠ 0 := diagIcoProd_ne_zero hdiag _ _
        field_simp
      · have hilt : (i : ℕ) + 1 < (⟨n - 1, by omega⟩ : Fin n).1 := by dsimp; omega
        rw [hUp i ⟨n - 1, by omega⟩ hilt,
          diagIocProd_eq_diagIooProd_mul A (by omega) (by omega)]
        have hd1 : diagIooProd A (i : ℕ) (n - 1) ≠ 0 := diagIooProd_ne_zero hdiag _ _
        have hd2 : A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := hdiag _
        have hd3 : diagIcoProd A 0 (j : ℕ) ≠ 0 := diagIcoProd_ne_zero hdiag _ _
        field_simp
    · intro i j hji hi
      have hji' : (j : ℕ) < (i : ℕ) := Fin.lt_def.1 hji
      rw [hLast i j hji hi]
      have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hAi : A i ⟨0, by omega⟩ = A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
        congr 1
      by_cases hj0 : (j : ℕ) = 0
      · rw [hj0, hAi]
        simp only [superProd, diagIcoProd, Finset.Ico_self, Finset.prod_empty, mul_one, div_one]
        have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjeq, mul_div_cancel_right₀ _ (hdiag ⟨0, by omega⟩)]
      · by_cases hj1 : (j : ℕ) = 1
        · have hsup : superProd A 0 (j : ℕ) = A ⟨0, by omega⟩ j := by
            rw [hj1, superProd_singleton A (by omega)]
            congr 1; exact Fin.ext hj1.symm
          have hden : diagIcoProd A 0 (j : ℕ) = A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
            rw [hj1, diagIcoProd, Nat.Ico_zero_eq_range, Finset.prod_range_one]
            split_ifs with h0
            · rfl
            · exact absurd (by omega : 0 < n) h0
          rw [hsup, hden, hAi]
        · have hjgt : (⟨0, by omega⟩ : Fin n).1 + 1 < (j : ℕ) := by dsimp; omega
          rw [hUp ⟨0, by omega⟩ j hjgt, hAi,
            diagIcoProd_eq_mul_diagIooProd A (by omega) (by omega)]
          dsimp only
          have hd0 : A ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := hdiag _
          have hd1 : diagIooProd A 0 (j : ℕ) ≠ 0 := diagIooProd_ne_zero hdiag _ _
          field_simp

end PathProducts

section ProductsAndRecurrence

variable {n : ℕ}

/-- The product of the main diagonal entries of a square matrix `A`. -/
def diagProd {R : Type*} [CommMonoid R] (A : Matrix (Fin n) (Fin n) R) : R :=
  ∏ i : Fin n, A i i

/-- Definitional equation for `diagProd`. -/
theorem diagProd_def {R : Type*} [CommMonoid R] (A : Matrix (Fin n) (Fin n) R) :
    diagProd A = ∏ i : Fin n, A i i := rfl

/-- The diagonal product of a `0 × 0` matrix is `1`. -/
@[simp, grind =]
theorem diagProd_zero {R : Type*} [CommMonoid R] (A : Matrix (Fin 0) (Fin 0) R) :
    diagProd A = 1 :=
  Finset.prod_empty

/-- The diagonal product of a `1 × 1` matrix is its sole entry. -/
@[simp, grind =]
theorem diagProd_one_dim {R : Type*} [CommMonoid R] (A : Matrix (Fin 1) (Fin 1) R) :
    diagProd A = A 0 0 :=
  Fin.prod_univ_one _

/-- The diagonal product of the identity matrix is `1`. -/
@[simp, grind =]
theorem diagProd_one {R : Type*} [CommMonoidWithZero R] :
    diagProd (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  simp [diagProd_def]

/-- The diagonal product of a diagonal matrix is the product of its diagonal vector. -/
@[simp, grind =]
theorem diagProd_diagonal {R : Type*} [CommMonoidWithZero R] (d : Fin n → R) :
    diagProd (Matrix.diagonal d) = ∏ i : Fin n, d i := by
  simp [diagProd_def]

/-- Transposing a matrix preserves its diagonal product. -/
@[simp, grind =]
theorem diagProd_transpose {R : Type*} [CommMonoid R] (A : Matrix (Fin n) (Fin n) R) :
    diagProd A.transpose = diagProd A := rfl

/-- Every inverse cyclic matrix has nonzero diagonal product. -/
theorem IsInverseCyclic.diagProd_ne_zero {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A) :
    diagProd A ≠ 0 := by
  rw [diagProd_def, Finset.prod_ne_zero_iff]
  intro i _
  exact hA.diag_ne_zero i

/-- The cyclic product `A 0 1 * ... * A (n - 2) (n - 1) * A (n - 1) 0` of a square matrix
`A` (equal to `1` when `n = 0`). -/
def cyclicProd {R : Type*} [CommMonoid R] (A : Matrix (Fin n) (Fin n) R) : R :=
  if hn : 0 < n then ∏ i : Fin n, A i ⟨((i : ℕ) + 1) % n, Nat.mod_lt _ hn⟩ else 1

/-- Definitional equation for `cyclicProd`. -/
theorem cyclicProd_def {R : Type*} [CommMonoid R] (A : Matrix (Fin n) (Fin n) R) :
    cyclicProd A =
      if hn : 0 < n then ∏ i : Fin n, A i ⟨((i : ℕ) + 1) % n, Nat.mod_lt _ hn⟩ else 1 := rfl

/-- The cyclic product of a `0 × 0` matrix is `1`. -/
@[simp, grind =]
theorem cyclicProd_zero {R : Type*} [CommMonoid R] (A : Matrix (Fin 0) (Fin 0) R) :
    cyclicProd A = 1 := by
  rw [cyclicProd_def]
  split_ifs with h
  · exact absurd h (lt_irrefl 0)
  · rfl

/-- The cyclic product of a `1 × 1` matrix is its sole entry. -/
@[simp, grind =]
theorem cyclicProd_one_dim {R : Type*} [CommMonoid R] (A : Matrix (Fin 1) (Fin 1) R) :
    cyclicProd A = A 0 0 := by
  rw [cyclicProd_def]
  split_ifs with h
  · rw [Fin.prod_univ_one]
    rfl
  · exact absurd Nat.one_pos h

/-- For `2 ≤ n`, a diagonal matrix has cyclic product `0`. -/
@[simp, grind =]
theorem cyclicProd_diagonal_of_two_le {R : Type*} [CommMonoidWithZero R] (hn : 2 ≤ n)
    (d : Fin n → R) :
    cyclicProd (Matrix.diagonal d) = 0 := by
  rw [cyclicProd_def]
  split_ifs with hpos
  · refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩) ?_
    have hne : (⟨0, hpos⟩ : Fin n) ≠ ⟨(0 + 1) % n, Nat.mod_lt _ hpos⟩ := by
      intro h
      have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    simp [Matrix.diagonal_apply_ne _ hne]
  · exact absurd (by omega : 0 < n) hpos

/-- Unfolding `cyclicProd` for `2 ≤ n` as the product of the super-diagonal entries and the
south-west corner entry `A (n - 1) 0`. -/
theorem cyclicProd_eq_prod_mul {R : Type*} [CommMonoid R] (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    cyclicProd A =
      (∏ m : Fin (n - 1), A ⟨m.1, by omega⟩ ⟨m.1 + 1, by omega⟩) *
        A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  rw [cyclicProd_def]
  split_ifs with hpos
  · let last : Fin n := ⟨n - 1, by omega⟩
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ last)]
    have hlast : A last ⟨((last : ℕ) + 1) % n, Nat.mod_lt _ hpos⟩ =
        A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
      have hmod : ((last : ℕ) + 1) % n = 0 := by
        have h1 : (last : ℕ) + 1 = n := by dsimp [last]; omega
        rw [h1, Nat.mod_self]
      congr 1
      exact Fin.ext hmod
    rw [hlast]
    congr 1
    refine Finset.prod_bij
      (fun i hi =>
        (⟨i.1, by
          have hne : i ≠ last := (Finset.mem_erase.1 hi).1
          have hval : (i : ℕ) ≠ n - 1 := fun h => hne (Fin.ext h)
          omega⟩ : Fin (n - 1)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) heq)
    · intro m _
      refine ⟨⟨m.1, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, last]
      omega
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, last] at hi
      have hlt : (i : ℕ) + 1 < n := by omega
      have hmod : ((i : ℕ) + 1) % n = (i : ℕ) + 1 := Nat.mod_eq_of_lt hlt
      have h2 : (⟨((i : ℕ) + 1) % n, Nat.mod_lt _ hpos⟩ : Fin n) = ⟨(i : ℕ) + 1, hlt⟩ :=
        Fin.ext hmod
      rw [h2]
  · exact absurd (by omega : 0 < n) hpos

private theorem cyclicProd_eq_superProd_mul {R : Type*} [CommMonoid R] (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    cyclicProd A = superProd A 0 (n - 1) * A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  rw [cyclicProd_eq_prod_mul hn A, superProd]
  congr 1
  refine Finset.prod_bij (fun m _ => (m : ℕ)) (fun m _ => Finset.mem_Ico.2 ⟨Nat.zero_le _, m.2⟩)
    (fun _ _ _ _ h => Fin.ext h) ?_ ?_
  · intro m hm
    rw [Finset.mem_Ico] at hm
    exact ⟨⟨m, hm.2⟩, Finset.mem_univ _, rfl⟩
  · intro m _
    split_ifs with hm
    · rfl
    · exact absurd (by omega : m.1 + 1 < n) hm

private theorem diagProd_eq_diagIcoProd {R : Type*} [CommMonoid R]
    (A : Matrix (Fin n) (Fin n) R) :
    diagProd A = diagIcoProd A 0 n := by
  rw [diagProd_def, diagIcoProd]
  refine Finset.prod_bij (fun i _ => (i : ℕ)) (fun i _ => Finset.mem_Ico.2 ⟨Nat.zero_le _, i.2⟩)
    (fun _ _ _ _ h => Fin.ext h) ?_ ?_
  · intro m hm
    rw [Finset.mem_Ico] at hm
    exact ⟨⟨m, hm.2⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    split_ifs with hi
    · rfl
    · exact absurd i.2 hi

private theorem diagProd_split_at {R : Type*} [CommMonoid R]
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    diagProd A = diagIcoProd A 0 (k : ℕ) * A k k * diagIcoProd A ((k : ℕ) + 1) n := by
  rw [diagProd_eq_diagIcoProd,
    ← diagIcoProd_consecutive A (a := 0) (k := (k : ℕ)) (b := n) (Nat.zero_le _) (le_of_lt k.2),
    diagIcoProd_succ_left A k.2 k.2]
  have hk_eta : (⟨(k : ℕ), k.2⟩ : Fin n) = k := Fin.eta k k.2
  rw [hk_eta, mul_assoc]

/-- Column-`0` one-step recurrence for an inverse cyclic matrix. -/
theorem IsInverseCyclic.apply_zero_of_ne_zero (hn : 2 ≤ n) {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A) {i : Fin n}
    (hi : i ≠ ⟨0, by omega⟩) :
    A i ⟨0, by omega⟩ =
      A i ⟨n - 1, by omega⟩ * A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ /
        A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  have hival : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
  have hi_pos : (⟨0, by omega⟩ : Fin n) < i := Fin.lt_def.2 hival
  by_cases hilast : (i : ℕ) + 1 < n
  · exact hA.lower_ne_last_eq hi_pos hilast
  · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hieq, mul_div_cancel_left₀ _ (hA.diag_ne_zero ⟨n - 1, by omega⟩)]

/-- Column-`0` one-step recurrence for an inverse cyclic matrix stated via `0 < (i : ℕ)`. -/
theorem IsInverseCyclic.apply_zero_of_pos (hn : 2 ≤ n) {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A) {i : Fin n} (hi : 0 < (i : ℕ)) :
    A i ⟨0, by omega⟩ =
      A i ⟨n - 1, by omega⟩ * A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ /
        A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ :=
  hA.apply_zero_of_ne_zero hn (fun h => by rw [h] at hi; exact lt_irrefl 0 hi)

/-- One-step column recurrence for an inverse cyclic matrix at any positive column index `k` and
any off-diagonal row `i ≠ k`. -/
theorem IsInverseCyclic.apply_of_ne_of_pos (hn : 2 ≤ n) {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A) {i k : Fin n} (hik : i ≠ k)
    (hk : 0 < (k : ℕ)) :
    A i k =
      A i ⟨(k : ℕ) - 1, by omega⟩ * A ⟨(k : ℕ) - 1, by omega⟩ k /
        A ⟨(k : ℕ) - 1, by omega⟩ ⟨(k : ℕ) - 1, by omega⟩ := by
  let kprev : Fin n := ⟨(k : ℕ) - 1, by omega⟩
  change A i k = A i kprev * A kprev k / A kprev kprev
  rcases lt_trichotomy i k with hlt | heq | hgt
  · have hiv : (i : ℕ) < (k : ℕ) := Fin.lt_def.1 hlt
    by_cases hip : i = kprev
    · rw [hip, mul_div_cancel_left₀ _ (hA.diag_ne_zero kprev)]
    · have hip' : (i : ℕ) ≠ (kprev : ℕ) := fun h => hip (Fin.ext h)
      dsimp [kprev] at hip'
      have hikp : i < kprev := Fin.lt_def.2 (by dsimp [kprev]; omega)
      have hkpk : kprev < k := Fin.lt_def.2 (by dsimp [kprev]; omega)
      exact hA.upper_eq hikp hkpk
  · exact absurd heq hik
  · have hkiv : (k : ℕ) < (i : ℕ) := Fin.lt_def.1 hgt
    have hk_lt_last : k < ⟨n - 1, by omega⟩ := Fin.lt_def.2 (by dsimp; omega)
    have hkp_lt_last : kprev < ⟨n - 1, by omega⟩ := Fin.lt_def.2 (by dsimp [kprev]; omega)
    have hlast_k : A ⟨n - 1, by omega⟩ k =
        A ⟨n - 1, by omega⟩ kprev * A kprev k / A kprev kprev := by
      have h1 := hA.last_row_eq hk_lt_last (by dsimp; omega)
      by_cases hkp0 : (kprev : ℕ) = 0
      · have hkp_eq : kprev = ⟨0, by omega⟩ := Fin.ext hkp0
        rw [h1, ← hkp_eq]
      · have h0ltkp : (⟨0, by omega⟩ : Fin n) < kprev := Fin.lt_def.2 (by dsimp; omega)
        have hkpltk : kprev < k := Fin.lt_def.2 (by dsimp [kprev]; omega)
        have h2 := hA.last_row_eq hkp_lt_last (by dsimp; omega)
        have h3 := hA.upper_eq h0ltkp hkpltk
        rw [h1, h2, h3]
        have hd0 : A ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := hA.diag_ne_zero _
        have hdkp : A kprev kprev ≠ 0 := hA.diag_ne_zero kprev
        field_simp
    by_cases hilast : (i : ℕ) + 1 = n
    · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hieq]
      exact hlast_k
    · have hilast' : (i : ℕ) + 1 < n := by omega
      have hkp_lt_i : kprev < i := Fin.lt_def.2 (by dsimp [kprev]; omega)
      rw [hA.lower_ne_last_eq hgt hilast', hA.lower_ne_last_eq hkp_lt_i hilast', hlast_k]
      have hd1 : A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := hA.diag_ne_zero _
      have hd2 : A kprev kprev ≠ 0 := hA.diag_ne_zero kprev
      field_simp

/-- Cyclic-product identity at the `(0, n - 1)` wrap-around pair. -/
theorem IsInverseCyclic.zero_last_mul_last_zero (hn : 2 ≤ n) {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A) :
    A ⟨0, by omega⟩ ⟨n - 1, by omega⟩ * A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ /
        A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
      (cyclicProd A / diagProd A) * A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have hpath := (isInverseCyclic_iff_path_products A hA.diag_ne_zero).1 hA
  have hdiag0 : diagProd A = A ⟨0, by omega⟩ ⟨0, by omega⟩ * diagIcoProd A 1 n := by
    have hs := diagProd_split_at A ⟨0, by omega⟩
    rw [diagIcoProd, Finset.Ico_self, Finset.prod_empty, one_mul] at hs
    exact hs
  rw [cyclicProd_eq_superProd_mul hn A, hdiag0]
  by_cases hn2 : n = 2
  · have hsup : superProd A 0 (n - 1) = A ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
      have h1 : n - 1 = 1 := by omega
      calc
        superProd A 0 (n - 1) = superProd A 0 1 := by congr 1
        _ = A ⟨0, by omega⟩ ⟨1, by omega⟩ := superProd_singleton A (by omega)
        _ = A ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
            congr 1; exact Fin.ext (by dsimp; omega)
    have hden : diagIcoProd A 1 n = A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
      have h1 : n = 1 + 1 := by omega
      calc
        diagIcoProd A 1 n = diagIcoProd A 1 (1 + 1) := by congr 1
        _ = ∏ m ∈ Finset.Ico 1 (1 + 1), if hm : m < n then A ⟨m, hm⟩ ⟨m, hm⟩ else 1 := rfl
        _ = A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
          rw [Nat.Ico_succ_singleton, Finset.prod_singleton]
          split_ifs with hlt
          · congr 1 <;> exact Fin.ext (by dsimp; omega)
          · exact absurd (by omega : 1 < n) hlt
    rw [hsup, hden]
    have hd0 : A ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := hA.diag_ne_zero _
    have hd1 : A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := hA.diag_ne_zero _
    field_simp
  · have h0lt : (⟨0, by omega⟩ : Fin n).1 + 1 < (⟨n - 1, by omega⟩ : Fin n).1 := by
      dsimp; omega
    have h0n := hpath.1 ⟨0, by omega⟩ ⟨n - 1, by omega⟩ h0lt
    change A ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
      superProd A 0 (n - 1) / diagIooProd A 0 (n - 1) at h0n
    have hden : diagIcoProd A 1 n =
        diagIooProd A 0 (n - 1) * A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
      rw [diagIooProd_eq_diagIcoProd,
        ← diagIcoProd_consecutive A (a := 1) (k := n - 1) (b := n) (by omega) (by omega)]
      have hlast : n - 1 + 1 = n := by omega
      have hico : Finset.Ico (n - 1) n = {n - 1} := by
        calc
          Finset.Ico (n - 1) n = Finset.Ico (n - 1) ((n - 1) + 1) := by rw [hlast]
          _ = {n - 1} := Nat.Ico_succ_singleton (n - 1)
      change diagIcoProd A 1 (n - 1) * (∏ m ∈ Finset.Ico (n - 1) n, _) = _
      rw [hico, Finset.prod_singleton]
      split_ifs with hlt
      · rfl
      · exact absurd (by omega : n - 1 < n) hlt
    rw [h0n, hden]
    have hd0 : A ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := hA.diag_ne_zero _
    have hd1 : diagIooProd A 0 (n - 1) ≠ 0 := diagIooProd_ne_zero hA.diag_ne_zero _ _
    have hd2 : A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := hA.diag_ne_zero _
    field_simp

/-- Cyclic-product identity at any positive index `k` and its predecessor `k - 1`. -/
theorem IsInverseCyclic.self_pred_mul_pred_self (hn : 2 ≤ n) {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A) {k : Fin n} (hk : 0 < (k : ℕ)) :
    A k ⟨(k : ℕ) - 1, by omega⟩ * A ⟨(k : ℕ) - 1, by omega⟩ k /
        A ⟨(k : ℕ) - 1, by omega⟩ ⟨(k : ℕ) - 1, by omega⟩ =
      (cyclicProd A / diagProd A) * A k k := by
  have hpath := (isInverseCyclic_iff_path_products A hA.diag_ne_zero).1 hA
  let kprev : Fin n := ⟨(k : ℕ) - 1, by omega⟩
  change A k kprev * A kprev k / A kprev kprev = (cyclicProd A / diagProd A) * A k k
  have hk_eq : (k : ℕ) = (kprev : ℕ) + 1 := by dsimp [kprev]; omega
  have hsup_mid : superProd A (kprev : ℕ) (k : ℕ) = A kprev k := by
    rw [hk_eq, superProd_singleton A (by omega)]
    congr 1
    exact Fin.ext hk_eq.symm
  have hsup_split : superProd A 0 (n - 1) =
      superProd A 0 (kprev : ℕ) * A kprev k * superProd A (k : ℕ) (n - 1) := by
    rw [← superProd_consecutive A (a := 0) (k := (k : ℕ)) (b := n - 1) (by omega) (by omega),
      ← superProd_consecutive A (a := 0) (k := (kprev : ℕ)) (b := (k : ℕ)) (by omega)
        (by dsimp [kprev]; omega),
      hsup_mid]
  have hdiag_mid : diagIcoProd A (kprev : ℕ) (k : ℕ) = A kprev kprev := by
    rw [hk_eq, diagIcoProd, Nat.Ico_succ_singleton, Finset.prod_singleton]
    split_ifs with hlt
    · rfl
    · exact absurd kprev.isLt hlt
  have hdiag_k : diagProd A =
      diagIcoProd A 0 (kprev : ℕ) * A kprev kprev * A k k * diagIcoProd A ((k : ℕ) + 1) n := by
    rw [diagProd_split_at A k,
      ← diagIcoProd_consecutive A (a := 0) (k := (kprev : ℕ)) (b := (k : ℕ)) (by omega)
        (by dsimp [kprev]; omega),
      hdiag_mid]
  rw [cyclicProd_eq_superProd_mul hn A, hsup_split, hdiag_k]
  by_cases hklast : (k : ℕ) + 1 = n
  · have hkp_lt_k : kprev < k := Fin.lt_def.2 (by dsimp [kprev]; omega)
    have hkkp := hpath.2.2 k kprev hkp_lt_k hklast
    change A k kprev =
      (A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ * superProd A 0 (kprev : ℕ)) /
        diagIcoProd A 0 (kprev : ℕ) at hkkp
    have hsup_end : superProd A (k : ℕ) (n - 1) = 1 := by
      have hle : n - 1 = (k : ℕ) := by omega
      rw [hle, superProd, Finset.Ico_self, Finset.prod_empty]
    have hden_end : diagIcoProd A ((k : ℕ) + 1) n = 1 := by
      rw [hklast, diagIcoProd, Finset.Ico_self, Finset.prod_empty]
    rw [hkkp, hsup_end, hden_end]
    have hd1 : diagIcoProd A 0 (kprev : ℕ) ≠ 0 := diagIcoProd_ne_zero hA.diag_ne_zero _ _
    have hd2 : A kprev kprev ≠ 0 := hA.diag_ne_zero kprev
    have hd3 : A k k ≠ 0 := hA.diag_ne_zero k
    field_simp
  · have hklast' : (k : ℕ) + 1 < n := by omega
    have hkp_lt_k : kprev < k := Fin.lt_def.2 (by simp [kprev]; omega)
    have hkkp := hpath.2.1 k kprev hkp_lt_k hklast'
    change A k kprev =
      (superProd A (k : ℕ) (n - 1) * A ⟨n - 1, by omega⟩ ⟨0, by omega⟩ *
        superProd A 0 (kprev : ℕ)) /
      (diagIocProd A (k : ℕ) (n - 1) * diagIcoProd A 0 (kprev : ℕ)) at hkkp
    have hden_match : diagIcoProd A ((k : ℕ) + 1) n = diagIocProd A (k : ℕ) (n - 1) := by
      rw [diagIcoProd, diagIocProd]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_Ico, Finset.mem_Ioc]
      omega
    rw [hkkp, hden_match]
    have hd1 : diagIcoProd A 0 (kprev : ℕ) ≠ 0 := diagIcoProd_ne_zero hA.diag_ne_zero _ _
    have hd2 : diagIocProd A (k : ℕ) (n - 1) ≠ 0 := diagIocProd_ne_zero hA.diag_ne_zero _ _
    have hd3 : A kprev kprev ≠ 0 := hA.diag_ne_zero kprev
    have hd4 : A k k ≠ 0 := hA.diag_ne_zero k
    field_simp

end ProductsAndRecurrence

section DeterminantAndExample

/-- Concrete `4 × 4` real matrix with the inverse cyclic property and determinant `-4`. -/
def example22Matrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![2, -2, -4, 0], ![0, 1, 2, 0], ![0, 0, -2, 0], ![2, -2, -4, 1]]

/-- Definitional equation for `example22Matrix`. -/
theorem example22Matrix_def :
    example22Matrix =
      Matrix.of ![![2, -2, -4, 0], ![0, 1, 2, 0], ![0, 0, -2, 0], ![2, -2, -4, 1]] := rfl

/-- `example22Matrix` has the inverse cyclic property. -/
theorem isInverseCyclic_example22Matrix : IsInverseCyclic example22Matrix := by
  rw [isInverseCyclic_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [example22Matrix]
  · intro i k j hik hkj
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      first
      | exact absurd hik (by decide)
      | exact absurd hkj (by decide)
      | (simp [example22Matrix]; done)
      | (simp [example22Matrix]; norm_num)
  · intro i j hji hi
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hji (by decide)
      | exact absurd hi (by decide)
      | simp [example22Matrix]
  · intro i j hji hi
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hji (by decide)
      | exact absurd hi (by decide)
      | (simp [example22Matrix]; done)
      | (simp [example22Matrix]; norm_num)

/-- Determinant formula for an inverse cyclic matrix of order `n ≥ 2`. -/
theorem det_eq_of_isInverseCyclic {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A) :
    A.det = (diagProd A - cyclicProd A) ^ (n - 1) / (diagProd A) ^ (n - 2) := by
  let U : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j =>
      if i = j then 1
      else if (i : ℕ) + 1 = (j : ℕ) then -(A i j / A i i)
      else 0
  have hU_upper : U.IsUpperTriangular := by
    intro i j hij
    have hijv : (j : ℕ) < (i : ℕ) := Fin.lt_def.1 hij
    have hne : i ≠ j := ne_of_gt hij
    have hsucc : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    simp [U, hne, hsucc]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    refine Finset.prod_eq_one (fun i _ => ?_)
    simp [U]
  let C : Matrix (Fin n) (Fin n) K := A * U
  have hC_apply_zero : ∀ i : Fin n, C i ⟨0, by omega⟩ = A i ⟨0, by omega⟩ := by
    intro i
    change (A * U) i ⟨0, by omega⟩ = A i ⟨0, by omega⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [U]
    · intro m _ hm0
      have hm_ne : m ≠ ⟨0, by omega⟩ := hm0
      simp [U, hm_ne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hC_apply_pos : ∀ i k : Fin n, 0 < (k : ℕ) →
      C i k = A i k - A i ⟨(k : ℕ) - 1, by omega⟩ * A ⟨(k : ℕ) - 1, by omega⟩ k /
        A ⟨(k : ℕ) - 1, by omega⟩ ⟨(k : ℕ) - 1, by omega⟩ := by
    intro i k hk
    let kprev : Fin n := ⟨(k : ℕ) - 1, by omega⟩
    have hne_kp : kprev ≠ k := by simp [Fin.ext_iff, kprev]; omega
    change (A * U) i k = A i k - A i kprev * A kprev k / A kprev kprev
    rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase (Finset.univ.erase k) _
        (Finset.mem_erase.2 ⟨hne_kp, Finset.mem_univ kprev⟩)]
    have hrest : ∑ m ∈ (Finset.univ.erase k).erase kprev, A i m * U m k = 0 := by
      refine Finset.sum_eq_zero (fun m hm => ?_)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
      have h1 : m ≠ k := hm.2
      have h2 : (m : ℕ) + 1 ≠ (k : ℕ) := by
        intro heq
        apply hm.1
        exact Fin.ext (by simp [kprev]; omega)
      simp [U, h1, h2]
    rw [hrest, add_zero]
    have hUk : U k k = 1 := by simp [U]
    have hUkp : U kprev k = -(A kprev k / A kprev kprev) := by
      have hs : (kprev : ℕ) + 1 = (k : ℕ) := by simp [kprev]; omega
      simp [U, hne_kp, hs]
    rw [hUk, hUkp]
    ring
  have hC_lower : C.IsLowerTriangular := by
    intro i j hij
    have hij_fin : i < j := OrderDual.toDual_lt_toDual.1 hij
    have hijv : (i : ℕ) < (j : ℕ) := Fin.lt_def.1 hij_fin
    have hj_pos : 0 < (j : ℕ) := by omega
    rw [hC_apply_pos i j hj_pos, hA.apply_of_ne_of_pos hn (ne_of_lt hij_fin) hj_pos, sub_self]
  have hdetC : A.det = ∏ i : Fin n, C i i := by
    rw [← mul_one A.det, ← hU_det, ← Matrix.det_mul]
    exact Matrix.det_of_isLowerTriangular C hC_lower
  have hC_zero : C ⟨0, by omega⟩ ⟨0, by omega⟩ = A ⟨0, by omega⟩ ⟨0, by omega⟩ :=
    hC_apply_zero ⟨0, by omega⟩
  have hC_pos : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      C i i = ((diagProd A - cyclicProd A) / diagProd A) * A i i := by
    intro i hi0
    have hi_pos : 0 < (i : ℕ) :=
      Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
    rw [hC_apply_pos i i hi_pos, hA.self_pred_mul_pred_self hn hi_pos]
    have hd : diagProd A ≠ 0 := hA.diagProd_ne_zero
    field_simp
  rw [hdetC, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
    hC_zero]
  have hprod_erase : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), C i i =
      ((diagProd A - cyclicProd A) / diagProd A) ^ (n - 1) *
        ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), A i i := by
    calc
      ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), C i i
          = ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
              ((diagProd A - cyclicProd A) / diagProd A) * A i i := by
            refine Finset.prod_congr rfl (fun i hi => ?_)
            exact hC_pos i (Finset.mem_erase.1 hi).1
      _ = ((diagProd A - cyclicProd A) / diagProd A) ^
              (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).card *
            ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), A i i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = ((diagProd A - cyclicProd A) / diagProd A) ^ (n - 1) *
            ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), A i i := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rw [hprod_erase]
  have hdiag_erase : A ⟨0, by omega⟩ ⟨0, by omega⟩ *
      ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), A i i = diagProd A := by
    rw [diagProd_def]
    exact Finset.mul_prod_erase Finset.univ (fun i => A i i)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
  have hd : diagProd A ≠ 0 := hA.diagProd_ne_zero
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  calc
    A ⟨0, by omega⟩ ⟨0, by omega⟩ *
        (((diagProd A - cyclicProd A) / diagProd A) ^ (n - 1) *
          ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), A i i)
        = ((diagProd A - cyclicProd A) / diagProd A) ^ (n - 1) * diagProd A := by
          rw [← mul_assoc, mul_comm (A ⟨0, by omega⟩ ⟨0, by omega⟩), mul_assoc, hdiag_erase]
    _ = ((diagProd A - cyclicProd A) ^ (n - 1) / (diagProd A) ^ ((n - 2) + 1)) * diagProd A := by
          rw [div_pow, ← hn1]
    _ = (diagProd A - cyclicProd A) ^ (n - 1) / (diagProd A) ^ (n - 2) := by
          rw [pow_succ]
          field_simp

/-- An inverse cyclic matrix of order `n ≥ 2` has nonzero determinant if and only if
`diagProd A - cyclicProd A ≠ 0`. -/
theorem IsInverseCyclic.det_ne_zero_iff {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A) :
    A.det ≠ 0 ↔ diagProd A - cyclicProd A ≠ 0 := by
  rw [det_eq_of_isInverseCyclic hn hA]
  have hdpow : (diagProd A) ^ (n - 2) ≠ 0 := pow_ne_zero _ hA.diagProd_ne_zero
  rw [div_ne_zero_iff, and_iff_left hdpow]
  have hsub : n - 1 ≠ 0 := by omega
  exact pow_ne_zero_iff hsub

/-- An inverse cyclic matrix of order `n ≥ 2` is invertible if and only if
`diagProd A - cyclicProd A ≠ 0`. -/
theorem IsInverseCyclic.isUnit_iff {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A) :
    IsUnit A ↔ diagProd A - cyclicProd A ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hA.det_ne_zero_iff hn]

/-- The diagonal product of `example22Matrix` is `-4`. -/
theorem diagProd_example22Matrix : diagProd example22Matrix = -4 := by
  rw [diagProd_def, Fin.prod_univ_four]
  simp [example22Matrix]
  norm_num

/-- The cyclic product of `example22Matrix` is `0`. -/
theorem cyclicProd_example22Matrix : cyclicProd example22Matrix = 0 := by
  rw [cyclicProd_eq_prod_mul (by decide), Fin.prod_univ_three]
  simp [example22Matrix]

/-- The determinant of `example22Matrix` is `-4`. -/
theorem det_example22Matrix : example22Matrix.det = -4 := by
  rw [det_eq_of_isInverseCyclic (by decide) isInverseCyclic_example22Matrix,
    diagProd_example22Matrix, cyclicProd_example22Matrix]
  norm_num

/-- `example22Matrix` is nonsingular. -/
theorem isUnit_example22Matrix : IsUnit example22Matrix := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_example22Matrix]
  norm_num

end DeterminantAndExample

section PrincipalSubmatrix

private theorem last_row_bridge {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A)
    {u v : Fin n} (huv : u < v) (hv : v < ⟨n - 1, by omega⟩) :
    A ⟨n - 1, by omega⟩ v = A ⟨n - 1, by omega⟩ u * A u v / A u u := by
  have hv' : (v : ℕ) < n - 1 := Fin.lt_def.1 hv
  have hnv := hA.last_row_eq (i := ⟨n - 1, by omega⟩) (j := v) hv (by simp; omega)
  by_cases hu0 : (u : ℕ) = 0
  · have hueq : u = ⟨0, by omega⟩ := Fin.ext hu0
    rw [hnv, hueq]
  · have h0u : (⟨0, by omega⟩ : Fin n) < u := Fin.lt_def.2 (by simp; omega)
    have hnu := hA.last_row_eq (i := ⟨n - 1, by omega⟩) (j := u)
      (lt_trans huv hv) (by simp; omega)
    have h0v := hA.upper_eq h0u huv
    rw [hnv, hnu, h0v]
    have hd0 : A ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := hA.diag_ne_zero _
    have hdu : A u u ≠ 0 := hA.diag_ne_zero u
    field_simp

/-- Any principal submatrix of an inverse cyclic matrix along a strictly monotone index map
inherits the inverse cyclic property. -/
theorem IsInverseCyclic.submatrix_of_strictMono {m n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A)
    {e : Fin m → Fin n} (he : StrictMono e) :
    IsInverseCyclic (A.submatrix e e) := by
  rw [isInverseCyclic_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact hA.diag_ne_zero (e i)
  · intro i k j hik hkj
    exact hA.upper_eq (he hik) (he hkj)
  · intro i j hji hi
    simp only [Matrix.submatrix_apply]
    let lastm : Fin m := ⟨m - 1, by omega⟩
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (e lastm).isLt
    let lastn : Fin n := ⟨n - 1, by omega⟩
    have hilastm : i < lastm := Fin.lt_def.2 (by dsimp [lastm]; omega)
    have heilastm : e i < e lastm := he hilastm
    have heilastmv : (e i : ℕ) < (e lastm : ℕ) := Fin.lt_def.1 heilastm
    have heilt : (e i : ℕ) + 1 < n := by omega
    by_cases htop : e lastm = lastn
    · rw [htop]
      exact hA.lower_ne_last_eq (he hji) heilt
    · have helastm_lt : e lastm < lastn := by
        have hne : (e lastm : ℕ) ≠ n - 1 := fun h => htop (Fin.ext h)
        exact Fin.lt_def.2 (by dsimp [lastn]; omega)
      have helastm_inc : (e lastm : ℕ) + 1 < n := by
        have hlt := Fin.lt_def.1 helastm_lt
        dsimp [lastn] at hlt
        omega
      have hij_full := hA.lower_ne_last_eq (he hji) heilt
      have him_full := hA.upper_eq heilastm helastm_lt
      have hmj_full := hA.lower_ne_last_eq (he (lt_trans hji hilastm)) helastm_inc
      change A (e i) (e j) = A (e i) (e lastm) * A (e lastm) (e j) / A (e lastm) (e lastm)
      rw [hij_full, him_full, hmj_full]
      dsimp only [lastn]
      have hd1 : A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := hA.diag_ne_zero _
      have hd2 : A (e lastm) (e lastm) ≠ 0 := hA.diag_ne_zero (e lastm)
      field_simp
  · intro i j hji hi
    simp only [Matrix.submatrix_apply]
    have hjiv : (j : ℕ) < (i : ℕ) := Fin.lt_def.1 hji
    by_cases hj0 : (j : ℕ) = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hjeq, mul_div_assoc, div_self (hA.diag_ne_zero (e ⟨0, by omega⟩)), mul_one]
    · have h0j : (⟨0, by omega⟩ : Fin m) < j := Fin.lt_def.2 (by dsimp; omega)
      have he0j : e ⟨0, by omega⟩ < e j := he h0j
      have heji : e j < e i := he hji
      have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (e i).isLt
      let lastn : Fin n := ⟨n - 1, by omega⟩
      by_cases htop : e i = lastn
      · rw [htop]
        have hjn : e j < lastn := htop ▸ heji
        exact last_row_bridge hA he0j hjn
      · have heilt : e i < lastn := by
          have hne : (e i : ℕ) ≠ n - 1 := fun h => htop (Fin.ext h)
          exact Fin.lt_def.2 (by dsimp [lastn]; omega)
        have hei_inc : (e i : ℕ) + 1 < n := by
          have hlt := Fin.lt_def.1 heilt
          dsimp [lastn] at hlt
          omega
        have hij_full := hA.lower_ne_last_eq heji hei_inc
        have hi0_full := hA.lower_ne_last_eq (lt_trans he0j heji) hei_inc
        have hnj_bridge := last_row_bridge hA he0j (lt_trans heji heilt)
        rw [hij_full, hi0_full, hnj_bridge]
        have hd1 : A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := hA.diag_ne_zero _
        have hd2 : A (e ⟨0, by omega⟩) (e ⟨0, by omega⟩) ≠ 0 := hA.diag_ne_zero _
        field_simp

/-- Order-embedding specialization of `IsInverseCyclic.submatrix_of_strictMono`. -/
theorem IsInverseCyclic.submatrix_orderEmbedding {m n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsInverseCyclic A) (e : Fin m ↪o Fin n) :
    IsInverseCyclic (A.submatrix e e) :=
  hA.submatrix_of_strictMono e.strictMono

end PrincipalSubmatrix

end Papers.arxiv_2412_00003
