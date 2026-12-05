module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Gokcan, Ali Hikmet Deger,
   "Investigation of Determinants of Fibonacci-Hessenberg-Lorentz Matrices and Special Number
   Sequences", arXiv:2410.22915 (v1), https://arxiv.org/abs/2410.22915v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Lower Hessenberg Matrices, Classical Examples, and Lorentz Matrix Multiplication

This module formalizes the foundational Hessenberg and Lorentz matrix theory from Section 1 of
Gokcan and Deger (`arXiv:2410.22915v1`):

1. **Lower Hessenberg and tridiagonal determinants**: `IsLowerHessenberg`, its equivalence with
   `Matrix.IsUpperHessenberg` on the transpose, the general lower-Hessenberg determinant expansion
   along the last row (Equation (2)), the tridiagonal inclusion (Equation (3)), and the exact
   last-diagonal perturbation identity.
2. **Classical Fibonacci matrix examples**: `matrixA` (`1` on the diagonal and `i` on the sub- and
   super-diagonals, Equation (4)) with determinant `F_{n + 1}`, and `matrixB` (Equation (5)) with
   determinant `F_n` for `1 ≤ n`.
3. **Lorentz inner product and Lorentz matrix multiplication**: `lorentzSign`, `lorentzInner`
   (Equation (13)), `lorentzMetric` (Equation (16)), `lorentzMul` (Equations (14)–(15)), the
   algebraic properties of Theorem 1, `IsLorentzInvertible` and `IsLorentzOrthogonal`
   (Definitions 4–6), and the Lorentz determinant identity `det (A ⬝_L B) = -(det A * det B)` for
   `1 ≤ n` (Theorem 2).

## Main declarations

* `IsLowerHessenberg`, `det_succ_eq_add_of_isLowerHessenberg`,
  `det_updateLastDiag_eq_add`
* `matrixA`, `det_matrixA`, `matrixB`, `det_matrixB`
* `lorentzSign`, `lorentzInner`, `lorentzMetric`, `lorentzMul`, `lorentzMul_assoc`,
  `lorentzMul_add`, `add_lorentzMul`, `smul_lorentzMul`, `lorentzMul_smul`,
  `lorentzMetric_lorentzMul`, `lorentzMul_lorentzMetric`, `IsLorentzInvertible`,
  `IsLorentzOrthogonal`, `det_lorentzMul`

## Source correspondence

* `sn-article.tex` (`arXiv:2410.22915v1`), Section 1:
  * Equations (1)–(3) -> `IsLowerHessenberg`, `det_succ_eq_add_of_isLowerHessenberg`,
    `isLowerHessenberg_of_isTridiagonal`.
  * Equations (4)–(5) -> `matrixA`, `det_matrixA`, `matrixB`, `det_matrixB`.
  * Equations (13)–(16) -> `lorentzInner`, `lorentzMul`, `lorentzMetric`.
  * Theorem 1 -> `lorentzMul_assoc`, `lorentzMul_add`, `add_lorentzMul`, `smul_lorentzMul`,
    `lorentzMul_smul`.
  * Definitions 4–7 -> `IsLorentzInvertible`, `IsLorentzOrthogonal`, `Matrix.det`.
  * Theorem 2 -> `det_lorentzMul`.

## Formalization Notes

None in this module (Theorem 2 requires `1 ≤ n`; at `n = 0`, `det (I_0 ⬝_L I_0) = 1 ≠ -1`,
verified in `ErrataCounterexamples`).
-/

@[expose] public section

namespace Papers.arxiv_2410_22915

open Finset
open scoped Matrix

/-! ### 1. Lower Hessenberg Matrices and Determinant Expansion -/

section Hessenberg

variable {R : Type*}

/-- A square matrix `H : Matrix (Fin n) (Fin n) R` is **lower Hessenberg** when all entries
strictly above the first superdiagonal vanish (`(i : ℕ) + 1 < j → H i j = 0`). -/
def IsLowerHessenberg [Zero R] {n : ℕ} (H : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, (i : ℕ) + 1 < j → H i j = 0

/-- Definitional characterization of `IsLowerHessenberg`. -/
theorem isLowerHessenberg_def [Zero R] {n : ℕ} (H : Matrix (Fin n) (Fin n) R) :
    IsLowerHessenberg H = ∀ i j : Fin n, (i : ℕ) + 1 < j → H i j = 0 :=
  rfl

/-- Pointwise characterization of `IsLowerHessenberg`. -/
@[simp, grind =]
theorem isLowerHessenberg_iff [Zero R] {n : ℕ} {H : Matrix (Fin n) (Fin n) R} :
    IsLowerHessenberg H ↔ ∀ i j : Fin n, (i : ℕ) + 1 < j → H i j = 0 :=
  Iff.rfl

/-- A matrix is lower Hessenberg if and only if its transpose is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_transpose_iff [Zero R] {n : ℕ} {H : Matrix (Fin n) (Fin n) R} :
    Hᵀ.IsUpperHessenberg ↔ IsLowerHessenberg H := by
  rw [Matrix.isUpperHessenberg_fin_iff, isLowerHessenberg_iff]
  exact ⟨fun h i j hij ↦ h j i hij, fun h i j hij ↦ h j i hij⟩

/-- Every tridiagonal matrix (`Matrix.IsTridiagonal`) is lower Hessenberg (Equation (3)). -/
theorem isLowerHessenberg_of_isTridiagonal [Zero R] {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsTridiagonal) : IsLowerHessenberg T :=
  fun i j hij ↦ Matrix.isTridiagonal_iff.mp hT i j (Or.inl hij)

/-- Lower-Hessenberg presentation of `Hᵀ` via `Matrix.hessenbergColMatrix` for any
`(k + 1) × (k + 1)` lower Hessenberg matrix `H`. -/
private lemma transpose_eq_hessenbergColMatrix [Ring R] {k : ℕ}
    {H : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (hH : IsLowerHessenberg H) :
    Hᵀ = Matrix.hessenbergColMatrix
      (fun j i ↦ if hj : j < k + 1 then if hi : i < k + 1 then H ⟨j, hj⟩ ⟨i, hi⟩ else 0 else 0)
      (fun j ↦ if hj : j + 1 < k + 1 then -H ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩ else 0)
      (k + 1) := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.hessenbergColMatrix_apply]
  split_ifs with hij hj hi hj1 hj2
  · rfl
  · exact absurd i.isLt hi
  · exact absurd j.isLt hj
  · have hi_eq : (⟨(j : ℕ) + 1, hj2⟩ : Fin (k + 1)) = i := Fin.ext hj1.symm
    simp [hi_eq]
  · exact absurd (by omega : (j : ℕ) + 1 < k + 1) hj2
  · exact hH j i (by omega)

/-- Leading `m × m` principal submatrix compatibility with `transpose_eq_hessenbergColMatrix`. -/
private lemma submatrix_transpose_eq_hessenbergColMatrix [Ring R] {k m : ℕ} (hm : m ≤ k + 1)
    {H : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (hH : IsLowerHessenberg H) :
    (H.submatrix (Fin.castLE hm) (Fin.castLE hm))ᵀ = Matrix.hessenbergColMatrix
      (fun j i ↦ if hj : j < k + 1 then if hi : i < k + 1 then H ⟨j, hj⟩ ⟨i, hi⟩ else 0 else 0)
      (fun j ↦ if hj : j + 1 < k + 1 then -H ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩ else 0)
      m := by
  rw [Matrix.transpose_submatrix, transpose_eq_hessenbergColMatrix hH,
    Matrix.submatrix_castLE_hessenbergColMatrix]

/-- **Lower Hessenberg determinant expansion along the last row (Equation (2)).** For every
`(k + 1) × (k + 1)` lower Hessenberg matrix `H` over a commutative ring `R`,
`det H = H_{k,k} det H_k + ∑_{i < k} (-1)^{k - i} H_{k,i} (∏_{r=i}^{k-1} H_{r,r+1}) det H_i`. -/
theorem det_succ_eq_add_of_isLowerHessenberg [CommRing R] {k : ℕ}
    {H : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (hH : IsLowerHessenberg H) :
    H.det =
      H (Fin.last k) (Fin.last k) *
        (H.submatrix (Fin.castLE k.le_succ) (Fin.castLE k.le_succ)).det +
        ∑ i : Fin k,
          (-1 : R) ^ (k - (i : ℕ)) * H (Fin.last k) i.castSucc *
            (∏ r ∈ Finset.Ici i, H r.castSucc r.succ) *
            (H.submatrix
              (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))
              (Fin.castLE (Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)))).det := by
  let p : ℕ → ℕ → R :=
    fun j i ↦ if hj : j < k + 1 then if hi : i < k + 1 then H ⟨j, hj⟩ ⟨i, hi⟩ else 0 else 0
  let d : ℕ → R :=
    fun j ↦ if hj : j + 1 < k + 1 then -H ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩ else 0
  have hT : Hᵀ = Matrix.hessenbergColMatrix p d (k + 1) := transpose_eq_hessenbergColMatrix hH
  have hsub (m : ℕ) (hm : m ≤ k + 1) :
      (H.submatrix (Fin.castLE hm) (Fin.castLE hm)).det =
        (Matrix.hessenbergColMatrix p d m).det := by
    rw [← Matrix.det_transpose, submatrix_transpose_eq_hessenbergColMatrix hm hH]
  rw [← Matrix.det_transpose, hT, Matrix.det_hessenbergColMatrix_succ_eq_add,
    ← hsub k k.le_succ]
  have hpkk : p k k = H (Fin.last k) (Fin.last k) := by
    simp [p, Fin.last]
  rw [hpkk, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_le : (i : ℕ) ≤ k + 1 := Nat.le_of_lt (Nat.lt_succ_of_lt i.isLt)
  rw [← hsub (i : ℕ) hi_le]
  have hpki : p k i = H (Fin.last k) i.castSucc := by
    have hik1 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt i.isLt
    simp only [p, Nat.lt_succ_self, ↓reduceDIte, hik1]
    rfl
  have hprod :
      (∏ r ∈ Finset.Ico (i : ℕ) k, d r) =
        (-1 : R) ^ (k - (i : ℕ)) * ∏ r ∈ Finset.Ici i, H r.castSucc r.succ := by
    rw [← Fin.map_valEmbedding_Ici, Finset.prod_map]
    have hfactor : ∀ r ∈ Finset.Ici i,
        d (Fin.valEmbedding r) = (-1 : R) * H r.castSucc r.succ := by
      intro r _
      have hrk : (r : ℕ) + 1 < k + 1 := Nat.succ_lt_succ r.isLt
      simp only [d, Fin.valEmbedding_apply, hrk, ↓reduceDIte, neg_one_mul]
      rfl
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Ici]
  rw [hpki, hprod]
  ring

/-- **Last-diagonal perturbation identity.** Adding `δ` to the `(k, k)` entry of any
`(k + 1) × (k + 1)` matrix `H` over a commutative ring `R` changes `det H` by `δ` times the
leading `k × k` principal minor of `H`. -/
theorem det_updateLastDiag_eq_add [CommRing R] {k : ℕ}
    (H : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (δ : R) :
    (H.updateRow (Fin.last k) (H (Fin.last k) + Pi.single (Fin.last k) δ)).det =
      H.det + δ * (H.submatrix (Fin.castLE k.le_succ) (Fin.castLE k.le_succ)).det := by
  rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  congr 1
  let B := H.updateRow (Fin.last k) (Pi.single (Fin.last k) δ)
  have hB : B.det = δ * (H.submatrix (Fin.castLE k.le_succ) (Fin.castLE k.le_succ)).det := by
    rw [Matrix.det_succ_row B (Fin.last k), Finset.sum_eq_single (Fin.last k)]
    · have hsign : (-1 : R) ^ ((Fin.last k : Fin (k + 1)) + Fin.last k : ℕ) = 1 := by
        simp only [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hsub : B.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
          H.submatrix (Fin.castLE k.le_succ) (Fin.castLE k.le_succ) := by
        ext i j
        simp only [B, Matrix.submatrix_apply, Fin.succAbove_last]
        rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i)]
        rfl
      have hdiag : B (Fin.last k) (Fin.last k) = δ := by
        simp [B]
      rw [hsign, one_mul, hdiag, hsub, mul_comm]
    · intro j _ hj
      simp [B, hj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact hB

end Hessenberg

/-! ### 2. Classical Literature Examples `A_n` and `B_n` -/

section Examples

/-- The `n × n` complex tridiagonal matrix `A_n` with `1` on the main diagonal and `i` on both
the super- and sub-diagonals (Equation (4)). -/
def matrixA (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.tridiagonalMatrix (fun _ ↦ Complex.I) (fun _ ↦ 1) (fun _ ↦ Complex.I) n

/-- Definitional equation for `matrixA`. -/
theorem matrixA_def (n : ℕ) :
    matrixA n =
      Matrix.tridiagonalMatrix (fun _ ↦ Complex.I) (fun _ ↦ 1) (fun _ ↦ Complex.I) n :=
  rfl

/-- Entrywise evaluation of `matrixA`. -/
@[simp, grind =]
theorem matrixA_apply {n : ℕ} (i j : Fin n) :
    matrixA n i j =
      if (i : ℕ) = j then 1
      else if (i : ℕ) + 1 = j then Complex.I
      else if (i : ℕ) = (j : ℕ) + 1 then Complex.I
      else 0 :=
  rfl

/-- Every `matrixA n` is tridiagonal and hence lower Hessenberg. -/
theorem isLowerHessenberg_matrixA (n : ℕ) : IsLowerHessenberg (matrixA n) :=
  isLowerHessenberg_of_isTridiagonal (Matrix.isTridiagonal_tridiagonalMatrix _ _ _ n)

/-- **Equation (4) determinant formula:** `det (A_n) = F_{n + 1}` for all `n : ℕ`. -/
theorem det_matrixA (n : ℕ) : (matrixA n).det = (Nat.fib (n + 1) : ℂ) := by
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm
    (u := fun k ↦ (Nat.fib (k + 1) : ℂ)) (by simp) (fun _ ↦ by simp) fun k _ ↦ ?_
  rw [Nat.fib_add_two, Nat.cast_add, Complex.I_mul_I]
  ring

/-- The `n × n` lower Hessenberg matrix `B_n` with `2` on the main diagonal except `1` at the
bottom-right corner `(n - 1, n - 1)`, `1` on the superdiagonal, and `1` strictly below the main
diagonal (Equation (5)). -/
def matrixB {R : Type*} [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = j then if (i : ℕ) + 1 = n then 1 else 2
    else if (i : ℕ) + 1 = j then 1
    else if (j : ℕ) < i then 1
    else 0

/-- Definitional equation for `matrixB`. -/
theorem matrixB_def {R : Type*} [Ring R] (n : ℕ) :
    matrixB (R := R) n = Matrix.of fun i j : Fin n ↦
      if (i : ℕ) = j then if (i : ℕ) + 1 = n then 1 else 2
      else if (i : ℕ) + 1 = j then 1
      else if (j : ℕ) < i then 1
      else 0 :=
  rfl

/-- Entrywise evaluation of `matrixB`. -/
@[simp, grind =]
theorem matrixB_apply {R : Type*} [Ring R] {n : ℕ} (i j : Fin n) :
    matrixB (R := R) n i j =
      if (i : ℕ) = j then if (i : ℕ) + 1 = n then 1 else 2
      else if (i : ℕ) + 1 = j then 1
      else if (j : ℕ) < i then 1
      else 0 :=
  rfl

/-- Every `matrixB n` is lower Hessenberg. -/
theorem isLowerHessenberg_matrixB {R : Type*} [Ring R] (n : ℕ) :
    IsLowerHessenberg (matrixB (R := R) n) := by
  intro i j hij
  rw [matrixB_apply]
  split_ifs <;> first | rfl | omega

/-- Uniform `2`-diagonal lower-Hessenberg auxiliary matrix whose `k × k` determinant is `F_{k + 2}`.
-/
private def matrixBUnif {R : Type*} [Ring R] (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦
    if (i : ℕ) = j then 2
    else if (i : ℕ) + 1 = j then 1
    else if (j : ℕ) < i then 1
    else 0

private lemma det_matrixBUnif {R : Type*} [CommRing R] (k : ℕ) :
    (matrixBUnif (R := R) k).det = (Nat.fib (k + 2) : R) := by
  have hT : ∀ m, (matrixBUnif (R := R) m)ᵀ =
      Matrix.hessenbergColMatrix (fun j i ↦ if i = j then (2 : R) else 1) (fun _ ↦ -1) m := by
    intro m
    ext i j
    rw [Matrix.transpose_apply, matrixBUnif, Matrix.of_apply, Matrix.hessenbergColMatrix_apply]
    by_cases hij : (i : ℕ) = j
    · simp [hij]
    · by_cases hlt : (i : ℕ) < j
      · have h1 : ¬(j : ℕ) = i := by omega
        have h2 : ¬(j : ℕ) + 1 = i := by omega
        have h3 : (i : ℕ) ≤ j := by omega
        simp [hij, hlt, h1, h2, h3]
      · have h3 : ¬(i : ℕ) ≤ j := by omega
        by_cases hsucc : (i : ℕ) = (j : ℕ) + 1
        · simp [hsucc]
        · have h1 : ¬(j : ℕ) = i := by omega
          have h2 : ¬(j : ℕ) + 1 = i := by omega
          simp [hlt, h3, hsucc, h1, h2]
  rw [← Matrix.det_transpose, hT k]
  refine Matrix.det_hessenbergColMatrix_eq_of_rec_one (u := fun m ↦ (Nat.fib (m + 2) : R))
    (by simp) fun j _ ↦ ?_
  have hfib_sum : ∀ m : ℕ,
      (∑ i ∈ Finset.range (m + 1), (-1 : R) ^ (m - i) *
        (if i = m then (2 : R) else 1) * (Nat.fib (i + 2) : R)) =
        (Nat.fib (m + 3) : R) := by
    intro m
    induction m with
    | zero => simp [Nat.fib_add_two]
    | succ m ih =>
      have hsplit :
          (∑ i ∈ Finset.range (m + 2), (-1 : R) ^ (m + 1 - i) *
            (if i = m + 1 then (2 : R) else 1) * (Nat.fib (i + 2) : R)) =
            -(∑ i ∈ Finset.range (m + 1), (-1 : R) ^ (m - i) *
              (if i = m then (2 : R) else 1) * (Nat.fib (i + 2) : R)) +
              (Nat.fib (m + 2) : R) + 2 * (Nat.fib (m + 3) : R) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, one_mul, ↓reduceIte]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hlt : ∀ i ∈ Finset.range m,
            (-1 : R) ^ (m + 1 - i) * (if i = m + 1 then (2 : R) else 1) * (Nat.fib (i + 2) : R) =
              -((-1 : R) ^ (m - i) * (if i = m then (2 : R) else 1) *
                (Nat.fib (i + 2) : R)) := by
          intro i hi
          have him : i < m := Finset.mem_range.mp hi
          have hne1 : i ≠ m + 1 := by omega
          have hne2 : i ≠ m := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne2,
            show m + 1 - i = (m - i) + 1 by omega, pow_succ']
          ring
        rw [Finset.sum_congr rfl hlt, Finset.sum_neg_distrib]
        simp only [Nat.sub_self, pow_zero, one_mul, ↓reduceIte,
          show m + 1 - m = 1 by omega, pow_one,
          show (if m = m + 1 then (2 : R) else 1) = (1 : R) by simp]
        ring
      rw [hsplit, ih]
      have hfib1 : (Nat.fib (m + 4) : R) = (Nat.fib (m + 2) : R) + (Nat.fib (m + 3) : R) := by
        have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := m + 2))
        push_cast at h
        exact h
      rw [hfib1]
      ring
  rw [← hfib_sum j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : (∏ r ∈ Finset.Ico i j, (-1 : R)) = (-1 : R) ^ (j - i) := by
    rw [Finset.prod_const, Nat.card_Ico]
  rw [hprod]

/-- **Equation (5) determinant formula:** `det (B_n) = F_n` for all `1 ≤ n`. -/
theorem det_matrixB {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (matrixB (R := R) n).det = (Nat.fib n : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrow : matrixB (R := R) (k + 1) =
      (matrixBUnif (R := R) (k + 1)).updateRow (Fin.last k)
        (matrixBUnif (R := R) (k + 1) (Fin.last k) + Pi.single (Fin.last k) (-1)) := by
    ext i j
    by_cases hi : i = Fin.last k
    · subst hi
      rw [Matrix.updateRow_self, Pi.add_apply, Pi.single_apply]
      by_cases hj : j = Fin.last k
      · subst hj
        simp [matrixB, matrixBUnif, Fin.last]
        ring
      · have hjlt : (j : ℕ) < k := by
          have hlt := j.isLt
          have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          omega
        have hklt : ¬ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) < j := by
          intro hlt
          have : k < (j : ℕ) := hlt
          omega
        have hkne : k ≠ (j : ℕ) := by omega
        have hk1ne : k + 1 ≠ (j : ℕ) := by omega
        simp only [matrixB_apply, matrixBUnif, Matrix.of_apply, Fin.val_last, hkne, ↓reduceIte,
          hk1ne, hj]
        norm_num
    · have hine : (i : ℕ) + 1 ≠ k + 1 := fun h ↦ hi (Fin.ext (by rw [Fin.val_last]; omega))
      rw [Matrix.updateRow_ne hi]
      simp only [matrixB_apply, matrixBUnif, Matrix.of_apply, hine, ↓reduceIte]
  have hsub : (matrixBUnif (R := R) (k + 1)).submatrix
      (Fin.castLE k.le_succ) (Fin.castLE k.le_succ) = matrixBUnif (R := R) k := by
    ext i j
    simp [matrixBUnif]
  rw [hrow, det_updateLastDiag_eq_add, hsub, det_matrixBUnif, det_matrixBUnif]
  have hfib := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := k + 1))
  push_cast at hfib
  rw [show k + 1 + 2 = k + 3 by omega] at hfib
  rw [show (k + 1) + 2 = k + 3 by omega, hfib]
  ring

end Examples

/-! ### 3. Lorentz Inner Product and Lorentz Matrix Multiplication -/

section Lorentz

variable {R : Type*}

/-- The Lorentz signature weights `(-1, 1, 1, ..., 1)` on `Fin n`: `-1` at index `0` and `1` at
every nonzero index. -/
def lorentzSign [One R] [Neg R] {n : ℕ} (i : Fin n) : R :=
  if (i : ℕ) = 0 then -1 else 1

/-- Definitional equation for `lorentzSign`. -/
theorem lorentzSign_def [One R] [Neg R] {n : ℕ} (i : Fin n) :
    lorentzSign (R := R) i = if (i : ℕ) = 0 then -1 else 1 :=
  rfl

/-- Evaluation of `lorentzSign` at index `0`. -/
@[simp, grind =]
theorem lorentzSign_zero [One R] [Neg R] {n : ℕ} [NeZero n] :
    lorentzSign (R := R) (0 : Fin n) = -1 := by
  simp [lorentzSign]

/-- Evaluation of `lorentzSign` at a nonzero index `i`. -/
@[simp, grind =]
theorem lorentzSign_of_ne_zero [One R] [Neg R] {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    lorentzSign (R := R) i = 1 := by
  simp [lorentzSign, hi]

/-- Squaring `lorentzSign` yields `1`. -/
@[simp]
theorem lorentzSign_mul_self [Ring R] {n : ℕ} (i : Fin n) :
    lorentzSign (R := R) i * lorentzSign i = 1 := by
  rw [lorentzSign_def]
  split_ifs <;> simp

/-- The **Lorentz inner product** on `Fin n → R` (Equation (13)):
`⟨x, y⟩_L = -x_0 y_0 + ∑_{i ≥ 1} x_i y_i`. -/
def lorentzInner [CommRing R] {n : ℕ} (x y : Fin n → R) : R :=
  ∑ i : Fin n, lorentzSign i * x i * y i

/-- Definitional equation for `lorentzInner`. -/
theorem lorentzInner_def [CommRing R] {n : ℕ} (x y : Fin n → R) :
    lorentzInner x y = ∑ i : Fin n, lorentzSign i * x i * y i :=
  rfl

/-- Explicit expansion of `lorentzInner` isolating the time coordinate `0` for `1 ≤ n`. -/
theorem lorentzInner_succ [CommRing R] {m : ℕ} (x y : Fin (m + 1) → R) :
    lorentzInner x y = -(x 0 * y 0) + ∑ i : Fin m, x i.succ * y i.succ := by
  rw [lorentzInner_def, Fin.sum_univ_succ]
  simp [lorentzSign]

/-- The **Lorentz metric / Lorentz identity matrix** `I_n^n = diag(-1, 1, ..., 1)` (Equation (16)).
-/
def lorentzMetric (R : Type*) [Zero R] [One R] [Neg R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal lorentzSign

/-- Definitional equation for `lorentzMetric`. -/
theorem lorentzMetric_def [Zero R] [One R] [Neg R] (n : ℕ) :
    lorentzMetric R n = Matrix.diagonal lorentzSign :=
  rfl

/-- Entrywise evaluation of `lorentzMetric`. -/
@[simp, grind =]
theorem lorentzMetric_apply [Zero R] [One R] [Neg R] {n : ℕ} (i j : Fin n) :
    lorentzMetric R n i j = if i = j then lorentzSign i else 0 := by
  rw [lorentzMetric_def, Matrix.diagonal_apply]

/-- `lorentzMetric R n` is symmetric. -/
@[simp]
theorem lorentzMetric_transpose [Zero R] [One R] [Neg R] (n : ℕ) :
    (lorentzMetric R n)ᵀ = lorentzMetric R n := by
  rw [lorentzMetric_def, Matrix.diagonal_transpose]

/-- `lorentzMetric R n` squares to the ordinary identity matrix `1`. -/
@[simp]
theorem lorentzMetric_mul_self [Ring R] (n : ℕ) :
    lorentzMetric R n * lorentzMetric R n = 1 := by
  rw [lorentzMetric_def, Matrix.diagonal_mul_diagonal]
  ext i j
  simp [Matrix.one_apply]

/-- Determinant of `lorentzMetric R n` for `1 ≤ n`: `det (I_n^n) = -1`. -/
theorem det_lorentzMetric [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (lorentzMetric R n).det = -1 := by
  rw [lorentzMetric_def, Matrix.det_diagonal]
  have h0 : Fin.mk 0 hn ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [Finset.prod_eq_single ⟨0, hn⟩]
  · simp [lorentzSign]
  · intro i _ hi
    have hne : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [lorentzSign, hne]
  · intro hmem
    exact absurd h0 hmem

/-- **Lorentz matrix multiplication** `A ⬝_L B` (Equations (14)–(15)):
`(A ⬝_L B)_{i,k} = -A_{i,0} B_{0,k} + ∑_{j ≥ 1} A_{i,j} B_{j,k}`. -/
def lorentzMul [Ring R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    Matrix (Fin m) (Fin p) R :=
  Matrix.of fun i k ↦ ∑ j : Fin n, lorentzSign j * A i j * B j k

/-- Definitional equation for `lorentzMul`. -/
theorem lorentzMul_def [Ring R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    lorentzMul A B = Matrix.of fun i k ↦ ∑ j : Fin n, lorentzSign j * A i j * B j k :=
  rfl

/-- Entrywise evaluation of `lorentzMul`. -/
@[simp, grind =]
theorem lorentzMul_apply [Ring R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) (i : Fin m) (k : Fin p) :
    lorentzMul A B i k = ∑ j : Fin n, lorentzSign j * A i j * B j k :=
  rfl

/-- Entrywise realization of `lorentzMul` as the Lorentz inner product of rows and columns
(Equation (15)). -/
theorem lorentzMul_apply_eq_lorentzInner [CommRing R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) (i : Fin m) (k : Fin p) :
    lorentzMul A B i k = lorentzInner (fun j ↦ A i j) (fun j ↦ B j k) :=
  rfl

/-- Matrix-product factorization `A ⬝_L B = A * I_n^n * B` over any commutative ring `R`. -/
theorem lorentzMul_eq_mul_lorentzMetric_mul [CommRing R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    lorentzMul A B = A * lorentzMetric R n * B := by
  ext i k
  rw [lorentzMul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [lorentzMetric_apply, ↓reduceIte]
    ring
  · intro r _ hr
    simp [lorentzMetric_apply, hr]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Theorem 1(i) (Associativity of Lorentz matrix multiplication):**
`A ⬝_L (B ⬝_L C) = (A ⬝_L B) ⬝_L C`. -/
theorem lorentzMul_assoc [CommRing R] {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R)
    (C : Matrix (Fin p) (Fin q) R) :
    lorentzMul A (lorentzMul B C) = lorentzMul (lorentzMul A B) C := by
  simp only [lorentzMul_eq_mul_lorentzMetric_mul, Matrix.mul_assoc]

/-- **Theorem 1(ii) (Left distributivity of Lorentz matrix multiplication):**
`A ⬝_L (B + C) = A ⬝_L B + A ⬝_L C`. -/
theorem lorentzMul_add [CommRing R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B C : Matrix (Fin n) (Fin p) R) :
    lorentzMul A (B + C) = lorentzMul A B + lorentzMul A C := by
  simp only [lorentzMul_eq_mul_lorentzMetric_mul, Matrix.mul_add]

/-- **Theorem 1(iii) (Right distributivity of Lorentz matrix multiplication):**
`(A + B) ⬝_L C = A ⬝_L C + B ⬝_L C`. -/
theorem add_lorentzMul [CommRing R] {m n p : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) (C : Matrix (Fin n) (Fin p) R) :
    lorentzMul (A + B) C = lorentzMul A C + lorentzMul B C := by
  simp only [lorentzMul_eq_mul_lorentzMetric_mul, Matrix.add_mul]

/-- **Theorem 1(iv) (Left scalar homogeneity):** `k • (A ⬝_L B) = (k • A) ⬝_L B`. -/
theorem smul_lorentzMul [CommRing R] {m n p : ℕ} (k : R)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    k • lorentzMul A B = lorentzMul (k • A) B := by
  simp only [lorentzMul_eq_mul_lorentzMetric_mul, Matrix.smul_mul]

/-- **Theorem 1(iv) (Right scalar homogeneity):** `k • (A ⬝_L B) = A ⬝_L (k • B)`. -/
theorem lorentzMul_smul [CommRing R] {m n p : ℕ} (k : R)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    k • lorentzMul A B = lorentzMul A (k • B) := by
  simp only [lorentzMul_eq_mul_lorentzMetric_mul, Matrix.mul_smul]

/-- Equation (16): `1 ⬝_L 1 = I_n^n`. -/
@[simp]
theorem lorentzMul_one_one [CommRing R] (n : ℕ) :
    lorentzMul (1 : Matrix (Fin n) (Fin n) R) 1 = lorentzMetric R n := by
  rw [lorentzMul_eq_mul_lorentzMetric_mul, Matrix.one_mul, Matrix.mul_one]

/-- Left identity property of `I_n^n`: `I_n^n ⬝_L A = A`. -/
@[simp]
theorem lorentzMetric_lorentzMul [CommRing R] {n p : ℕ} (A : Matrix (Fin n) (Fin p) R) :
    lorentzMul (lorentzMetric R n) A = A := by
  rw [lorentzMul_eq_mul_lorentzMetric_mul, lorentzMetric_mul_self, Matrix.one_mul]

/-- Right identity property of `I_n^n`: `A ⬝_L I_n^n = A`. -/
@[simp]
theorem lorentzMul_lorentzMetric [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    lorentzMul A (lorentzMetric R n) = A := by
  rw [lorentzMul_eq_mul_lorentzMetric_mul, Matrix.mul_assoc, lorentzMetric_mul_self, Matrix.mul_one]

/-- **Definition 4 ($L$-invertibility):** `A : Matrix (Fin n) (Fin n) R` is $L$-invertible when
there exists `B` such that `A ⬝_L B = I_n^n` and `B ⬝_L A = I_n^n`. -/
def IsLorentzInvertible [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) R,
    lorentzMul A B = lorentzMetric R n ∧ lorentzMul B A = lorentzMetric R n

/-- Definitional characterization of `IsLorentzInvertible`. -/
theorem isLorentzInvertible_def [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsLorentzInvertible A =
      (∃ B : Matrix (Fin n) (Fin n) R,
        lorentzMul A B = lorentzMetric R n ∧ lorentzMul B A = lorentzMetric R n) :=
  rfl

/-- Characterization of `IsLorentzInvertible`: `A` is $L$-invertible if and only if `det A` is a
unit in `R`, with explicit $L$-inverse `I_n^n * A⁻¹ * I_n^n`. -/
@[simp]
theorem isLorentzInvertible_iff_isUnit_det [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    IsLorentzInvertible A ↔ IsUnit A.det := by
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨B, hAB, _⟩
    have hdet := congrArg Matrix.det hAB
    rw [lorentzMul_eq_mul_lorentzMetric_mul, Matrix.det_mul, Matrix.det_mul,
      lorentzMetric_def, Matrix.det_diagonal] at hdet
    set d : R := ∏ i : Fin n, lorentzSign (R := R) i
    have hd2 : d * d = 1 := by
      simp only [d, ← Finset.prod_mul_distrib, lorentzSign_mul_self, Finset.prod_const_one]
    have hmul : A.det * B.det = 1 := by
      calc A.det * B.det = (A.det * d * B.det) * d := by
            calc A.det * B.det = A.det * (d * d) * B.det := by rw [hd2]; ring
              _ = (A.det * d * B.det) * d := by ring
        _ = d * d := by rw [hdet]
        _ = 1 := hd2
    exact isUnit_iff_exists_inv.mpr ⟨B.det, hmul⟩
  · refine ⟨lorentzMetric R n * A⁻¹ * lorentzMetric R n, ?_, ?_⟩
    · rw [lorentzMul_eq_mul_lorentzMetric_mul]
      calc A * lorentzMetric R n * (lorentzMetric R n * A⁻¹ * lorentzMetric R n)
          = A * (lorentzMetric R n * lorentzMetric R n) * A⁻¹ * lorentzMetric R n := by
              simp only [Matrix.mul_assoc]
        _ = (A * A⁻¹) * lorentzMetric R n := by
              rw [lorentzMetric_mul_self, Matrix.mul_one]
        _ = lorentzMetric R n := by
              rw [Matrix.mul_nonsing_inv A hu, Matrix.one_mul]
    · rw [lorentzMul_eq_mul_lorentzMetric_mul]
      calc (lorentzMetric R n * A⁻¹ * lorentzMetric R n) * lorentzMetric R n * A
          = lorentzMetric R n * A⁻¹ * (lorentzMetric R n * lorentzMetric R n) * A := by
              simp only [Matrix.mul_assoc]
        _ = lorentzMetric R n * (A⁻¹ * A) := by
              rw [lorentzMetric_mul_self, Matrix.mul_one, Matrix.mul_assoc]
        _ = lorentzMetric R n := by
              rw [Matrix.nonsing_inv_mul A hu, Matrix.mul_one]

/-- **Definition 6 ($L$-orthogonality):** `A : Matrix (Fin n) (Fin n) R` is $L$-orthogonal when
`Aᵀ` is the $L$-inverse of `A` (`A ⬝_L Aᵀ = I_n^n` and `Aᵀ ⬝_L A = I_n^n`). -/
def IsLorentzOrthogonal [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  lorentzMul A Aᵀ = lorentzMetric R n ∧ lorentzMul Aᵀ A = lorentzMetric R n

/-- Definitional characterization of `IsLorentzOrthogonal`. -/
theorem isLorentzOrthogonal_def [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsLorentzOrthogonal A =
      (lorentzMul A Aᵀ = lorentzMetric R n ∧ lorentzMul Aᵀ A = lorentzMetric R n) :=
  rfl

/-- Characterization of `IsLorentzOrthogonal` in terms of `I_n^n`. -/
@[simp]
theorem isLorentzOrthogonal_iff [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsLorentzOrthogonal A ↔
      A * lorentzMetric R n * Aᵀ = lorentzMetric R n ∧
        Aᵀ * lorentzMetric R n * A = lorentzMetric R n := by
  simp [isLorentzOrthogonal_def, lorentzMul_eq_mul_lorentzMetric_mul]

/-- Every $L$-orthogonal matrix is $L$-invertible. -/
theorem IsLorentzOrthogonal.isLorentzInvertible [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsLorentzOrthogonal A) :
    IsLorentzInvertible A :=
  ⟨Aᵀ, hA⟩

/-- Every $L$-orthogonal matrix satisfies `det A ^ 2 = 1`. -/
theorem IsLorentzOrthogonal.det_sq_eq_one [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsLorentzOrthogonal A) :
    A.det ^ 2 = 1 := by
  rcases hA with ⟨h1, _⟩
  have hdet := congrArg Matrix.det h1
  rw [lorentzMul_eq_mul_lorentzMetric_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, lorentzMetric_def, Matrix.det_diagonal] at hdet
  set d : R := ∏ i : Fin n, lorentzSign (R := R) i
  have hd2 : d * d = 1 := by
    simp only [d, ← Finset.prod_mul_distrib, lorentzSign_mul_self, Finset.prod_const_one]
  calc A.det ^ 2 = A.det * (d * d) * A.det := by rw [hd2, mul_one]; ring
    _ = d * (A.det * d * A.det) := by ring
    _ = d * d := by rw [hdet]
    _ = 1 := hd2

/-- **Theorem 2 (Determinant of Lorentz matrix product):** For `1 ≤ n` and any
`A, B : Matrix (Fin n) (Fin n) R` over a commutative ring `R`,
`det (A ⬝_L B) = -(det A * det B)`. -/
theorem det_lorentzMul [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (A B : Matrix (Fin n) (Fin n) R) :
    (lorentzMul A B).det = -(A.det * B.det) := by
  rw [lorentzMul_eq_mul_lorentzMetric_mul, Matrix.det_mul, Matrix.det_mul, det_lorentzMetric hn]
  ring

end Lorentz

end Papers.arxiv_2410_22915
